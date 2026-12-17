import Uniruledness.AbelianCover.EuclideanSpinCover
import Mathlib.Geometry.Manifold.Instances.Sphere

/-! The continuous action of the Euclidean Spin group on its unit
sphere and a section from a unit vector to the complement of its antipode. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Set Submodule Topology
open scoped InnerProductSpace

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Q := negativeInnerProductForm E
private abbrev A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  CliffordAlgebra (negativeInnerProductForm E)
private abbrev S (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  spinGroup (negativeInnerProductForm E)
private abbrev U (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

local instance euclideanSpinSphereActionNormedGroup : NormedAddCommGroup (A E) := euclideanCliffordNormedGroup E
local instance euclideanSpinSphereActionNormedSpace : NormedSpace ℝ (A E) := euclideanCliffordNormedSpace E
local instance euclideanSpinSphereActionContinuousMul : ContinuousMul (A E) := euclideanClifford_continuousMul E

/-- The Spin action restricts to the unit sphere. -/
instance euclideanSpinSphereMulAction : MulAction (S E) (U E) where
  smul a u := ⟨(euclideanSpinProjection a).val u.val, mem_sphere_zero_iff_norm.mpr (by
    rw [(euclideanSpinProjection a).property.1.norm_map_of_map_zero (map_zero _) u.val,
      norm_eq_of_mem_sphere u])⟩
  one_smul u := Subtype.ext (DFunLike.congr_fun (cliffordSpinLinearAction_one Q euclideanClifford_vector_injective) u.val)
  mul_smul a b u := Subtype.ext (DFunLike.congr_fun (cliffordSpinLinearAction_mul Q
    euclideanClifford_vector_injective a b) u.val)

@[simp] theorem euclideanSpinSphere_smul_val (a : S E) (u : U E) :
    (a • u : U E).val = (euclideanSpinProjection a).val u.val := rfl

instance euclideanSpinSphereContinuousSMul : ContinuousSMul (S E) (U E) where
  continuous_smul := by
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp euclideanSpinProjection_continuous).comp continuous_fst).clm_apply
      (continuous_subtype_val.comp continuous_snd)

/-- Product of the Clifford generators of two unit vectors. -/
def euclideanSpinReflectionPair (u v : U E) : S E :=
  ⟨ι Q u.val * ι Q v.val,
    let ⟨a, ha, _⟩ := cliffordSpin_reflectionPair_lift u v
    ha ▸ a.property⟩

/-- On the sphere this product acts by the two hyperplane reflections. -/
theorem euclideanSpinReflectionPair_smul (u v x : U E) :
    ((euclideanSpinReflectionPair u v) • x : U E).val =
      euclideanUnitReflection u (euclideanUnitReflection v x.val) := by
  obtain ⟨a, ha, hAct⟩ := cliffordSpin_reflectionPair_lift u v
  apply euclideanClifford_vector_injective
  change ι Q (cliffordSpinLinearAction Q euclideanClifford_vector_injective
    (euclideanSpinReflectionPair u v) x.val) = _
  rw [cliffordSpinLinearAction_ι]
  change (ι Q u.val * ι Q v.val) * ι Q x.val * star (ι Q u.val * ι Q v.val) = _
  rw [← ha, hAct]

/-- The product of two Clifford unit vectors depends continuously on the pair. -/
theorem euclideanSpinReflectionPair_continuous :
    Continuous (Function.uncurry (euclideanSpinReflectionPair (E := E))) := by
  let F := (ι Q).continuous_of_finiteDimensional.comp (continuous_subtype_val : Continuous (Subtype.val : U E → E))
  exact ((F.comp continuous_fst).mul (F.comp continuous_snd)).subtype_mk _

private theorem sumUnit_ne_zero (u : U E) (v : {y : U E // y ≠ -u}) :
    u.val + v.val.val ≠ 0 := by
  intro h
  exact v.property (Subtype.ext (eq_neg_of_add_eq_zero_right h))

private def bisectorUnit (u : U E) (v : {y : U E // y ≠ -u}) : U E :=
  ⟨‖u.val + v.val.val‖⁻¹ • (u.val + v.val.val), mem_sphere_zero_iff_norm.mpr (by
    have hn : 0 < ‖u.val + v.val.val‖ := norm_pos_iff.mpr (sumUnit_ne_zero u v)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne'])⟩

private theorem bisectorUnit_continuous (u : U E) : Continuous (bisectorUnit u) := by
  let f : {y : U E // y ≠ -u} → E := fun v => u.val + v.val.val
  have hf : Continuous f := continuous_const.add (continuous_subtype_val.comp continuous_subtype_val)
  exact ((hf.norm.inv₀ (fun v => norm_ne_zero_iff.mpr (sumUnit_ne_zero u v))).smul hf).subtype_mk _

omit [FiniteDimensional ℝ E] in
theorem euclideanUnitReflection_formula (v : U E) (x : E) :
    euclideanUnitReflection v x = -(2 * ⟪v.val, x⟫_ℝ) • v.val + x := by
  rw [euclideanUnitReflection, reflection_orthogonal_apply, reflection_singleton_apply, norm_eq_of_mem_sphere v]
  change -(2 • (⟪v.val, x⟫_ℝ / (1 : ℝ) ^ 2) • v.val - x) = _
  rw [one_pow, div_one, neg_sub]
  have hs : 2 • (⟪v.val, x⟫_ℝ • v.val) = (2 * ⟪v.val, x⟫_ℝ) • v.val := by
    rw [two_nsmul, ← add_smul, two_mul]
  rw [hs, neg_smul, sub_eq_add_neg, add_comm]

omit [FiniteDimensional ℝ E] in
private theorem unitReflection_self (u : U E) : euclideanUnitReflection u u.val = -u.val := by
  rw [euclideanUnitReflection_formula, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u]
  module

/-- A continuous Spin lift sending `u` to each direction other than
its antipode. -/
def euclideanSpinSphereSection (u : U E) : C({y : U E // y ≠ -u}, S E) where
  toFun v := euclideanSpinReflectionPair (bisectorUnit u v) u
  continuous_toFun := euclideanSpinReflectionPair_continuous.comp
    ((bisectorUnit_continuous u).prodMk continuous_const)

/-- The local section is a right inverse for the spherical orbit map. -/
theorem euclideanSpinSphereSection_smul (u : U E) (v : {y : U E // y ≠ -u}) :
    (euclideanSpinSphereSection u v) • u = v.val := by
  apply Subtype.ext
  change ((euclideanSpinReflectionPair (bisectorUnit u v) u) • u : U E).val = _
  rw [euclideanSpinReflectionPair_smul, unitReflection_self, euclideanUnitReflection_formula]
  let w := u.val + v.val.val
  have hw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr (sumUnit_ne_zero u v)
  have hInner : 2 * ⟪w, u.val⟫_ℝ = ‖w‖ ^ 2 := by
    dsimp [w]
    rw [inner_add_left, real_inner_self_eq_norm_sq, norm_add_sq_real,
      norm_eq_of_mem_sphere u, norm_eq_of_mem_sphere v.val, real_inner_comm v.val.val u.val]
    ring
  change -(2 * ⟪‖w‖⁻¹ • w, -u.val⟫_ℝ) • (‖w‖⁻¹ • w) + -u.val = v.val.val
  rw [inner_neg_right, real_inner_smul_left, smul_smul]
  have hCoeff : -(2 * (-(‖w‖⁻¹ * ⟪w, u.val⟫_ℝ))) * ‖w‖⁻¹ = 1 := by
    field_simp
    nlinarith only [hInner]
  rw [hCoeff, one_smul]
  dsimp [w]
  abel

end

end Uniruledness.AbelianCover
