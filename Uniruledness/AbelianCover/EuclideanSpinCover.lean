import Uniruledness.AbelianCover.EuclideanSpinCompact
import Mathlib.Topology.Covering.Quotient

/-! The Euclidean Spin projection is a covering of the space of
orientation-preserving orthogonal operators. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Set Topology
open scoped ContinuousMap

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Q := negativeInnerProductForm E
private abbrev A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  CliffordAlgebra (negativeInnerProductForm E)
private abbrev S (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  spinGroup (negativeInnerProductForm E)

/-- The space of orientation-preserving orthogonal operators with
the operator topology. -/
abbrev EuclideanRotationSpace (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  {T : E →L[ℝ] E // Isometry T ∧ T.toLinearMap.det = 1}

local instance euclideanSpinCoverNormedGroup : NormedAddCommGroup (A E) := euclideanCliffordNormedGroup E
local instance euclideanSpinCoverNormedSpace : NormedSpace ℝ (A E) := euclideanCliffordNormedSpace E
local instance euclideanSpinCoverContinuousMul : ContinuousMul (A E) := euclideanClifford_continuousMul E
local instance euclideanSpinCoverContinuousStar : ContinuousStar (A E) := euclideanClifford_continuousStar E

omit [FiniteDimensional ℝ E] in
/-- A Euclidean vector is determined by its Clifford generator. -/
theorem euclideanClifford_vector_injective : Injective (ι (negativeInnerProductForm E)) := by
  intro v w h
  have hZero : ι (negativeInnerProductForm E) (v - w) = 0 := by rw [map_sub, h, sub_self]
  have hForm : Q (v - w) = 0 := by
    apply FaithfulSMul.algebraMap_injective ℝ (A E)
    rw [← ι_sq_scalar, hZero, zero_mul, map_zero]
  rw [negativeInnerProductForm_apply, neg_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0)] at hForm
  exact sub_eq_zero.mp (norm_eq_zero.mp hForm)

private def spinEndHom : S E →* Module.End ℝ E where
  toFun := cliffordSpinLinearAction (negativeInnerProductForm E) euclideanClifford_vector_injective
  map_one' := cliffordSpinLinearAction_one (negativeInnerProductForm E) euclideanClifford_vector_injective
  map_mul' := cliffordSpinLinearAction_mul (negativeInnerProductForm E) euclideanClifford_vector_injective

private def spinContinuousAction (a : S E) : E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap (spinEndHom a)

/-- The kernel of the Euclidean Spin action. -/
def euclideanSpinProjectionKernel (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] :
    Subgroup (spinGroup (negativeInnerProductForm E)) :=
  (spinEndHom (E := E)).ker

set_option maxHeartbeats 7500000 in
private theorem spinContinuousAction_continuous : Continuous (spinContinuousAction (E := E)) := by
  let : FiniteDimensional ℝ (A E) := euclideanClifford_finiteDimensional E
  let i : E →L[ℝ] A E := LinearMap.toContinuousLinearMap (ι (negativeInnerProductForm E))
  obtain ⟨p₀, hp⟩ := (ι (negativeInnerProductForm E)).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr euclideanClifford_vector_injective)
  let p : A E →L[ℝ] E := LinearMap.toContinuousLinearMap p₀
  let L : A E →ₗ[ℝ] (A E →L[ℝ] A E) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ (A E))
  let R : A E →ₗ[ℝ] (A E →L[ℝ] A E) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.flip (LinearMap.mul ℝ (A E)))
  have hL : Continuous (fun a : S E => L a.val) :=
    L.continuous_of_finiteDimensional.comp continuous_subtype_val
  have hR : Continuous (fun a : S E => R (star a.val)) :=
    R.continuous_of_finiteDimensional.comp (continuous_star.comp continuous_subtype_val)
  have hC : Continuous (fun a : S E => p.comp ((R (star a.val)).comp ((L a.val).comp i))) :=
    continuous_const.clm_comp (hR.clm_comp (hL.clm_comp continuous_const))
  have hEq (a : S E) :
      p.comp ((R (star a.val)).comp ((L a.val).comp i)) = spinContinuousAction a := by
    apply ContinuousLinearMap.ext
    intro v
    change p₀ (a.val * ι (negativeInnerProductForm E) v * star a.val) = cliffordSpinLinearAction (negativeInnerProductForm E) euclideanClifford_vector_injective a v
    rw [← cliffordSpinLinearAction_ι (negativeInnerProductForm E) euclideanClifford_vector_injective]
    exact DFunLike.congr_fun hp _
  exact hC.congr hEq

/-- The Euclidean Spin projection, as a map to rotations. -/
def euclideanSpinProjection : S E → EuclideanRotationSpace E := fun a =>
  ⟨spinContinuousAction a, (AddMonoidHomClass.isometry_iff_norm (spinContinuousAction a)).mpr (fun v => by
    have h := cliffordSpinLinearAction_preserves (negativeInnerProductForm E) euclideanClifford_vector_injective a v
    rw [negativeInnerProductForm_apply, negativeInnerProductForm_apply, neg_inj,
      sq_eq_sq_iff_abs_eq_abs, abs_norm, abs_norm] at h
    exact h), cliffordSpin_euclidean_action_det_one euclideanClifford_vector_injective a⟩

/-- The Spin projection is continuous. -/
theorem euclideanSpinProjection_continuous : Continuous (euclideanSpinProjection (E := E)) :=
  spinContinuousAction_continuous.subtype_mk _

/-- Every orientation-preserving orthogonal operator has a lift. -/
theorem euclideanSpinProjection_surjective : Surjective (euclideanSpinProjection (E := E)) := by
  intro T
  have hInj := T.2.1.injective
  let L := LinearEquiv.ofBijective T.1.toLinearMap ⟨hInj, LinearMap.surjective_of_injective hInj⟩
  let D : E ≃ₗᵢ[ℝ] E :=
    { toLinearEquiv := L
      norm_map' := T.2.1.norm_map_of_map_zero (map_zero T.1) }
  have hDet : D.toLinearMap.det = 1 := T.2.2
  obtain ⟨a, ha⟩ := cliffordSpin_lift_of_det_one D hDet
  refine ⟨a, Subtype.ext (ContinuousLinearMap.ext fun v => ?_)⟩
  apply euclideanClifford_vector_injective
  rw [show (euclideanSpinProjection a).1 v = cliffordSpinLinearAction (negativeInnerProductForm E) euclideanClifford_vector_injective a v by rfl,
    cliffordSpinLinearAction_ι]
  exact ha v

/-- The kernel of the linear Spin action is contained in the two
scalar points. -/
private theorem spinEndHom_ker_discrete : IsDiscrete (spinEndHom (E := E)).ker.carrier := by
  have hSubset : (spinEndHom (E := E)).ker.carrier ⊆
      (Subtype.val : S E → A E) ⁻¹' {1, -1} := by
    intro a ha
    have hA : spinEndHom a = 1 := ha
    have hEq (v : E) : a.val * ι (negativeInnerProductForm E) v * star a.val =
        (1 : S E).val * ι (negativeInnerProductForm E) v * star (1 : S E).val := by
      rw [← cliffordSpinLinearAction_ι (negativeInnerProductForm E) euclideanClifford_vector_injective,
        ← cliffordSpinLinearAction_ι (negativeInnerProductForm E) euclideanClifford_vector_injective]
      change ι (negativeInnerProductForm E) (spinEndHom a v) = ι (negativeInnerProductForm E) (spinEndHom 1 v)
      rw [hA, map_one]
    rcases cliffordSpin_same_euclidean_action_eq_or_neg a 1 hEq with h | h
    · exact mem_insert_iff.mpr (Or.inl h)
    · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr h))
  exact (((finite_singleton (-1 : A E)).insert 1).preimage Subtype.val_injective.injOn).isDiscrete.mono hSubset

/-- The Euclidean Spin projection is the quotient covering associated
to its two-element kernel. -/
theorem euclideanSpinProjection_isQuotientCovering (u : sphere (0 : E) 1) :
    IsQuotientCoveringMap (euclideanSpinProjection (E := E)) (euclideanSpinProjectionKernel E) := by
  let : CompactSpace (S E) := euclideanSpin_compactSpace u
  let : IsTopologicalGroup (S E) := euclideanSpin_isTopologicalGroup
  have hQ := IsQuotientMap.of_surjective_continuous
    (euclideanSpinProjection_surjective (E := E)) euclideanSpinProjection_continuous
  have hOrbit {a b : S E} : euclideanSpinProjection a = euclideanSpinProjection b ↔
      b * a⁻¹ ∈ (spinEndHom (E := E)).ker := by
    have hEq : euclideanSpinProjection a = euclideanSpinProjection b ↔ spinEndHom a = spinEndHom b := by
      constructor
      · intro h
        exact congrArg (fun T : EuclideanRotationSpace E => T.1.toLinearMap) h
      · intro h
        exact Subtype.ext (ContinuousLinearMap.ext fun v => DFunLike.congr_fun h v)
    rw [hEq]
    change spinEndHom a = spinEndHom b ↔ spinEndHom (b * a⁻¹) = 1
    constructor
    · intro h
      rw [map_mul, ← h, ← map_mul, mul_inv_cancel, map_one]
    · intro h
      calc
        spinEndHom a = 1 * spinEndHom a := (one_mul _).symm
        _ = spinEndHom (b * a⁻¹) * spinEndHom a := by rw [h]
        _ = spinEndHom (b * a⁻¹ * a) := (map_mul _ _ _).symm
        _ = spinEndHom b := by simp [mul_assoc]
  exact hQ.isQuotientCoveringMap_of_subgroup _ spinEndHom_ker_discrete hOrbit

/-- In positive dimension the Euclidean Spin projection is a
topological covering map. -/
theorem euclideanSpinProjection_isCovering (u : sphere (0 : E) 1) :
    IsCoveringMap (euclideanSpinProjection (E := E)) :=
  (euclideanSpinProjection_isQuotientCovering u).isCoveringMap

end

end Uniruledness.AbelianCover
