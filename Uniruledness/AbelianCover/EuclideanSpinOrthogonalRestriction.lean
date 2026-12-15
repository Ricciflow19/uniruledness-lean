import Uniruledness.AbelianCover.CliffordSpinIsometryMap
import Uniruledness.AbelianCover.EuclideanSpinSphereAction

/-! Restriction of a rotation fixing a unit vector to its orthogonal
complement, and compatibility of Spin actions with inclusions. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Set Submodule
open scoped InnerProductSpace

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

private abbrev A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  CliffordAlgebra (negativeInnerProductForm E)
private abbrev S (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  spinGroup (negativeInnerProductForm E)
private abbrev U (E : Type*) [NormedAddCommGroup E] := sphere (0 : E) 1

local instance euclideanSpinOrthogonalRestrictionNormedGroup : NormedAddCommGroup (A E) := euclideanCliffordNormedGroup E
local instance euclideanSpinOrthogonalRestrictionNormedSpace : NormedSpace ℝ (A E) := euclideanCliffordNormedSpace E

/-- Isometric inclusions intertwine the Clifford Spin actions on vectors. -/
theorem euclideanSpinMap_action (f : negativeInnerProductForm E →qᵢ negativeInnerProductForm F)
    (a : S E) (v : E) :
    (euclideanSpinProjection (cliffordSpinMap f a)).val (f v) =
      f ((euclideanSpinProjection a).val v) := by
  apply euclideanClifford_vector_injective
  change ι (negativeInnerProductForm F) (cliffordSpinLinearAction _ euclideanClifford_vector_injective
    (cliffordSpinMap f a) (f v)) = ι (negativeInnerProductForm F)
      (f (cliffordSpinLinearAction _ euclideanClifford_vector_injective a v))
  rw [cliffordSpinLinearAction_ι (negativeInnerProductForm F) euclideanClifford_vector_injective,
    ← map_apply_ι f (cliffordSpinLinearAction (negativeInnerProductForm E) euclideanClifford_vector_injective a v),
    cliffordSpinLinearAction_ι (negativeInnerProductForm E) euclideanClifford_vector_injective]
  change CliffordAlgebra.map f a.val * ι (negativeInnerProductForm F) (f v) *
    star (CliffordAlgebra.map f a.val) = _
  rw [map_mul, map_mul, map_apply_ι, cliffordMap_star]

/-- An isometric inclusion induces a continuous map of Euclidean Spin groups. -/
theorem euclideanSpinMap_continuous (f : negativeInnerProductForm E →qᵢ negativeInnerProductForm F) :
    Continuous (cliffordSpinMap f) := by
  let : FiniteDimensional ℝ (A E) := euclideanClifford_finiteDimensional E
  exact ((CliffordAlgebra.map f).toLinearMap.continuous_of_finiteDimensional.comp
    continuous_subtype_val).subtype_mk _

/-- The same action viewed as a linear isometric equivalence. -/
def euclideanSpinLinearEquiv (a : S E) : E ≃ₗᵢ[ℝ] E where
  toLinearEquiv := (cliffordSpinIsometry (negativeInnerProductForm E)
    euclideanClifford_vector_injective a).toLinearEquiv
  norm_map' := (euclideanSpinProjection a).property.1.norm_map_of_map_zero (map_zero _)

/-- The quadratic isometry of the orthogonal complement into the
ambient Euclidean space. -/
def euclideanOrthogonalInclusion (u : U E) :
    (negativeInnerProductForm (ℝ ∙ u.val)ᗮ) →qᵢ negativeInnerProductForm E where
  toLinearMap := (ℝ ∙ u.val)ᗮ.subtype
  map_app' _ := by simp

omit [FiniteDimensional ℝ E] in
private theorem orthogonalInvariant (u : U E) (T : E ≃ₗᵢ[ℝ] E) (hT : T u.val = u.val) :
    (ℝ ∙ u.val)ᗮ ≤ ((ℝ ∙ u.val)ᗮ).comap T.toLinearMap := by
  intro v hv
  change T v ∈ (ℝ ∙ u.val)ᗮ
  rw [mem_orthogonal_singleton_iff_inner_right] at hv ⊢
  rw [← hT, LinearIsometryEquiv.inner_map_map, hv]

omit [FiniteDimensional ℝ E] in
private theorem restricted_mapQ_eq_id (u : U E) (T : E ≃ₗᵢ[ℝ] E) (hT : T u.val = u.val) :
    let W := (ℝ ∙ u.val)ᗮ
    W.mapQ W T.toLinearMap (orthogonalInvariant u T hT) = LinearMap.id := by
  intro W
  apply LinearMap.ext
  intro q
  obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W q
  rw [Submodule.mapQ_apply, LinearMap.id_apply]
  apply (Submodule.Quotient.eq W).mpr
  change T v - v ∈ (ℝ ∙ u.val)ᗮ
  rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_right, ← hT, LinearIsometryEquiv.inner_map_map,
    hT, sub_self]

/-- A rotation fixing a unit vector restricts to an isometry on the
orthogonal complement. -/
def euclideanOrthogonalRestriction (u : U E) (T : E ≃ₗᵢ[ℝ] E) (hT : T u.val = u.val) :
    (ℝ ∙ u.val)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ u.val)ᗮ := by
  let W := (ℝ ∙ u.val)ᗮ
  let L : W →ₗ[ℝ] W := T.toLinearMap.restrict (fun v hv => orthogonalInvariant u T hT hv)
  have hInv : T.symm u.val = u.val := T.symm_apply_eq.mpr hT.symm
  let L' : W →ₗ[ℝ] W := T.symm.toLinearMap.restrict (fun v hv => orthogonalInvariant u T.symm hInv hv)
  refine ⟨LinearEquiv.ofLinearMap L L' ?_ ?_, fun v => T.norm_map v.val⟩
  · ext v
    exact T.apply_symm_apply (v : E)
  · ext v
    exact T.symm_apply_apply (v : E)

/-- A rotation fixing a unit vector and its restricted isometry
have the same determinant. -/
theorem euclideanOrthogonalRestriction_det (u : U E) (T : E ≃ₗᵢ[ℝ] E) (hT : T u.val = u.val) :
    (euclideanOrthogonalRestriction u T hT).toLinearMap.det = T.toLinearMap.det := by
  have h := LinearMap.det_eq_det_mul_det (ℝ ∙ u.val)ᗮ T.toLinearMap (orthogonalInvariant u T hT)
  rw [restricted_mapQ_eq_id u T hT, LinearMap.det_id, mul_one] at h
  exact h.symm

omit [FiniteDimensional ℝ E] in
/-- Two linear maps that agree on a unit vector and its orthogonal
complement agree everywhere. -/
theorem linearMap_eq_of_orthogonal_and_unit (u : U E) (T T' : E →ₗ[ℝ] E)
    (hUnit : T u.val = T' u.val) (hOrth : ∀ v : (ℝ ∙ u.val)ᗮ, T v.val = T' v.val) : T = T' := by
  ext v
  let t := ⟪u.val, v⟫_ℝ
  let w : (ℝ ∙ u.val)ᗮ := ⟨v - t • u.val, by
    rw [mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere u]
    simp [t]⟩
  have hw : v = w.val + t • u.val := by
    change v = v - t • u.val + t • u.val
    rw [sub_add_cancel]
  rw [hw, map_add, map_add, hOrth w, map_smul, map_smul, hUnit]

end

end Uniruledness.AbelianCover
