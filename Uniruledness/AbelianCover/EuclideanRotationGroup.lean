import Uniruledness.AbelianCover.EuclideanSpinCover
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.NormDet
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Star.Unitary

/-! The oriented orthogonal operators form a topological group in
their operator topology, and the Spin projection is a homomorphism. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Set Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

private abbrev Rot := EuclideanRotationSpace E
private abbrev Q := negativeInnerProductForm E
private abbrev A (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  CliffordAlgebra (negativeInnerProductForm E)
private abbrev S (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  spinGroup (negativeInnerProductForm E)

local instance euclideanRotationGroupNormedGroup : NormedAddCommGroup (A E) := euclideanCliffordNormedGroup E
local instance euclideanRotationGroupNormedSpace : NormedSpace ℝ (A E) := euclideanCliffordNormedSpace E

/-- A Euclidean orthogonal operator is unitary in the real operator algebra. -/
theorem euclideanIsometry_mem_unitary (T : E →L[ℝ] E) (h : Isometry T) :
    T ∈ unitary (E →L[ℝ] E) := by
  let I : E ≃ₗᵢ[ℝ] E :=
    ⟨LinearEquiv.ofBijective T.toLinearMap ⟨h.injective,
      LinearMap.surjective_of_injective h.injective⟩,
      h.norm_map_of_map_zero (map_zero _)⟩
  have hI : (I : E →L[ℝ] E) = T := by ext; rfl
  rw [← hI, ← Unitary.coe_symm_linearIsometryEquiv_apply]
  exact (Unitary.linearIsometryEquiv.symm I).property

private theorem rotation_mem_unitary (T : Rot (E := E)) : T.val ∈ unitary (E →L[ℝ] E) :=
  euclideanIsometry_mem_unitary T.val T.property.1

private theorem rotation_adjoint (T : Rot (E := E)) :
    Isometry T.val.adjoint ∧ T.val.adjoint.toLinearMap.det = 1 := by
  let u : unitary (E →L[ℝ] E) := ⟨T.val, rotation_mem_unitary T⟩
  refine ⟨(AddMonoidHomClass.isometry_iff_norm T.val.adjoint).mpr (Unitary.norm_map u⁻¹), ?_⟩
  have h : T.val.adjoint * T.val = 1 := Unitary.star_mul_self_of_mem u.property
  have hd := congrArg (fun L : E →L[ℝ] E => L.toLinearMap.det) h
  change (T.val.adjoint.toLinearMap.comp T.val.toLinearMap).det = LinearMap.det LinearMap.id at hd
  rwa [LinearMap.det_comp, T.property.2, mul_one, LinearMap.det_id] at hd

/-- The group of rotations with operator composition and adjoint inversion. -/
instance euclideanRotationGroup : Group (Rot (E := E)) where
  mul T U := ⟨T.val * U.val, T.property.1.comp U.property.1, by
    change (T.val.toLinearMap.comp U.val.toLinearMap).det = 1
    rw [LinearMap.det_comp, T.property.2, U.property.2, mul_one]⟩
  mul_assoc a b c := Subtype.ext (mul_assoc a.val b.val c.val)
  one := ⟨1, isometry_id, LinearMap.det_id⟩
  one_mul a := Subtype.ext (one_mul a.val)
  mul_one a := Subtype.ext (mul_one a.val)
  inv T := ⟨T.val.adjoint, rotation_adjoint T⟩
  inv_mul_cancel a := Subtype.ext (Unitary.star_mul_self_of_mem (rotation_mem_unitary a))

/-- The operator topology is compatible with rotation multiplication
and inversion. -/
instance euclideanRotationTopologicalGroup : IsTopologicalGroup (Rot (E := E)) where
  continuous_mul := ((continuous_subtype_val.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  continuous_inv := (continuous_star.comp continuous_subtype_val).subtype_mk _

/-- The Euclidean Spin projection respects the group operations. -/
def euclideanSpinProjectionHom : S E →* Rot (E := E) where
  toFun := euclideanSpinProjection
  map_one' := Subtype.ext (ContinuousLinearMap.ext fun v =>
    DFunLike.congr_fun (cliffordSpinLinearAction_one Q euclideanClifford_vector_injective) v)
  map_mul' a b := Subtype.ext (ContinuousLinearMap.ext fun v =>
    DFunLike.congr_fun (cliffordSpinLinearAction_mul Q euclideanClifford_vector_injective a b) v)

private theorem isometry_abs_det_one (T : E →L[ℝ] E) (hT : Isometry T) :
    |T.toLinearMap.det| = 1 := by
  let L : E →ₗᵢ[ℝ] E := ⟨T.toLinearMap, hT.norm_map_of_map_zero (map_zero T)⟩
  rw [← LinearMap.normDet_eq_abs_det]
  exact L.normDet_eq_one

/-- A continuous family of orthogonal operators on a connected
parameter space is oriented whenever one member has determinant one. -/
def continuousRotationsOfIsometries {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    (T : C(X, E →L[ℝ] E)) (hT : ∀ x, Isometry (T x)) (b : X)
    (hb : (T b).toLinearMap.det = 1) : C(X, Rot (E := E)) := by
  have hD : ∀ x, (T x).toLinearMap.det = 1 := by
    intro x
    by_contra hn
    have hx : (T x).toLinearMap.det < 0 := lt_of_not_ge (fun hp =>
      hn ((abs_of_nonneg hp).symm.trans (isometry_abs_det_one (T x) (hT x))))
    have hb' : 0 ≤ (T b).toLinearMap.det := by rw [hb]; norm_num
    obtain ⟨y, hy⟩ := mem_range_of_exists_le_of_exists_ge
      (ContinuousLinearMap.continuous_det.comp T.continuous) ⟨x, hx.le⟩ ⟨b, hb'⟩
    have hy' := isometry_abs_det_one (T y) (hT y)
    change (T y).toLinearMap.det = 0 at hy
    rw [hy, abs_zero] at hy'
    exact zero_ne_one hy'
  exact ⟨fun x => ⟨T x, hT x, hD x⟩, T.continuous.subtype_mk _⟩

end

end Uniruledness.AbelianCover
