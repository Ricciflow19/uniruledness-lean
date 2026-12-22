import Uniruledness.AbelianCover.ToricIntegralClosedSurface

/-!
# The function-field transcendence degree of an integral closed curve
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The function field of an integral finite-type scheme has finite
transcendence degree over its ground field. -/
theorem integralFiniteTypeScheme_functionField_trdeg_fin
    {X : Scheme.{u}} [IsIntegral X] (g : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType g] :
    letI : Algebra K X.functionField := (genericPointGroundMap K g).toAlgebra
    ∃ n : ℕ, Algebra.trdeg K X.functionField = (n : Cardinal.{u}) := by
  let x := genericPoint X
  obtain ⟨_,⟨U,hU,rfl⟩,hx,_⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hRange : x ∈ Set.range hU.fromSpec := by rw [hU.range_fromSpec]; exact hx
  obtain ⟨p,hp⟩ := hRange
  let A := Γ(X,U)
  let j := hU.fromSpec
  letI : Nonempty U := ⟨⟨x,hx⟩⟩
  letI : Nonempty (Spec A) := ⟨p⟩
  letI : Algebra K A := (Spec.preimage (j ≫ g)).hom.toAlgebra
  letI : Algebra K X.functionField := (genericPointGroundMap K g).toAlgebra
  have hLoc : LocallyOfFiniteType (Spec.map (Spec.preimage (j ≫ g))) := by
    rw [Spec.map_preimage]
    infer_instance
  letI : Algebra.FiniteType K A := RingHom.finiteType_algebraMap.mp
    ((HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp hLoc)
  obtain ⟨n,hn⟩ := Cardinal.lt_aleph0.mp (trdeg_lt_aleph0_of_finiteType (R := K) (S := A))
  exact ⟨n,(affineChart_trdeg_eq_functionField K g j).symm.trans hn⟩

/-- An integral finite-type curve of dimension exactly one has
function-field transcendence degree one. -/
theorem integralFiniteTypeCurve_functionField_trdeg_one
    {X : Scheme.{u}} [IsIntegral X] (g : X ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType g]
    (hDim : ∀ x : X, coheight x ≤ 1) (hPoint : ∃ x : X, x ≠ genericPoint X) :
    letI : Algebra K X.functionField := (genericPointGroundMap K g).toAlgebra
    Algebra.trdeg K X.functionField = 1 := by
  letI : Algebra K X.functionField := (genericPointGroundMap K g).toAlgebra
  obtain ⟨n,hn⟩ := integralFiniteTypeScheme_functionField_trdeg_fin K g
  obtain ⟨x,hx⟩ := hPoint
  have hClosed := integralCurve_nonGeneric_isClosed X hDim x hx
  have hc := (integralFiniteTypeScheme_point_coheight_bounds K g n hn x).2 hClosed
  have hOne := integralCurve_nonGeneric_coheight_one X hDim x hx
  have he : n = 1 := by
    rw [hOne] at hc
    exact_mod_cast hc.symm
  rw [hn,he]
  norm_num

variable [CharZero K] [IsAlgClosed K]

/-- Each actual integral closed curve of the toric scheme has
function-field transcendence degree one over the ground field. -/
theorem ToricIntegralClosedCurve.trdeg_eq_one (C : ToricIntegralClosedCurve K) :
    letI := C.integral
    letI : Algebra K C.toScheme.functionField :=
      (genericPointGroundMap K (C.inclusion ≫ toricStructureMap K)).toAlgebra
    Algebra.trdeg K C.toScheme.functionField = 1 := by
  letI := C.integral
  letI := C.proper K
  exact integralFiniteTypeCurve_functionField_trdeg_one K
    (C.inclusion ≫ toricStructureMap K) C.coheight_le_one C.hasNonGenericPoint

end

end Uniruledness.AbelianCover
