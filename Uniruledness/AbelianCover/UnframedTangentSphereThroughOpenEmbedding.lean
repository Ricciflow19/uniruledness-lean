import Uniruledness.AbelianCover.TangentRangeTransferThroughOpenDiffeomorph
import Uniruledness.AbelianCover.ImmersionProjectionAtPoint
import Uniruledness.AbelianCover.ProjectionSphereFreeHomotopy
import Uniruledness.AbelianCover.SphereLiftThroughSecondHomotopy

/-! An odd tangent sphere survives an open embedding of a common
retained region when that region surjects on the source's second
homotopy. This is the non-spin obstruction needed after circle
surgery. -/

namespace Uniruledness.AbelianCover

open CliffordAlgebra Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

variable {D G X Y J : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold (Model D) ∞ X]
  [TopologicalSpace Y] [ChartedSpace G Y] [IsManifold (Model G) ∞ Y]
  [Fintype J] [DecidableEq J]

private abbrev C₀ := EuclideanSpace ℝ J
private abbrev A₀ := CliffordAlgebra (negativeInnerProductForm (C₀ (J := J)))

local instance unframedSphereNormedGroup : NormedAddCommGroup (A₀ (J := J)) :=
  euclideanCliffordNormedGroup (C₀ (J := J))
local instance unframedSphereNormedSpace : NormedSpace ℝ (A₀ (J := J)) :=
  euclideanCliffordNormedSpace (C₀ (J := J))

/-- A smooth manifold has a sphere whose pulled-back tangent
ranges in a Euclidean embedding cannot be given a continuous
orthonormal frame of the stated rank. -/
def HasUnframedTangentSphere {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [TopologicalSpace W] [ChartedSpace V W] (J : Type*) [Fintype J] : Prop :=
  ∃ (m : ℕ) (e : W → Euc m),
    ContMDiff (Model V) (Model (Euc m)) ∞ e ∧ IsClosedEmbedding e ∧
    (∀ x, Injective (mfderiv (Model V) (Model (Euc m)) e x)) ∧
    ∃ s : C(OnePoint ℂ, W),
      ¬ ∃ v : C(OnePoint ℂ, J → Euc m), (∀ z, Orthonormal ℝ (v z)) ∧
        ∀ z, Submodule.span ℝ (range (v z)) = (mvfderiv (Model V) e (s z)).toLinearMap.range

set_option maxHeartbeats 11000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- A continuous sphere with nontrivial tangent framing can be
moved into a retained open subset, using surjectivity on second
homotopy, and carried through any smooth open embedding. Its
image still has nontrivial tangent framing in the new manifold. -/
theorem exists_unframed_tangent_sphere_through_openEmbedding
    [T2Space Y] [CompactSpace Y] [Nonempty Y] [PathConnectedSpace X]
    (hX : HasUnframedTangentSphere (V := D) (W := X) J)
    (hDimX : finrank ℝ D = Fintype.card J)
    (hDimY : finrank ℝ G = Fintype.card J)
    (hJ : 3 ≤ Fintype.card J) (u : sphere (0 : C₀ (J := J)) 1)
    (U : Opens X) (j : U → Y) (hj : IsLocalDiffeomorph (Model D) (Model G) ∞ j)
    (hInj : Injective j) (u₀ : U)
    (hSurj : Surjective (homotopyGroupInducedMap (N := Fin 2) (x := u₀)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) rfl))
    {n : ℕ} (eY : Y → Euc n) (heY : ContMDiff (Model G) (Model (Euc n)) ∞ eY)
    (hEmbY : IsClosedEmbedding eY)
    (hImmY : ∀ y, Injective (mfderiv (Model G) (Model (Euc n)) eY y)) :
    ∃ z : C(OnePoint ℂ, U), z OnePoint.infty = u₀ ∧
      ¬ ∃ v : C(OnePoint ℂ, J → Euc n), (∀ w, Orthonormal ℝ (v w)) ∧
        ∀ w, Submodule.span ℝ (range (v w)) = (mvfderiv (Model G) eY (j (z w))).toLinearMap.range := by
  obtain ⟨m, eX, heX, hEmbX, hImmX, s, hOdd⟩ := hX
  let f : C(U, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let jC : C(U, Y) := ⟨j, hj.contMDiff.continuous⟩
  obtain ⟨z, hz, hHom⟩ := exists_sphere_lift_homotopic_of_secondHomotopy_surjective
    f u₀ hSurj s (PathConnectedSpace.somePath u₀.val (s OnePoint.infty))
  obtain ⟨P, hP⟩ := exists_based_tangent_projection_of_immersion (J := J) hDimX eX heX hImmX
    ((f.comp z) OnePoint.infty)
  obtain ⟨Q, hQ⟩ := exists_based_tangent_projection_of_immersion (J := J) hDimY eY heY hImmY
    ((jC.comp z) OnePoint.infty)
  obtain ⟨L, hL, hMap, hInject⟩ := exists_tangentRange_transfer_through_openDiffeomorph
    U j hj hInj eX heX hImmX eY heY hEmbY hImmY
  refine ⟨z, hz, ?_⟩
  rintro ⟨v, hv, hV⟩
  have hQSpin := (Q.sphereSpinSign_eq_one_iff_unbased_frame u hJ (jC.comp z) rfl).mpr
    ⟨v, hv, fun w => (hV w).trans (hQ _).symm⟩
  have hPSpin := sphereSpinSign_eq_one_of_projection_range_injection P Q u hJ
    (f.comp z) rfl (jC.comp z) rfl (L ∘ z) (hL.comp z.continuous)
    (fun w => by rw [hP, hQ]; exact hMap (z w))
    (fun w => by rw [hQ]; exact hInject (z w)) hQSpin
  obtain ⟨w, hw, hW⟩ := (P.sphereSpinSign_eq_one_iff_unbased_frame u hJ (f.comp z) rfl).mp hPSpin
  obtain ⟨w', hw', hW'⟩ := projectionSphereFrame_of_homotopic P hHom.symm w hw hW
  exact hOdd ⟨w', hw', fun w => (hW' w).trans (hP (s w))⟩

/-- The unframed tangent sphere survives in the target of the
smooth open embedding. -/
theorem HasUnframedTangentSphere.of_openEmbedding_surjective_secondHomotopy
    [T2Space Y] [CompactSpace Y] [Nonempty Y] [PathConnectedSpace X]
    (hX : HasUnframedTangentSphere (V := D) (W := X) J)
    (hDimX : finrank ℝ D = Fintype.card J)
    (hDimY : finrank ℝ G = Fintype.card J)
    (hJ : 3 ≤ Fintype.card J) (u : sphere (0 : C₀ (J := J)) 1)
    (U : Opens X) (j : U → Y) (hj : IsLocalDiffeomorph (Model D) (Model G) ∞ j)
    (hInj : Injective j) (u₀ : U)
    (hSurj : Surjective (homotopyGroupInducedMap (N := Fin 2) (x := u₀)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X)) rfl)) :
    HasUnframedTangentSphere (V := G) (W := Y) J := by
  obtain ⟨n, e, he, hEmb, hImm⟩ := exists_embedding_euclidean_of_compact
    (I := Model G) (M := Y)
  obtain ⟨z, _, hOdd⟩ := exists_unframed_tangent_sphere_through_openEmbedding
    hX hDimX hDimY hJ u U j hj hInj u₀ hSurj e he hEmb hImm
  let jC : C(U, Y) := ⟨j, hj.contMDiff.continuous⟩
  exact ⟨n, e, he, hEmb, hImm, jC.comp z, hOdd⟩

end

end Uniruledness.AbelianCover
