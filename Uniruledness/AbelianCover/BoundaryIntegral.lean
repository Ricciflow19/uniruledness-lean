import Mathlib.Topology.Sets.OpenCover
import Uniruledness.AbelianCover.BoundaryChartCommonPoint
import Uniruledness.AbelianCover.ExplicitBoundaryCharts
import Uniruledness.AppendixA.ToricBoundaryLineBundleRestriction

/-!
# Integrality of the ray-zero boundary from its affine chart cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [IsAlgClosed K]

set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The reduced ray-zero boundary is integral: its charts are integral
polynomial quotients and all of them have a common point. -/
theorem rayZeroBoundary_isIntegral : IsIntegral (rayBoundary K 0) := by
  let A := rayBoundary K 0
  let a := rayBoundaryInclusion K 0
  let C := boundaryZeroChartCover K
  let U (i : C.I₀) := (C.f i).opensRange
  have hCover : (Set.univ : Set A) ⊆ ⋃ i : C.I₀, (U i : Set A) := by
    intro x _
    obtain ⟨y, hy⟩ := C.covers x
    exact Set.mem_iUnion.mpr ⟨C.idx x, y, hy⟩
  obtain ⟨x, hx⟩ := rayZeroBoundary_exists_commonChartPoint K
  have hxU (i : C.I₀) : x ∈ U i := by
    change x ∈ Set.range (pullback.fst a (maximalChartInclusion K i.val))
    rw [Scheme.Pullback.range_fst]
    exact hx i.val i.property
  have hPair : Pairwise (fun i j : C.I₀ => ¬ Disjoint (U i) (U j)) := by
    intro i j _ hd
    have h : U i ⊓ U j = ⊥ := disjoint_iff.mp hd
    have hm : x ∈ U i ⊓ U j := ⟨hxU i, hxU j⟩
    simpa only [h, Opens.mem_bot] using hm
  have hLocal (i : C.I₀) : IsPreirreducible (U i : Set A) := by
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp i.property
    let Q := hBranchBoundaryQuotient K j
    let J := Ideal.span {(MvPolynomial.X j : MvPolynomial (Fin 3) K)}
    let _ : J.IsPrime := by
      simpa only [Set.image_singleton] using
        (MvPolynomial.span_X_image_isPrime (R := K) ({j} : Set (Fin 3)))
    let _ : IsDomain Q := inferInstanceAs (IsDomain (MvPolynomial (Fin 3) K ⧸ J))
    obtain ⟨e, _⟩ := hBranchBoundaryChart_quotient K i.val j hj
    let b : Spec (CommRingCat.of Q) ≅ C.X i :=
      e ≪≫ pullbackSymmetry (maximalChartInclusion K i.val) a
    let f := b.hom ≫ C.f i
    have hbSurj : Function.Surjective b.hom := fun z =>
      ⟨b.inv z, congrArg (fun g : C.X i ⟶ C.X i => g z) b.inv_hom_id⟩
    have hRange : Set.range f = (U i : Set A) := by
      change Set.range ((C.f i : C.X i → A) ∘ b.hom) = Set.range (C.f i)
      rw [Set.range_comp, Set.range_eq_univ.mpr hbSurj, Set.image_univ]
    let _ : IrreducibleSpace (Spec (CommRingCat.of Q)) :=
      inferInstanceAs (IrreducibleSpace (PrimeSpectrum Q))
    have hIrr := (IrreducibleSpace.isIrreducible_univ (Spec (CommRingCat.of Q))).image
      f f.continuous.continuousOn
    rw [Set.image_univ, hRange] at hIrr
    exact hIrr.2
  have hPre : IsPreirreducible (Set.univ : Set A) :=
    IsPreirreducible.of_subset_iUnion hPair hLocal isOpen_univ hCover
  let _ : PreirreducibleSpace A := ⟨hPre⟩
  have hIrr : IrreducibleSpace A := ⟨⟨x⟩⟩
  exact (isIntegral_iff_irreducibleSpace_and_isReduced A).mpr ⟨hIrr, rayBoundary_isReduced K 0⟩

end Uniruledness.AbelianCover
