import Uniruledness.AbelianCover.SmoothMarkedBoundaryCollar

/-! Two marked smooth collars of the boundary can be carried
through retained interior surgery maps and separated within
disjoint open neighborhoods. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

variable {E E' F G H H' K L P Q M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace L]
  [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace Q] [ChartedSpace H' Q]
  [TopologicalSpace M] [ChartedSpace K M] [TopologicalSpace N] [ChartedSpace L N]
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {J : ModelWithCorners ℝ F K} {K' : ModelWithCorners ℝ G L}
  [IsManifold J ∞ M] [IsManifold K' ∞ N] [BoundarylessManifold I P] [BoundarylessManifold I' Q]

/-- Two smooth marked collars whose disjoint zero slices cover
the entire boundary. -/
structure SmoothBoundaryCollarPair
    (I : ModelWithCorners ℝ E H) (I' : ModelWithCorners ℝ E' H') (J : ModelWithCorners ℝ F K)
    (P Q M : Type) [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace Q] [ChartedSpace H' Q]
    [TopologicalSpace M] [ChartedSpace K M] where
  lower : SmoothMarkedBoundaryCollar I J P M
  upper : SmoothMarkedBoundaryCollar I' J Q M
  disjoint : Disjoint (range lower.zeroSection) (range upper.zeroSection)
  covers : J.boundary M ⊆ range lower.zeroSection ∪ range upper.zeroSection

namespace SmoothBoundaryCollarPair

/-- A retained boundary identification transports both marked
smooth collars, and the two markings still account for the full
new boundary. -/
theorem exists_transfer_along_boundary_equiv [CompactSpace P] [CompactSpace Q]
    (C : SmoothBoundaryCollarPair I I' J P Q M) (U : Opens M)
    (j : U → N) (hj : IsLocalDiffeomorph J K' ∞ j) (hInj : Injective j)
    (B : J.boundary M ≃ K'.boundary N)
    (hB : ∀ x : J.boundary M, ∃ z : U, z.val = x.val ∧ (B x).val = j z) :
    ∃ C' : SmoothBoundaryCollarPair I I' K' P Q N,
      (∀ p, C'.lower.zeroBoundary p = B (C.lower.zeroBoundary p)) ∧
      ∀ q, C'.upper.zeroBoundary q = B (C.upper.zeroBoundary q) := by
  obtain ⟨A, hA⟩ := C.lower.exists_transfer_along_boundary_equiv U j hj hInj B hB
  obtain ⟨A', hA'⟩ := C.upper.exists_transfer_along_boundary_equiv U j hj hInj B hB
  have hDisj : Disjoint (range A.zeroSection) (range A'.zeroSection) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨p, rfl⟩ ⟨q, he⟩
    have he' : A'.zeroBoundary q = A.zeroBoundary p := Subtype.ext he
    have hs := B.injective ((hA' q).symm.trans (he'.trans (hA p)))
    exact Set.disjoint_left.mp C.disjoint (mem_range_self p)
      (show C.lower.zeroSection p ∈ range C.upper.zeroSection from ⟨q, congrArg Subtype.val hs⟩)
  have hCover : K'.boundary N ⊆ range A.zeroSection ∪ range A'.zeroSection := by
    intro y hy
    let z := B.symm ⟨y, hy⟩
    have hZ := C.covers z.property
    rcases hZ with ⟨p, hp⟩ | ⟨q, hq⟩
    · have hp' : C.lower.zeroBoundary p = z := Subtype.ext hp
      exact Or.inl ⟨p, congrArg Subtype.val ((hA p).trans ((congrArg B hp').trans (B.apply_symm_apply _)))⟩
    · have hq' : C.upper.zeroBoundary q = z := Subtype.ext hq
      exact Or.inr ⟨q, congrArg Subtype.val ((hA' q).trans ((congrArg B hq').trans (B.apply_symm_apply _)))⟩
  exact ⟨⟨A, A', hDisj, hCover⟩, hA, hA'⟩

/-- Shrinking both smooth collars separates their open regions,
without changing their marked boundary parametrizations. -/
theorem exists_disjoint_regions [CompactSpace P] [CompactSpace Q] [T2Space M] [NormalSpace M]
    (C : SmoothBoundaryCollarPair I I' J P Q M) :
    ∃ C' : SmoothBoundaryCollarPair I I' J P Q M,
      Disjoint (C'.lower.region : Set M) C'.upper.region ∧
      C'.lower.zeroSection = C.lower.zeroSection ∧ C'.upper.zeroSection = C.upper.zeroSection := by
  have hCl := (isCompact_range C.lower.zeroSection.continuous).isClosed
  have hCu := (isCompact_range C.upper.zeroSection.continuous).isClosed
  obtain ⟨O, O', hO, hO', hLo, hHi, hDisj⟩ := normal_separation hCl hCu C.disjoint
  obtain ⟨A, hA, hAR⟩ := C.lower.exists_shrink_into_open (⟨O, hO⟩ : Opens M)
    (fun p => hLo (mem_range_self p))
  obtain ⟨A', hA', hA'R⟩ := C.upper.exists_shrink_into_open (⟨O', hO'⟩ : Opens M)
    (fun q => hHi (mem_range_self q))
  have hD : Disjoint (range A.zeroSection) (range A'.zeroSection) := by rw [hA, hA']; exact C.disjoint
  have hC : J.boundary M ⊆ range A.zeroSection ∪ range A'.zeroSection := by rw [hA, hA']; exact C.covers
  exact ⟨⟨A, A', hD, hC⟩, hDisj.mono hAR hA'R, hA, hA'⟩

end SmoothBoundaryCollarPair

end

end Uniruledness.AbelianCover
