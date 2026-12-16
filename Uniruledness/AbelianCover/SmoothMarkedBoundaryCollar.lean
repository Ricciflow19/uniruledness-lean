import Uniruledness.AbelianCover.HalfSpaceCollarInterior
import Uniruledness.AbelianCover.SmoothProductCollarTransfer

/-! Preserve a marked smooth boundary collar through a smooth
open inclusion defined on a retained part of the manifold. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev HalfLine := EuclideanHalfSpace 1
private abbrev H₁ := 𝓡∂ 1

variable {E F G H K L P M N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace L]
  [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace M] [ChartedSpace K M]
  [TopologicalSpace N] [ChartedSpace L N]

/-- A smooth boundary collar with a specified parametrization
of the zero slice. -/
structure SmoothMarkedBoundaryCollar (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)
    (P M : Type) [TopologicalSpace P] [ChartedSpace H P] [TopologicalSpace M] [ChartedSpace K M] where
  region : Opens M
  interval : Opens HalfLine
  zero_mem : (0 : HalfLine) ∈ interval
  identify : (P × interval) ≃ₘ^∞⟮I.prod H₁, J⟯ region

namespace SmoothMarkedBoundaryCollar

variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K} {K' : ModelWithCorners ℝ G L}

/-- The zero slice parametrizes the original boundary component. -/
def zeroSection (C : SmoothMarkedBoundaryCollar I J P M) : C(P, M) :=
  ⟨fun p => (C.identify (p, ⟨0, C.zero_mem⟩)).val,
    continuous_subtype_val.comp (C.identify.continuous.comp (continuous_id.prodMk continuous_const))⟩

/-- The zero section of a half-space collar lies in the boundary. -/
theorem zeroSection_mem_boundary [IsManifold J ∞ M] [BoundarylessManifold I P]
    (C : SmoothMarkedBoundaryCollar I J P M) (p : P) :
    C.zeroSection p ∈ J.boundary M := by
  change J.IsBoundaryPoint (C.identify (p, ⟨0, C.zero_mem⟩)).val
  rw [J.isBoundaryPoint_iff_not_isInteriorPoint]
  intro h
  exact (lt_irrefl (0 : ℝ)) ((smoothHalfSpaceCollar_mem_interior_iff C.identify _).mp h)

/-- The marking with values in the smooth manifold's boundary. -/
def zeroBoundary [IsManifold J ∞ M] [BoundarylessManifold I P]
    (C : SmoothMarkedBoundaryCollar I J P M) (p : P) : J.boundary M :=
  ⟨C.zeroSection p, C.zeroSection_mem_boundary p⟩

/-- A boundary collar may be shrunk and transported through a
retained open set, preserving the zero-section parametrization. -/
theorem exists_transfer [CompactSpace P]
    (C : SmoothMarkedBoundaryCollar I J P M) (U : Opens M) (hU : ∀ p, C.zeroSection p ∈ U)
    (j : U → N) (hj : IsLocalDiffeomorph J K' ∞ j) (hInj : Injective j) :
    ∃ C' : SmoothMarkedBoundaryCollar I K' P N,
      (∀ p, C'.zeroSection p = j ⟨C.zeroSection p, hU p⟩) ∧
      (C'.region : Set N) ⊆ range j := by
  obtain ⟨V, hV, hZero, hKeep, A', D, hD⟩ := exists_transferred_smooth_product_collar
    C.region U C.interval ⟨0, C.zero_mem⟩ C.identify hU j hj hInj
  let C' : SmoothMarkedBoundaryCollar I K' P N := ⟨A', V, hZero, D⟩
  refine ⟨C', fun p => hD p ⟨0, hZero⟩, ?_⟩
  intro y hy
  let x : A' := ⟨y, hy⟩
  let p := D.symm x
  refine ⟨⟨(C.identify (p.1, ⟨p.2.val, hV p.2.property⟩)).val, hKeep p.1 p.2⟩, ?_⟩
  exact (hD p.1 p.2).symm.trans (congrArg Subtype.val (D.apply_symm_apply x))

/-- Shrink the collar inside an open region that contains its
zero slice, preserving the parametrization. -/
theorem exists_shrink_into_open [CompactSpace P]
    (C : SmoothMarkedBoundaryCollar I J P M) (U : Opens M) (hU : ∀ p, C.zeroSection p ∈ U) :
    ∃ C' : SmoothMarkedBoundaryCollar I J P M, C'.zeroSection = C.zeroSection ∧
      (C'.region : Set M) ⊆ U := by
  obtain ⟨C', hMark, hR⟩ := C.exists_transfer U hU (Subtype.val : U → M)
    (isLocalDiffeomorph_opensInclusion U) Subtype.val_injective
  exact ⟨C', ContinuousMap.ext hMark, hR.trans (fun _ ⟨x, hx⟩ => hx ▸ x.property)⟩

/-- The marking of a collar transfers by the identification of
the old and new boundaries induced by the retained region. -/
theorem exists_transfer_along_boundary_equiv
    [CompactSpace P] [IsManifold J ∞ M] [IsManifold K' ∞ N] [BoundarylessManifold I P]
    (C : SmoothMarkedBoundaryCollar I J P M) (U : Opens M)
    (j : U → N) (hj : IsLocalDiffeomorph J K' ∞ j) (hInj : Injective j)
    (B : J.boundary M ≃ K'.boundary N)
    (hB : ∀ x : J.boundary M, ∃ z : U, z.val = x.val ∧ (B x).val = j z) :
    ∃ C' : SmoothMarkedBoundaryCollar I K' P N, ∀ p, C'.zeroBoundary p = B (C.zeroBoundary p) := by
  have hU (p : P) : C.zeroSection p ∈ U := by
    obtain ⟨z, hz, _⟩ := hB (C.zeroBoundary p)
    change z.val = C.zeroSection p at hz
    exact hz ▸ z.property
  obtain ⟨C', hC', _⟩ := C.exists_transfer U hU j hj hInj
  refine ⟨C', fun p => Subtype.ext ?_⟩
  obtain ⟨z, hz, hVal⟩ := hB (C.zeroBoundary p)
  exact (hC' p).trans ((congrArg j (Subtype.ext hz.symm)).trans hVal.symm)

end SmoothMarkedBoundaryCollar

end

end Uniruledness.AbelianCover
