import Uniruledness.AbelianCover.CollaredNormalizationSurgeryState
import Uniruledness.AbelianCover.SmoothProductCollarTransfer

/-! An interior surgery carries the full boundary collar and the
marked normalization collar together across the retained region. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev Z := normalizationComplexPoints
private abbrev Zmodel := Fin 3 → ℂ
private abbrev Model := 𝓡∂ 7
private abbrev Time := Set.Ico (0 : ℝ) 1

local instance normalizationCollarTransfer_zCharts : ChartedSpace Zmodel Z := normalizationComplexAnalyticChartedSpace
local instance normalizationCollarTransfer_zSmooth : IsManifold 𝓘(ℝ, Zmodel) ω Z := normalizationComplexPoints_isRealManifold

/-- Both collars transport through the smooth open embedding of the
retained region. The incoming normalization has the same marked
parametrization after transport. -/
theorem transfer_normalization_and_boundary_collars
    {B : Type} [TopologicalSpace B] [CompactSpace B] (C : CollaredNormalizationManifold B)
    {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 7) N] [IsManifold Model ∞ N]
    (U : Opens C.carrier) (hB : Model.boundary C.carrier ⊆ U)
    (j : U → N) (hj : IsLocalDiffeomorph Model Model ∞ j) (hEmb : IsOpenEmbedding j)
    (hNew : ∀ y ∈ Model.boundary N, ∃ x : U, x.val ∈ Model.boundary C.carrier ∧ j x = y) :
    ∃ (A : Opens N) (V : Opens (EuclideanHalfSpace 1)) (hZero : (0 : EuclideanHalfSpace 1) ∈ V)
      (D : (Z × V) ≃ₘ^∞⟮𝓘(ℝ, Zmodel).prod (𝓡∂ 1), Model⟯ A),
      (∀ z, (D (z, ⟨0, hZero⟩)).val = j ⟨C.incoming z, hB (C.incoming_mem_boundary z)⟩) ∧
      ∃ (A' : Opens N) (D' : (B × Time) ≃ₜ A'),
        Model.boundary N ⊆ A' ∧
        (∀ b, (D' (b, ⟨0, le_rfl, zero_lt_one⟩)).val ∈ Model.boundary N) ∧
        ∀ b t, 0 < t.val → (D' (b, t)).val ∈ Model.interior N := by
  have hIncomingZero (z : Z) : (C.incomingCollar (z, ⟨0, C.incomingZero⟩)).val ∈ U :=
    hB (C.incoming_mem_boundary z)
  obtain ⟨V, _, hZero, _, A, D, hD⟩ :=
    exists_transferred_smooth_product_collar C.incomingRegion U C.incomingInterval ⟨0, C.incomingZero⟩
      C.incomingCollar hIncomingZero j hj hEmb.injective
  have hInterior (x : U) (hx : x.val ∈ Model.interior C.carrier) : j x ∈ Model.interior N :=
    ((hj x).isInteriorPoint_iff (by simp)).mp
      (((isLocalDiffeomorph_opensInclusion (I := Model) U x).isInteriorPoint_iff (by simp)).mpr hx)
  have hBoundaryZero (b : B) : (C.boundaryCollar (b, ⟨0, le_rfl, zero_lt_one⟩)).val ∈ U :=
    hB (C.boundary_zero_mem_boundary b)
  have hNew' : ∀ y ∈ (Model.interior N)ᶜ, ∃ x : U, x.val ∈ (Model.interior C.carrier)ᶜ ∧ j x = y := by
    rw [Model.compl_interior, Model.compl_interior]
    exact hNew
  obtain ⟨A', D', hB', hInt', hZero'⟩ := exists_transferred_compact_boundary_collar C.boundaryRegion U
    C.boundaryCollar hBoundaryZero (Model.interior C.carrier) (Model.interior N)
    ((Model.compl_interior (M := C.carrier)).symm ▸ C.boundary_subset) C.positive_interior j hEmb hInterior hNew'
  refine ⟨A, V, hZero, D, fun z => hD z ⟨0, hZero⟩,
    A', D', (Model.compl_interior (M := N)) ▸ hB', ?_, hInt'⟩
  intro b
  have he := hZero' b
  change (D' (b, ⟨0, le_rfl, zero_lt_one⟩)).val = _ at he
  rw [he]
  exact ((hj _).isBoundaryPoint_iff (by simp)).mp
    (((isLocalDiffeomorph_opensInclusion (I := Model) U _).isBoundaryPoint_iff (by simp)).mpr
      (C.boundary_zero_mem_boundary b))

end

end Uniruledness.AbelianCover
