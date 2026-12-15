import Uniruledness.AbelianCover.RealLinearManifoldModel
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-! Open subset inclusions and restricted chart transitions as local diffeomorphisms. -/

namespace Uniruledness.AbelianCover

open Function Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {E F H K M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace K]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace K N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}

/-- The open subset inclusion as a smooth partial diffeomorphism. -/
def opensInclusion_partialDiffeomorph (U : Opens M) (hU : Nonempty U) :
    PartialDiffeomorph I I U M ∞ := by
  let e := U.openPartialHomeomorphSubtypeCoe hU
  refine
    { toPartialEquiv := e.toPartialEquiv
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := (contMDiff_subtype_val (U := U)).contMDiffOn
      contMDiffOn_invFun := ?_ }
  intro x hx
  apply (ContMDiffWithinAt.subtypeVal_comp_iff U e.symm e.target x).mp
  apply contMDiffWithinAt_id.congr
  · intro y hy
    exact e.right_inv hy
  · exact e.right_inv hx

/-- The inclusion of an open subset is a local diffeomorphism. -/
theorem isLocalDiffeomorph_opensInclusion (U : Opens M) :
    IsLocalDiffeomorph I I ∞ (Subtype.val : U → M) := by
  intro x
  let e := opensInclusion_partialDiffeomorph (I := I) U ⟨x⟩
  exact ⟨e, mem_univ _, fun _ _ => rfl⟩

/-- A local diffeomorphism with image in an open subset is a
local diffeomorphism with values in that open subset. -/
theorem isLocalDiffeomorph_to_opens
    {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f) (V : Opens N)
    (hV : ∀ x, f x ∈ V) :
    IsLocalDiffeomorph I J ∞ (fun x => (⟨f x, hV x⟩ : V)) := by
  intro x
  obtain ⟨D, hx, hD⟩ := hf x
  let A := opensInclusion_partialDiffeomorph (I := J) V ⟨⟨f x, hV x⟩⟩
  let T := D.trans A.symm
  have hA : A.target = (V : Set N) := Opens.openPartialHomeomorphSubtypeCoe_target V _
  have hxV : D x ∈ A.target := by
    have hDx : f x = D x := hD hx
    rw [hA, ← hDx]
    exact hV x
  refine ⟨T, ⟨hx, hxV⟩, ?_⟩
  intro y hy
  change (⟨f y, hV y⟩ : V) = A.symm (D y)
  apply Subtype.ext
  exact (hD hy.1).trans (A.right_inv hy.2).symm

/-- A diffeomorphism onto an open subset, followed by inclusion, is a
local diffeomorphism in the containing manifold. -/
theorem isLocalDiffeomorph_inclusion_comp_diffeomorph (U : Opens N)
    (D : M ≃ₘ^∞⟮I, J⟯ U) :
    IsLocalDiffeomorph I J ∞ ((Subtype.val : U → N) ∘ D) := by
  intro x
  let e := opensInclusion_partialDiffeomorph (I := J) U ⟨D x⟩
  let T := D.toPartialDiffeomorph.trans e
  exact ⟨T, ⟨mem_univ _, mem_univ _⟩, fun _ _ => rfl⟩

/-- Restrict a diffeomorphism to corresponding open subsets of the source
and target. -/
def diffeomorphRestrictOpens (D : M ≃ₘ^∞⟮I, J⟯ N) (U : Opens M) (V : Opens N)
    (h : ∀ x, D x ∈ V ↔ x ∈ U) : U ≃ₘ^∞⟮I, J⟯ V where
  toFun x := ⟨D x.1, (h x.1).mpr x.2⟩
  invFun y := ⟨D.symm y.1, (h (D.symm y.1)).mp (by rw [D.apply_symm_apply]; exact y.2)⟩
  left_inv x := Subtype.ext (D.symm_apply_apply x.1)
  right_inv y := Subtype.ext (D.apply_symm_apply y.1)
  contMDiff_toFun := (ContMDiff.subtypeVal_comp_iff V _).mp (D.contMDiff.comp contMDiff_subtype_val)
  contMDiff_invFun := (ContMDiff.subtypeVal_comp_iff U _).mp (D.symm.contMDiff.comp contMDiff_subtype_val)

/-- Restricting the source of a smooth open partial homeomorphism to
an open subset of its domain gives a local diffeomorphism. -/
theorem isLocalDiffeomorph_openPartialHomeomorph_on_opens
    (T : OpenPartialHomeomorph M N)
    (hT : ContMDiffOn I J ∞ T T.source) (hTi : ContMDiffOn J I ∞ T.symm T.target)
    (U : Opens M) (hU : (U : Set M) ⊆ T.source) :
    IsLocalDiffeomorph I J ∞ (fun x : U => T x.1) := by
  let S : PartialDiffeomorph I J M N ∞ :=
    { toPartialEquiv := T.toPartialEquiv
      open_source := T.open_source
      open_target := T.open_target
      contMDiffOn_toFun := hT
      contMDiffOn_invFun := hTi }
  intro x
  let e := opensInclusion_partialDiffeomorph (I := I) U ⟨x⟩
  exact ⟨e.trans S, ⟨mem_univ _, hU x.2⟩, fun _ _ => rfl⟩

variable {G P : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace P]
    [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]

/-- Transport the source charts of a local diffeomorphism along a
real continuous linear equivalence of model spaces. -/
theorem isLocalDiffeomorph_realLinearChartedSpace_source (L : E ≃L[ℝ] G) (f : P → N)
    (hf : IsLocalDiffeomorph 𝓘(ℝ, E) J ∞ f) :
    letI := realLinearChartedSpace (M := P) L
    IsLocalDiffeomorph 𝓘(ℝ, G) J ∞ f := by
  let := realLinearChartedSpace (M := P) L
  have hId : ContMDiff 𝓘(ℝ, G) 𝓘(ℝ, E) ∞ (id : P → P) :=
    contMDiff_id_from_realLinearChartedSpace L
  have hId' : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) ∞ (id : P → P) :=
    contMDiff_id_to_realLinearChartedSpace L
  intro x
  obtain ⟨D, hx, hEq⟩ := hf x
  exact ⟨{
      toPartialEquiv := D.toPartialEquiv
      open_source := D.open_source
      open_target := D.open_target
      contMDiffOn_toFun := D.contMDiffOn_toFun.comp hId.contMDiffOn (fun _ h => h)
      contMDiffOn_invFun := hId'.comp_contMDiffOn D.contMDiffOn_invFun }, hx, hEq⟩

end

end Uniruledness.AbelianCover
