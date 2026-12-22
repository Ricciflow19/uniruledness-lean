import Uniruledness.AbelianCover.CompactHalfSpaceCollarStrips
import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-!
# Reflection of positive collar time and smooth overlap of two embedded strips
-/

namespace Uniruledness.AbelianCover

open Set Filter Function Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev HalfLine := EuclideanHalfSpace 1
private abbrev E1 := EuclideanSpace ℝ (Fin 1)
private abbrev H1 := 𝓡∂ 1

/-- The reflection t ↦ r - t of the positive open half-line interval. -/
def positiveHalfCollarReflection (r : ℝ) (x : positiveHalfCollarInterval r) :
    positiveHalfCollarInterval r := by
  have hx : 0 < x.val.val 0 ∧ x.val.val 0 < r := x.property
  refine ⟨⟨EuclideanSpace.single 0 (r - x.val.val 0), ?_⟩, ?_⟩
  · simpa using (sub_pos.mpr hx.2).le
  · change 0 < EuclideanSpace.single 0 (r - x.val.val 0) 0 ∧
      EuclideanSpace.single 0 (r - x.val.val 0) 0 < r
    simpa using (show 0 < r - x.val.val 0 ∧ r - x.val.val 0 < r from ⟨by linarith, by linarith⟩)

@[simp] theorem positiveHalfCollarReflection_time (r : ℝ) (x : positiveHalfCollarInterval r) :
    (positiveHalfCollarReflection r x).val.val 0 = r - x.val.val 0 := by
  change EuclideanSpace.single 0 (r - x.val.val 0) 0 = _
  simp

theorem positiveHalfCollarReflection_involutive (r : ℝ) : Involutive (positiveHalfCollarReflection r) := by
  intro x
  apply Subtype.ext
  apply Subtype.ext
  ext j
  have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  rw [positiveHalfCollarReflection_time, positiveHalfCollarReflection_time]
  ring

theorem positiveHalfCollarReflection_contMDiff (r : ℝ) :
    ContMDiff H1 H1 ∞ (positiveHalfCollarReflection r) := by
  apply (ContMDiff.subtypeVal_comp_iff (positiveHalfCollarInterval r) _).mp
  let f (x : positiveHalfCollarInterval r) := (positiveHalfCollarReflection r x).val
  let L : ℝ →L[ℝ] E1 := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single 0 1)
  let P : E1 →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0
  have hC : ContMDiff H1 𝓘(ℝ, ℝ) ∞ (fun x : positiveHalfCollarInterval r => x.val.val 0) :=
    P.contDiff.contMDiff.comp (H1.contMDiff.comp contMDiff_subtype_val)
  have hS : ContMDiff H1 𝓘(ℝ, ℝ) ∞ (fun x : positiveHalfCollarInterval r => r - x.val.val 0) :=
    contMDiff_const.sub hC
  have hF : ContMDiff H1 𝓘(ℝ, E1) ∞ (fun x : positiveHalfCollarInterval r => L (r - x.val.val 0)) :=
    L.contDiff.contMDiff.comp hS
  have hEq (x : positiveHalfCollarInterval r) : L (r - x.val.val 0) = H1 (f x) := by
    ext j
    have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
    subst j
    change L (r - x.val.val 0) 0 = (positiveHalfCollarReflection r x).val.val 0
    rw [positiveHalfCollarReflection_time]
    simp [L]
  have hFun : (fun x : positiveHalfCollarInterval r => L (r - x.val.val 0)) = H1 ∘ f := funext hEq
  rw [hFun] at hF
  change ContMDiff H1 H1 ∞ f
  have hBack : f = H1.symm ∘ (H1 ∘ f) := funext (fun x => (H1.left_inv (f x)).symm)
  rw [hBack]
  exact H1.contMDiffOn_symm.comp_contMDiff hF (fun x => mem_range_self (f x))

/-- Reflection of the positive collar interval is its own smooth inverse. -/
def positiveHalfCollarReflectionDiffeomorph (r : ℝ) :
    (positiveHalfCollarInterval r) ≃ₘ^∞⟮H1, H1⟯ (positiveHalfCollarInterval r) where
  toFun := positiveHalfCollarReflection r
  invFun := positiveHalfCollarReflection r
  left_inv := positiveHalfCollarReflection_involutive r
  right_inv := positiveHalfCollarReflection_involutive r
  contMDiff_toFun := positiveHalfCollarReflection_contMDiff r
  contMDiff_invFun := positiveHalfCollarReflection_contMDiff r

section Overlap

variable {E F H K P M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace K] [TopologicalSpace P] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace K P] [ChartedSpace H M] [ChartedSpace H N]
  (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ F K)

private def opensPartialDiffeomorph (U : Opens M) (hU : Nonempty U) :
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

/-- Two injective smooth open parametrizations of a common strip
determine a smooth open overlap with exactly their common parameter graph. -/
theorem exists_smooth_openOverlap_of_common_parametrization [Nonempty P]
    (f : P → M) (g : P → N) (hf : Injective f) (hg : Injective g)
    (hfD : IsLocalDiffeomorph J I ∞ f) (hgD : IsLocalDiffeomorph J I ∞ g) :
    ∃ e : OpenPartialHomeomorph M N,
      e.source = range f ∧ e.target = range g ∧
      (∀ p, f p ∈ e.source ∧ e (f p) = g p) ∧
      ContMDiffOn I I ∞ e e.source ∧ ContMDiffOn I I ∞ e.symm e.target := by
  let A := IsLocalDiffeomorph.diffeomorphToOpenRange hfD hf
  let B := IsLocalDiffeomorph.diffeomorphToOpenRange hgD hg
  let p₀ : P := Classical.choice inferInstance
  let L := opensPartialDiffeomorph I hfD.image ⟨A p₀⟩
  let R := opensPartialDiffeomorph I hgD.image ⟨B p₀⟩
  let D := A.symm.trans B
  let T := (L.symm.trans D.toPartialDiffeomorph).trans R
  let e := T.toOpenPartialHomeomorph
  have hLTarget : L.target = (hfD.image : Set M) := Opens.openPartialHomeomorphSubtypeCoe_target _ _
  have hRTarget : R.target = (hgD.image : Set N) := Opens.openPartialHomeomorphSubtypeCoe_target _ _
  have hLSource : L.source = univ := rfl
  have hRSource : R.source = univ := rfl
  have hSource : e.source = range f := by
    ext x
    change ((x ∈ L.target ∧ L.symm x ∈ (univ : Set hfD.image)) ∧
      D (L.symm x) ∈ R.source) ↔ x ∈ range f
    rw [hLTarget, hRSource]
    simp
    rfl
  have hTarget : e.target = range g := by
    ext y
    change (y ∈ R.target ∧ R.symm y ∈ (univ : Set hgD.image) ∧
      D.symm (R.symm y) ∈ L.source) ↔ y ∈ range g
    rw [hRTarget, hLSource]
    simp
    rfl
  refine ⟨e, hSource, hTarget, ?_, T.contMDiffOn_toFun, T.contMDiffOn_invFun⟩
  intro p
  have hL : L.symm (f p) = A p := by
    have h := L.left_inv (show A p ∈ L.source from mem_univ _)
    exact h
  refine ⟨hSource.symm ▸ mem_range_self p, ?_⟩
  change (D (L.symm (f p))).val = g p
  rw [hL]
  change (B (A.symm (A p))).val = g p
  rw [A.symm_apply_apply]
  rfl

end Overlap

end

end Uniruledness.AbelianCover
