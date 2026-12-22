import Uniruledness.AbelianCover.HeightTubeNormalDerivative

/-! A constant transverse linear coordinate change sets
the normal derivative of a height chart transition to the
identity at a reference height. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {V E M : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev J := (Model ℝ).prod (Model V)

set_option maxHeartbeats 4100000 in
/-- The normal derivative of a smooth height-preserving
transition is invertible at a common center of the two
regular tube charts. -/
theorem exists_height_tube_transition_normal_equiv
    (f : M → ℝ) (T₀ T₁ : OpenPartialHomeomorph (ℝ × V) M)
    (hT₀ : ContMDiffOn (J (V := V)) (Model E) ∞ T₀ T₀.source)
    (hTi₀ : ContMDiffOn (Model E) (J (V := V)) ∞ T₀.symm T₀.target)
    (hT₁ : ContMDiffOn (J (V := V)) (Model E) ∞ T₁ T₁.source)
    (hTi₁ : ContMDiffOn (Model E) (J (V := V)) ∞ T₁.symm T₁.target)
    (hHeight₀ : ∀ z ∈ T₀.source, f (T₀ z) = z.1)
    (hHeight₁ : ∀ z ∈ T₁.source, f (T₁ z) = z.1)
    (t₀ : ℝ) (h₀ : (t₀, (0 : V)) ∈ T₀.source) (h₁ : (t₀, (0 : V)) ∈ T₁.source)
    (hCenter : T₀ (t₀, 0) = T₁ (t₀, 0)) :
    ∃ A : V ≃L[ℝ] V,
      (A : V →L[ℝ] V) = fderiv ℝ (fun w : V => (T₁.symm (T₀ (t₀, w))).2) 0 := by
  let S := T₀.trans T₁.symm
  have hS₀ : (t₀, (0 : V)) ∈ S.source := by
    refine ⟨h₀, ?_⟩
    change T₀ (t₀, 0) ∈ T₁.target
    rw [hCenter]
    exact T₁.map_source h₁
  have hS₁ : S (t₀, 0) = (t₀, 0) := by
    change T₁.symm (T₀ (t₀, 0)) = (t₀, 0)
    rw [hCenter, T₁.left_inv h₁]
  have hSt : (t₀, (0 : V)) ∈ S.target := hS₁ ▸ S.map_source hS₀
  have hS : ContMDiffOn (J (V := V)) (J (V := V)) ∞ S S.source :=
    hTi₁.comp (hT₀.mono inter_subset_left) inter_subset_right
  have hSi : ContMDiffOn (J (V := V)) (J (V := V)) ∞ S.symm S.target :=
    hTi₀.comp (hT₁.mono inter_subset_left) inter_subset_right
  have hPres (z : ℝ × V) (hz : z ∈ S.source) : (S z).1 = z.1 := by
    have hy : S z ∈ T₁.source := T₁.map_target hz.2
    rw [← hHeight₁ _ hy, show T₁ (S z) = T₀ z from T₁.right_inv hz.2, hHeight₀ _ hz.1]
  let F (w : V) := (S (t₀, w)).2
  let G (w : V) := (S.symm (t₀, w)).2
  have hF₀ : F 0 = 0 := congrArg Prod.snd hS₁
  have hI : ContMDiff (Model V) (J (V := V)) ∞ (fun w : V => (t₀, w)) :=
    contMDiff_const.prodMk contMDiff_id
  have hSFD : ContMDiffAt (Model V) (J (V := V)) ∞ (fun w : V => S (t₀, w)) 0 :=
    (hS.contMDiffAt (S.open_source.mem_nhds hS₀)).comp 0 hI.contMDiffAt
  have hSGD : ContMDiffAt (Model V) (J (V := V)) ∞ (fun w : V => S.symm (t₀, w)) 0 :=
    (hSi.contMDiffAt (S.open_target.mem_nhds hSt)).comp 0 hI.contMDiffAt
  have hFD : DifferentiableAt ℝ F 0 := hSFD.snd.contDiffAt.differentiableAt (by simp)
  have hGD : DifferentiableAt ℝ G 0 := hSGD.snd.contDiffAt.differentiableAt (by simp)
  have hNear : ∀ᶠ w : V in 𝓝 0, (t₀, w) ∈ S.source :=
    hI.continuous.continuousAt.preimage_mem_nhds (S.open_source.mem_nhds hS₀)
  have hInv : G ∘ F =ᶠ[𝓝 0] id := by
    filter_upwards [hNear] with w hw
    have he : (t₀, F w) = S (t₀, w) := Prod.ext (hPres _ hw).symm rfl
    change (S.symm (t₀, F w)).2 = w
    rw [he, S.left_inv hw]
  let A := fderiv ℝ F 0
  have hId : (fderiv ℝ G 0).comp A = ContinuousLinearMap.id ℝ V := by
    have hAt : HasFDerivAt G (fderiv ℝ G 0) (F 0) := by
      rw [hF₀]
      exact hGD.hasFDerivAt
    have hD := (hAt.comp 0 hFD.hasFDerivAt).fderiv
    rw [hInv.fderiv_eq, fderiv_id] at hD
    exact hD.symm
  have hInj : Injective A := by
    intro x y he
    have hf := congrArg (fun L : V →L[ℝ] V => L x) hId
    have hg := congrArg (fun L : V →L[ℝ] V => L y) hId
    change (fderiv ℝ G 0) (A x) = x at hf
    change (fderiv ℝ G 0) (A y) = y at hg
    exact hf.symm.trans ((congrArg (fderiv ℝ G 0) he).trans hg)
  let B := LinearEquiv.ofBijective A.toLinearMap ⟨hInj, LinearMap.injective_iff_surjective.mp hInj⟩
  exact ⟨B.toContinuousLinearEquiv, rfl⟩

set_option maxHeartbeats 3900000 in
/-- Transverse linear reparametrization makes the normal
derivative of the overlap the identity at its common center.
The center line and the height coordinate are preserved. -/
theorem exists_normalized_height_tube_transition
    (f : M → ℝ) (T₀ T₁ : OpenPartialHomeomorph (ℝ × V) M)
    (hT₀ : ContMDiffOn (J (V := V)) (Model E) ∞ T₀ T₀.source)
    (hTi₀ : ContMDiffOn (Model E) (J (V := V)) ∞ T₀.symm T₀.target)
    (hT₁ : ContMDiffOn (J (V := V)) (Model E) ∞ T₁ T₁.source)
    (hTi₁ : ContMDiffOn (Model E) (J (V := V)) ∞ T₁.symm T₁.target)
    (hHeight₀ : ∀ z ∈ T₀.source, f (T₀ z) = z.1)
    (hHeight₁ : ∀ z ∈ T₁.source, f (T₁ z) = z.1)
    (t₀ : ℝ) (h₀ : (t₀, (0 : V)) ∈ T₀.source) (h₁ : (t₀, (0 : V)) ∈ T₁.source)
    (hCenter : T₀ (t₀, 0) = T₁ (t₀, 0)) :
    ∃ (S : OpenPartialHomeomorph (ℝ × V) M) (A : V ≃L[ℝ] V),
      S.source = {z | (z.1, A.symm z.2) ∈ T₀.source} ∧
      ContMDiffOn (J (V := V)) (Model E) ∞ S S.source ∧
      ContMDiffOn (Model E) (J (V := V)) ∞ S.symm S.target ∧
      (∀ z, S z = T₀ (z.1, A.symm z.2)) ∧
      (∀ z ∈ S.source, f (S z) = z.1) ∧
      fderiv ℝ (fun w : V => (T₁.symm (S (t₀, w))).2) 0 = ContinuousLinearMap.id ℝ V := by
  obtain ⟨A, hA⟩ :=
    exists_height_tube_transition_normal_equiv f T₀ T₁ hT₀ hTi₀ hT₁ hTi₁
      hHeight₀ hHeight₁ t₀ h₀ h₁ hCenter
  let L := ((Homeomorph.refl ℝ).prodCongr A.symm.toHomeomorph).toOpenPartialHomeomorph
  let S := L.trans T₀
  have hL : ContMDiff (J (V := V)) (J (V := V)) ∞ L :=
    contMDiff_fst.prodMk (A.symm.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd)
  have hLi : ContMDiff (J (V := V)) (J (V := V)) ∞ L.symm :=
    contMDiff_fst.prodMk (A.toContinuousLinearMap.contDiff.contMDiff.comp contMDiff_snd)
  have hS : ContMDiffOn (J (V := V)) (Model E) ∞ S S.source :=
    hT₀.comp hL.contMDiffOn inter_subset_right
  have hSi : ContMDiffOn (Model E) (J (V := V)) ∞ S.symm S.target :=
    hLi.comp_contMDiffOn (hTi₀.mono inter_subset_left)
  have hSrc : S.source = {z | (z.1, A.symm z.2) ∈ T₀.source} :=
    inter_eq_right.mpr (subset_univ _)
  refine ⟨S, A, hSrc, hS, hSi, fun _ => rfl, fun z hz => hHeight₀ _ hz.2, ?_⟩
  let F (v : V) := (T₁.symm (T₀ (t₀, v))).2
  have hS₀ : (t₀, (0 : V)) ∈ (T₀.trans T₁.symm).source := by
    refine ⟨h₀, ?_⟩
    change T₀ (t₀, 0) ∈ T₁.target
    rw [hCenter]
    exact T₁.map_source h₁
  have hF : ContMDiffOn (J (V := V)) (Model V) ∞
      (fun z : ℝ × V => (T₁.symm (T₀ z)).2) (T₀.trans T₁.symm).source :=
    contMDiff_snd.comp_contMDiffOn (hTi₁.comp (hT₀.mono inter_subset_left) inter_subset_right)
  have hI : ContMDiff (Model V) (J (V := V)) ∞ (fun w : V => (t₀, w)) :=
    contMDiff_const.prodMk contMDiff_id
  have hFD : DifferentiableAt ℝ F 0 :=
    (((hF.contMDiffAt ((T₀.trans T₁.symm).open_source.mem_nhds hS₀)).comp 0
      hI.contMDiffAt).contDiffAt).differentiableAt (by simp)
  have hAt : HasFDerivAt F (fderiv ℝ F 0) (A.symm 0) := by
    rw [map_zero]
    exact hFD.hasFDerivAt
  have hDer := (hAt.comp 0 A.symm.toContinuousLinearMap.hasFDerivAt).fderiv
  change fderiv ℝ (F ∘ A.symm) 0 = ContinuousLinearMap.id ℝ V
  rw [hDer, ← show (A : V →L[ℝ] V) = fderiv ℝ F 0 from hA]
  apply ContinuousLinearMap.ext
  intro v
  exact A.apply_symm_apply v

end

end Uniruledness.AbelianCover
