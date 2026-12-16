import Uniruledness.AbelianCover.ZeroSectionLocalDiffeomorph
import Mathlib.Geometry.Manifold.Algebra.LieGroup

/-! The time at which a smooth family of curves crosses a
transverse level depends smoothly on the starting point. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {E P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ, E) ∞ P]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := Model ℝ
private abbrev T := (Model E).prod R

set_option maxHeartbeats 3500000 in
/-- For a smooth real-valued family with nonzero time derivative
at `(p, t₀)`, there is a smooth choice of the unique nearby
time in an open time window at which each curve takes the value
at `(p, t₀)`. -/
theorem exists_smooth_local_level_hitting_time (G : P × ℝ → ℝ)
    (hG : ContMDiff (T (E := E)) R ∞ G) (p : P) (t₀ : ℝ)
    {d : ℝ} (hd : d ≠ 0) (hDer : HasDerivAt (fun t => G (p, t)) d t₀) :
    ∃ (U : Set P) (J : Set ℝ) (τ : P → ℝ),
      IsOpen U ∧ p ∈ U ∧ IsOpen J ∧ t₀ ∈ J ∧ ContMDiffOn (Model E) R ∞ τ U ∧
      (∀ x ∈ U, τ x ∈ J ∧ G (x, τ x) = G (p, t₀)) ∧
      ∀ x ∈ U, ∀ t ∈ J, G (x, t) = G (p, t₀) → t = τ x := by
  let A (z : P × ℝ) := (z.1, G (z.1, z.2 + t₀) - G (z.1, t₀))
  have hShift : ContMDiff (T (E := E)) (T (E := E)) ∞ (fun z : P × ℝ => (z.1, z.2 + t₀)) :=
    contMDiff_fst.prodMk (contMDiff_snd.add contMDiff_const)
  have hBase : ContMDiff (T (E := E)) (T (E := E)) ∞ (fun z : P × ℝ => (z.1, t₀)) :=
    contMDiff_fst.prodMk contMDiff_const
  have hA : ContMDiff (T (E := E)) (T (E := E)) ∞ A :=
    contMDiff_fst.prodMk ((hG.comp hShift).sub (hG.comp hBase))
  have hZero (x : P) : A (x, 0) = (x, 0) := by simp [A]
  have hDer' : HasDerivAt (fun t => G (p, t)) d ((fun s => s + t₀) 0) := by
    simpa only [zero_add] using hDer
  have hShiftDer : HasDerivAt (fun s : ℝ => s + t₀) 1 0 :=
    (hasDerivAt_id (0 : ℝ)).add_const t₀
  have hD₀ := (hDer'.comp (0 : ℝ) hShiftDer).sub_const (G (p, t₀))
  have hD : HasDerivAt (fun s => (A (p, s)).2) d 0 := by
    simpa [A, Function.comp_def] using hD₀
  have hVert : Injective (mfderiv R R (fun s => (A (p, s)).2) 0) := by
    change Injective (mfderiv R R (fun s => (A (p, s)).2) 0 : ℝ →L[ℝ] ℝ)
    rw [mfderiv_eq_fderiv, hD.hasFDerivAt.fderiv]
    have hL : Injective ((1 : ℝ →L[ℝ] ℝ).smulRight d) := by
      intro s t h
      have hh : s * d = t * d := by
        simpa only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul] using h
      exact mul_right_cancel₀ hd hh
    exact (NormedSpace.fromTangentSpace ((A (p, 0)).2)).symm.injective.comp
      (hL.comp (NormedSpace.fromTangentSpace (0 : ℝ)).injective)
  obtain ⟨e, he, hEq⟩ := isLocalDiffeomorphAt_fixedZeroSection_of_vertical
    (E := E) A p isOpen_univ (mem_univ _) hA.contMDiffOn
    (Eventually.of_forall hZero) hVert
  have hpTarget : (p, (0 : ℝ)) ∈ e.target := by
    have hm := e.map_source he
    rwa [← hEq he, hZero] at hm
  have hpInv : e.symm (p, (0 : ℝ)) = (p, 0) := by
    have h := e.left_inv he
    rwa [← hEq he, hZero] at h
  obtain ⟨U₀, J₀, hU₀, hpU₀, hJ₀, h0J₀, hRect⟩ :=
    mem_nhds_prod_iff'.mp (e.open_source.mem_nhds he)
  let B (x : P) := (x, G (p, t₀) - G (x, t₀))
  have hB : ContMDiff (Model E) (T (E := E)) ∞ B := contMDiff_id.prodMk
    (contMDiff_const.sub (hG.comp (contMDiff_id.prodMk contMDiff_const)))
  have hBp : B p = (p, 0) := by simp [B]
  let U₁ := B ⁻¹' e.target
  have hU₁ : IsOpen U₁ := hB.continuous.isOpen_preimage _ e.open_target
  have hpU₁ : p ∈ U₁ := by change B p ∈ e.target; rwa [hBp]
  let v (x : P) := (e.symm (B x)).2
  have hv : ContMDiffOn (Model E) R ∞ v U₁ :=
    contMDiff_snd.comp_contMDiffOn (e.symm.contMDiffOn.comp hB.contMDiffOn (fun _ hx => hx))
  have hvp : v p = 0 := by simp only [v, hBp, hpInv]
  let U := {x : P | x ∈ U₀ ∧ x ∈ U₁ ∧ v x ∈ J₀}
  have hU : IsOpen U := by
    exact hU₀.inter (hv.continuousOn.isOpen_inter_preimage hU₁ hJ₀)
  have hpU : p ∈ U := ⟨hpU₀, hpU₁, hvp.symm ▸ h0J₀⟩
  let J := (fun t : ℝ => t - t₀) ⁻¹' J₀
  have hJ : IsOpen J := (continuous_id.sub continuous_const).isOpen_preimage _ hJ₀
  have htJ : t₀ ∈ J := by simpa [J] using h0J₀
  let τ (x : P) := v x + t₀
  have hUU₁ : U ⊆ U₁ := fun _ hx => hx.2.1
  refine ⟨U, J, τ, hU, hpU, hJ, htJ, (hv.mono hUU₁).add contMDiffOn_const, ?_, ?_⟩
  have hInv (x : P) (hx : x ∈ U) : e.symm (B x) = (x, v x) := by
    have he' : e.symm (B x) ∈ e.source := e.map_target hx.2.1
    have hAeq : A (e.symm (B x)) = B x := (hEq he').trans (e.right_inv hx.2.1)
    have hFirst : (e.symm (B x)).1 = x := congrArg (Prod.fst : P × ℝ → P) hAeq
    exact Prod.ext hFirst rfl
  · intro x hx
    have hτJ : τ x ∈ J := by simpa [τ, J] using hx.2.2
    have hf : A (x, v x) = B x := by
      calc
        A (x, v x) = A (e.symm (B x)) := congrArg A (hInv x hx).symm
        _ = e (e.symm (B x)) := hEq (e.map_target hx.2.1)
        _ = B x := e.right_inv hx.2.1
    have hv' : G (x, τ x) - G (x, t₀) = G (p, t₀) - G (x, t₀) := congrArg Prod.snd hf
    exact ⟨hτJ, sub_left_inj.mp hv'⟩
  · intro x hx t ht hHit
    have hSrc : (x, t - t₀) ∈ e.source := hRect ⟨hx.1, ht⟩
    have hEval : A (x, t - t₀) = B x := by simp [A, B, hHit]
    have hBack : e.symm (B x) = (x, t - t₀) := by
      rw [← hEval, hEq hSrc]
      exact e.left_inv hSrc
    have ht' : v x = t - t₀ := congrArg Prod.snd hBack
    change t = v x + t₀
    linarith

/-- Unique transverse crossings patch to a single smooth
hitting-time map on an open parameter domain. -/
theorem exists_smooth_level_hitting_time_of_unique (G : P × ℝ → ℝ)
    (hG : ContMDiff (T (E := E)) R ∞ G) (b : ℝ) {U : Set P} (hU : IsOpen U)
    (hHit : ∀ x ∈ U, ∃! t, G (x, t) = b)
    (hTransverse : ∀ x ∈ U, ∀ t, G (x, t) = b →
      ∃ d ≠ 0, HasDerivAt (fun s => G (x, s)) d t) :
    ∃ τ : P → ℝ, ContMDiffOn (Model E) R ∞ τ U ∧ ∀ x ∈ U, G (x, τ x) = b := by
  classical
  let τ (x : P) : ℝ := if hx : x ∈ U then Classical.choose (hHit x hx) else 0
  have hτ (x : P) (hx : x ∈ U) : G (x, τ x) = b := by
    dsimp only [τ]
    rw [dite_eq_left hx]
    exact (Classical.choose_spec (hHit x hx)).1
  refine ⟨τ, ?_, hτ⟩
  intro p hp
  obtain ⟨d, hd, hDer⟩ := hTransverse p hp (τ p) (hτ p hp)
  obtain ⟨V, J, σ, hV, hpV, _, _, hSmooth, hCross, _⟩ :=
    exists_smooth_local_level_hitting_time G hG p (τ p) hd hDer
  have hOpen : IsOpen (V ∩ U) := hV.inter hU
  have hEq : σ =ᶠ[𝓝 p] τ := (hOpen.eventually_mem ⟨hpV, hp⟩).mono fun x hx => by
    have he : G (x, σ x) = b := (hCross x hx.1).2.trans (hτ p hp)
    obtain ⟨t, _, ht⟩ := hHit x hx.2
    exact (ht (σ x) he).trans (ht (τ x) (hτ x hx.2)).symm
  exact ((hSmooth.contMDiffAt (hV.mem_nhds hpV)).congr_of_eventuallyEq hEq.symm).contMDiffWithinAt

end

end Uniruledness.AbelianCover
