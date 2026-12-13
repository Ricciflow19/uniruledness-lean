import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Uniruledness.AbelianCover.LocallyConstantDifferenceGluing

/-!
# Gluing horizontal potentials while retaining parameter regularity
-/

namespace Uniruledness.AbelianCover

open Filter Set Metric
open scoped Topology ContDiff

noncomputable section

variable {M E F I J : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def smoothParameterFunctions (T : Set F) : Submodule ℝ (F → ℝ) where
  carrier := {f | ContDiffOn ℝ ∞ f T}
  zero_mem' := contDiffOn_const
  add_mem' h₁ h₂ := h₁.add h₂
  smul_mem' a _ h := h.const_smul a

variable (c : I → OpenPartialHomeomorph M E) (U : J → Set M)

private abbrev chartDomain (i : I) (j : J) := (c i).target ∩ (c i).symm ⁻¹' U j

set_option maxHeartbeats 12500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Local potentials for the same horizontal one-form glue on a simply connected
first factor while staying jointly smooth in the horizontal and parameter variables. -/
theorem exists_gluedHorizontalPotential [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    (s : M → I) (hs : ∀ p, p ∈ (c (s p)).source)
    (hOpen : ∀ j, IsOpen (U j)) (hCover : ∀ p, ∃ j, p ∈ U j)
    {T : Set F} (hT : IsOpen T)
    (θ : I → E × F → E →L[ℝ] ℝ) (f : J → M × F → ℝ)
    (hSmooth : ∀ i j, ContDiffOn ℝ ∞ (fun x : E × F => f j ((c i).symm x.1, x.2))
      (chartDomain c U i j ×ˢ T))
    (hD : ∀ i j x, x ∈ chartDomain c U i j → ∀ y ∈ T,
      HasFDerivAt (fun z => f j ((c i).symm z, y)) (θ i (x, y)) x)
    (o : M) :
    ∃ g : M × F → ℝ, (∀ y, g (o, y) = 0) ∧
      (∀ i, ContDiffOn ℝ ∞ (fun x : E × F => g ((c i).symm x.1, x.2)) ((c i).target ×ˢ T)) ∧
      ∀ i x, x ∈ (c i).target → ∀ y ∈ T,
        HasFDerivAt (fun z => g ((c i).symm z, y)) (θ i (x, y)) x := by
  classical
  let A := smoothParameterFunctions T
  let ψ (j : J) (p : M) (y : F) : ℝ := if p ∈ U j ∧ y ∈ T then f j (p, y) else 0
  have hψ : ∀ j p, ContDiffOn ℝ ∞ (ψ j p) T := by
    intro j p
    by_cases hp : p ∈ U j
    · let i := s p
      let x := c i p
      have hInv : (c i).symm x = p := (c i).left_inv (hs p)
      have hx : x ∈ chartDomain c U i j :=
        ⟨(c i).map_source (hs p), show (c i).symm x ∈ U j by rwa [hInv]⟩
      have hMap : MapsTo (fun y : F => (x, y)) T (chartDomain c U i j ×ˢ T) := fun _ hy => ⟨hx, hy⟩
      refine ((hSmooth i j).comp (contDiffOn_const.prodMk contDiffOn_id) hMap).congr ?_
      intro y hy
      simp [ψ, hp, hy, hInv]
    · exact (contDiffOn_const (c := (0 : ℝ))).congr (fun _ _ => by simp [ψ, hp])
  let L (j : J) (p : M) : A := ⟨ψ j p, hψ j p⟩
  have hVal (j : J) (p : M) (y : F) (hp : p ∈ U j) (hy : y ∈ T) :
      (L j p : F → ℝ) y = f j (p, y) := ite_eq_left ⟨hp, hy⟩
  have hDiff (j l : J) (p : M) (hp : p ∈ U j ∩ U l) :
      (fun v => L j v - L l v) =ᶠ[𝓝 p] fun _ => L j p - L l p := by
    let i := s p
    let x := c i p
    let D := (c i).target ∩ (c i).symm ⁻¹' (U j ∩ U l)
    have hDOpen : IsOpen D := (c i).isOpen_inter_preimage_symm ((hOpen j).inter (hOpen l))
    have hInv : (c i).symm x = p := (c i).left_inv (hs p)
    have hx : x ∈ D :=
      ⟨(c i).map_source (hs p), show (c i).symm x ∈ U j ∩ U l by rwa [hInv]⟩
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hDOpen x hx
    have hC : ContinuousAt (c i) p := (c i).continuousAt (hs p)
    filter_upwards [hC.eventually (isOpen_ball.eventually_mem (mem_ball_self hr)),
      (c i).open_source.eventually_mem (hs p)] with v hv hvS
    have hvInv : (c i).symm (c i v) = v := (c i).left_inv hvS
    have hvU : v ∈ U j ∩ U l := hvInv ▸ (hBall hv).2
    apply Subtype.ext
    funext y
    change (L j v : F → ℝ) y - (L l v : F → ℝ) y =
      (L j p : F → ℝ) y - (L l p : F → ℝ) y
    by_cases hy : y ∈ T
    · rw [hVal j v y hvU.1 hy, hVal l v y hvU.2 hy, hVal j p y hp.1 hy, hVal l p y hp.2 hy]
      let B (z : E) := f j ((c i).symm z, y) - f l ((c i).symm z, y)
      have hBD (z : E) (hz : z ∈ ball x r) : DifferentiableAt ℝ B z ∧ fderiv ℝ B z = 0 := by
        have hZ := hBall hz
        have h₁ := hD i j z ⟨hZ.1, hZ.2.1⟩ y hy
        have h₂ := hD i l z ⟨hZ.1, hZ.2.2⟩ y hy
        refine ⟨h₁.differentiableAt.sub h₂.differentiableAt, ?_⟩
        change fderiv ℝ (fun w => f j ((c i).symm w, y) - f l ((c i).symm w, y)) z = _
        rw [fderiv_fun_sub h₁.differentiableAt h₂.differentiableAt, h₁.fderiv, h₂.fderiv, sub_self]
      have hE := isOpen_ball.is_const_of_fderiv_eq_zero (𝕜 := ℝ) (f := B) (convex_ball x r).isPreconnected
        (fun z hz => (hBD z hz).1.differentiableWithinAt)
        (fun _ hz => (hBD _ hz).2) hv (mem_ball_self hr)
      simpa only [B, hvInv, hInv] using hE
    · simp [L, ψ, hy]
  obtain ⟨G, hG₀, hG⟩ := exists_function_of_locallyConstant_differences U hOpen hCover L hDiff o 0
  let g (p : M × F) := (G p.1 : F → ℝ) p.2
  have hLocal (i : I) (x : E) (hx : x ∈ (c i).target) (y : F) (hy : y ∈ T) :
      ∃ j, x ∈ chartDomain c U i j ∧ ∃ a : A,
        (fun w : E × F => g ((c i).symm w.1, w.2)) =ᶠ[𝓝 (x, y)]
          fun w => f j ((c i).symm w.1, w.2) + (a : F → ℝ) w.2 := by
    let p := (c i).symm x
    obtain ⟨j, hj⟩ := hCover p
    let a : A := G p - L j p
    refine ⟨j, ⟨hx, hj⟩, a, ?_⟩
    have hC : ContinuousAt (fun w : E × F => (c i).symm w.1) (x, y) :=
      ((c i).symm.continuousAt hx).comp continuousAt_fst
    filter_upwards [(hG j p hj).comp_tendsto hC,
      hC.eventually ((hOpen j).eventually_mem hj), continuousAt_snd.eventually (hT.eventually_mem hy)]
      with w hEq hw hwT
    have h := congrArg (fun v : A => (v : F → ℝ) w.2) hEq
    change g ((c i).symm w.1, w.2) - (L j ((c i).symm w.1) : F → ℝ) w.2 = (a : F → ℝ) w.2 at h
    rw [hVal j _ _ hw hwT] at h
    exact sub_eq_iff_eq_add'.mp h
  refine ⟨g, ?_, ?_, ?_⟩
  · intro y
    change (G o : F → ℝ) y = 0
    rw [hG₀]
    rfl
  · intro i w hw
    obtain ⟨j, hj, a, hEq⟩ := hLocal i w.1 hw.1 w.2 hw.2
    have hU := (c i).isOpen_inter_preimage_symm (hOpen j)
    have hF := (hSmooth i j).contDiffAt ((hU.prod hT).mem_nhds ⟨hj, hw.2⟩)
    have ha : ContDiffAt ℝ ∞ (a : F → ℝ) w.2 := a.property.contDiffAt (hT.mem_nhds hw.2)
    exact ((hF.add (ha.comp _ contDiffAt_snd)).congr_of_eventuallyEq hEq).contDiffWithinAt
  · intro i x hx y hy
    obtain ⟨j, hj, a, hEq⟩ := hLocal i x hx y hy
    have hC : ContinuousAt (fun v : E => (v, y)) x := continuousAt_id.prodMk continuousAt_const
    have hF := (hD i j x hj y hy).add_const ((a : F → ℝ) y)
    exact hF.congr_of_eventuallyEq (hEq.comp_tendsto hC)

end

end Uniruledness.AbelianCover
