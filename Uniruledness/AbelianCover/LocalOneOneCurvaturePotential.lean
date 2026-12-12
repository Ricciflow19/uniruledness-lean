import Uniruledness.AbelianCover.DolbeaultPolydiscSolution

/-!
# Real local potentials for closed forms of type (1,1)
-/

namespace Uniruledness.AbelianCover

open Complex Filter Metric Set
open scoped ContDiff Topology

noncomputable section

private abbrev C (n : ℕ) := Fin n → ℂ

set_option maxHeartbeats 5400000 in
set_option backward.isDefEq.respectTransparency false in
/-- The parameter-free polydisk lemma for a smooth closed
antiholomorphic one-form. -/
theorem exists_dolbeaultPotentialOnBall {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (a : SmoothDolbeaultOneData (ball (0 : C n) R)) :
    ∃ g : C n → ℂ, ContDiffOn ℝ ∞ g (ball 0 r) ∧
      ∀ x ∈ ball (0 : C n) r, ∀ v, antiHolomorphicFunctionDifferential g v x = a.coeff x v := by
  let S := (univ : Set (C n)) ×ˢ ball (0 : C n) R
  let L := ContinuousLinearMap.snd ℂ (C n) (C n)
  have hL : MapsTo L S (ball 0 R) := fun q hq => hq.2
  let b := a.pullbackLinear isOpen_ball L hL
  obtain ⟨f, hf, hfEq, _⟩ := exists_dolbeaultSolutionOnPolydisc n isOpen_univ hr hrR b
  let g (z : C n) := f (0, z)
  have hG : ContDiffOn ℝ ∞ g (ball (0 : C n) r) :=
    hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun z hz => ⟨mem_univ (0 : C n), hz⟩
  refine ⟨g, hG, ?_⟩
  intro z hz v
  have hPoint : ((0 : C n), z) ∈ (univ : Set (C n)) ×ˢ ball (0 : C n) r := ⟨mem_univ _, hz⟩
  have hD := (hf.contDiffAt ((isOpen_univ.prod isOpen_ball).mem_nhds hPoint)).differentiableAt (by simp)
  let J := ContinuousLinearMap.inr ℂ (C n) (C n)
  have h := antiHolomorphicFunctionDifferential_comp_clm J hD v
  change antiHolomorphicFunctionDifferential g v z =
    antiHolomorphicFunctionDifferential f (0, v) (0, z) at h
  rw [h, hfEq _ hPoint, SmoothDolbeaultOneData.pullbackLinear_apply]
  rfl

private def antipartOfPrimitive {n : ℕ} {S : Set (C n)} {θ : C n → C n →L[ℝ] ℝ}
    (hs : IsOpen S) (hθ : ContDiffOn ℝ ∞ θ S)
    (hType : ∀ x ∈ S, ∀ u v : C n,
      extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (C n) ℝ (0 : Fin 1) (θ y)) x
        ![I • u, I • v] =
      extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (C n) ℝ (0 : Fin 1) (θ y)) x ![u, v]) :
    SmoothDolbeaultOneData S where
  coeff x := antiComplexLinearPart (ofRealCLM.comp (θ x))
  smooth v := by
    have h (w : C n) : ContDiffOn ℝ ∞ (fun x => (θ x w : ℂ)) S :=
      ofRealCLM.contDiff.contDiffOn.comp (hθ.clm_apply contDiffOn_const) (mapsTo_univ _ _)
    exact (h v).add ((h (I • v)).const_smul I)
  closed x hx :=
    dolbeaultOneClosedAt_of_realPrimitive
      ((hθ.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)) (hType x hx)

set_option maxHeartbeats 6600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every smooth closed real form of type (1,1) on a complex
coordinate ball has a real ddᶜ potential on a smaller ball. -/
theorem exists_realOneOneCurvaturePotentialOnBall
    {n : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (η : C n → (C n) [⋀^Fin 2]→L[ℝ] ℝ)
    (hη : ContDiffOn ℝ ∞ η (ball 0 R))
    (hClosed : ∀ x ∈ ball (0 : C n) R, extDeriv η x = 0)
    (hType : ∀ x ∈ ball (0 : C n) R, ∀ u v : C n, η x ![I • u, I • v] = η x ![u, v]) :
    ∃ p : C n → ℝ, ContDiffOn ℝ ∞ p (ball 0 r) ∧
      EqOn (extDeriv (complexPotentialOneForm p)) η (ball 0 r) := by
  let θ := radialTwoFormPrimitive η
  have hStar : ∀ x ∈ ball (0 : C n) R, ∀ t ∈ Icc (0 : ℝ) 1, t • x ∈ ball (0 : C n) R := by
    intro x hx t ht
    rw [mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg x) ht.2).trans_lt (mem_ball_zero_iff.mp hx)
  have hθ : ContDiffOn ℝ ∞ θ (ball 0 R) := radialTwoFormPrimitive_contDiffOn isOpen_ball hη hStar
  have hD := extDeriv_radialTwoFormPrimitive_eqOn isOpen_ball (hη.of_le (by simp)) hStar hClosed
  have hTypeθ (x : C n) (hx : x ∈ ball 0 R) (u v : C n) :
      extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (C n) ℝ (0 : Fin 1) (θ y)) x
        ![I • u, I • v] =
      extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (C n) ℝ (0 : Fin 1) (θ y)) x ![u, v] := by
    have h : extDeriv (fun y => ContinuousAlternatingMap.ofSubsingleton ℝ (C n) ℝ (0 : Fin 1) (θ y)) x =
        η x := hD hx
    rw [h, hType x hx u v]
  let a := antipartOfPrimitive isOpen_ball hθ hTypeθ
  obtain ⟨g, hg, hgEq⟩ := exists_dolbeaultPotentialOnBall hr hrR a
  let p (x : C n) := (g x).im
  refine ⟨p, imCLM.contDiff.contDiffOn.comp hg (mapsTo_univ _ _), ?_⟩
  intro x hx
  have hG : ContDiffAt ℝ 2 g x :=
    (hg.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds hx)
  have hSolution : ∀ᶠ y in 𝓝 x, ∀ v,
      antiHolomorphicFunctionDifferential g v y = antiHolomorphicCovectorPart θ v y := by
    filter_upwards [isOpen_ball.eventually_mem hx] with y hy v
    exact hgEq y hy v
  exact (complexPotentialCurvature_eq_of_localDolbeaultSolution hG hSolution).trans
    (hD (ball_subset_ball hrR.le hx))

end

end Uniruledness.AbelianCover
