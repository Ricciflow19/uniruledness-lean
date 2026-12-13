import Uniruledness.AbelianCover.ToricConstantCechCovectorComparison
import Uniruledness.AbelianCover.ToricAnalyticRegularCovectorReconstruction

/-!
# Vanishing of global ordinary analytic covectors in nonpositive toric twists
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Ω := V →L[ℂ] ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

private theorem toricAnalyticLogRay_vertex_injective (i : MaximalChart) :
    Function.Injective (fun v : V => fun t => toricAnalyticLogRay (chartFacet i t) v) := by
  let L : V →ₗ[ℂ] V := LinearMap.pi (fun t => (toricAnalyticLogRay (chartFacet i t)).toLinearMap)
  change Function.Injective L
  apply LinearMap.injective_iff_surjective.mpr
  intro v
  refine ⟨toricAnalyticLogCoordinates i 1 v, ?_⟩
  funext t
  change toricAnalyticLogRay (chartFacet i t) (toricAnalyticLogCoordinates i 1 v) = v t
  simpa only [Pi.one_apply, one_mul] using toricAnalyticLogRay_logCoordinates i t 1 v

set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A compatible family of ordinary holomorphic covectors in a
nonpositive Cartier twist vanishes on the toric base. -/
theorem toricAnalyticRegularCovectorCechZero_eq_zero (k : ℤ) (hk : 0 ≤ k)
    (p : MaximalChart → V → Ω) (hp : ∀ i, Differentiable ℂ (p i))
    (hGlue : ∀ i j,
      EqOn (toricAnalyticNormalizeFrame (liftCoordinates ⟨0, 0, -k⟩) i
        (fun x => toricAnalyticCovectorLogVector i x (p i x)))
        (toricAnalyticNormalizeFrame (liftCoordinates ⟨0, 0, -k⟩) j
        (fun x => toricAnalyticCovectorLogVector j x (p j x))) torus) :
    ∀ i, p i = 0 := by
  let d := liftCoordinates ⟨0, 0, -k⟩
  let g (i : MaximalChart) (x : V) := toricAnalyticCovectorLogVector i x (p i x)
  let F (i : MaximalChart) := toricAnalyticNormalizeFrame d i (g i)
  have hReg (i : MaximalChart) : toricAnalyticRegularLogCoefficients toricAnalyticLogRay i {i} (g i) :=
    toricAnalyticRegularLogCoefficients_covectorLogVector i {i} (hp i).differentiableOn
  have hg (i : MaximalChart) : Differentiable ℂ (g i) := by
    apply differentiableOn_univ.mp
    simpa [toricCechPuncturedCoordinates_singleton, puncturedCoordinates] using (hReg i).1
  have hF (i : MaximalChart) : DifferentiableOn ℂ (F i) torus :=
    toricAnalyticNormalizeFrame_differentiableOn _ _ (hg i).differentiableOn
  have hSupport (i : MaximalChart) (m : Ray) (hm : toricLaurentCoefficient (F i)
      (toricLaurentChartExponentEquiv 0 m) ≠ 0) :
      ∀ a, 0 ≤ rayPairing a (toricLaurentExponent m) + d a := by
    intro a
    obtain ⟨j, hj⟩ := exists_maximalChart_ray a
    have hC := toricLaurentCoefficient_congr_torus (hGlue i j) (toricLaurentChartExponentEquiv 0 m)
    have hm' : toricLaurentCoefficient (F j) (toricLaurentChartExponentEquiv 0 m) ≠ 0 :=
      fun hz => hm (hC.trans hz)
    exact toricLaurent_normalizeFrame_support d {j} (by simp) (hReg j).1 m hm' a
      (by simpa [mem_cechCommonRays] using hj)
  have hD (a : Fin 6) : d a ≤ 0 := by
    fin_cases a <;> simp [d, liftCoordinates, hk]
  have hCoeff (i : MaximalChart) (m : Ray) : toricLaurentCoefficient (F i) m = 0 := by
    let n := (toricLaurentChartExponentEquiv 0).symm m
    have he : toricLaurentChartExponentEquiv 0 n = m := Equiv.apply_symm_apply _ _
    rw [← he]
    by_contra hn
    have hs := hSupport i n hn
    have hWeight : toricLaurentExponent n = 0 :=
      character_eq_zero_of_nonnegative_rayPairings _ (fun a => by have := hs a; have := hD a; omega)
    have hZ : 0 ≤ -k := by simpa [hWeight, d, liftCoordinates] using hs 5
    have hk₀ : k = 0 := by omega
    apply hn
    apply toricAnalyticLogRay_vertex_injective i
    funext t
    have ha : chartFacet i t ∈ cechCommonRays {i} := by
      simp only [mem_cechCommonRays, Finset.mem_singleton, forall_eq]
      exact Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩
    have hOrder : rayPairing (chartFacet i t) (toricLaurentExponent n) + d (chartFacet i t) = 0 := by
      rw [hWeight, map_zero, zero_add]
      have hD₀ : d = 0 := by ext a; fin_cases a <;> simp [d, liftCoordinates, hk₀]
      rw [hD₀]
      rfl
    simpa only [F, map_zero] using
      toricAnalyticRegularLogCoefficients_zero_residue toricAnalyticLogRay d {i} i (by simp) (hReg i) n
        (chartFacet i t) ha hOrder
  intro i
  have hEq : EqOn (F i) (toricAnalyticNormalizeFrame (E := V) d i 0) torus := by
    intro z hz
    rw [← (toricLaurentExpansion_hasSum (hF i) hz).tsum_eq]
    simp [toricAnalyticNormalizeFrame, hCoeff]
  have hLoc (t : Fin 3) := toricAnalyticFrame_eqOn_of_normalize_eq d i {i}
    ((differentiable_pi.mp (hg i)) t).differentiableOn
    (differentiable_const (c := (0 : ℂ))).differentiableOn
    (fun z hz => congrFun (hEq hz) t)
  have hDense : Dense torus := by
    simpa [puncturedCoordinates, Set.pi] using
      (dense_pi (univ : Set (Fin 3)) (s := fun _ => ({0}ᶜ : Set ℂ))
        (fun _ _ => dense_compl_singleton 0))
  have hEqP : EqOn (p i) 0 univ := by
    apply continuousOn_eqOn_of_dense_normed hDense isOpen_univ (hp i).continuous.continuousOn
      continuous_const.continuousOn
    intro y hy
    apply toricAnalyticCovectorLogVector_injective i y (fun t => hy.2 t (Finset.mem_univ t))
    have hy' : y ∈ puncturedCoordinates (toricCechPuncturedCoordinates i {i}) := fun t _ =>
      hy.2 t (Finset.mem_univ _)
    funext t
    simpa [g, toricAnalyticCovectorLogVector, toricAnalyticLogCoordinates] using hLoc t hy'
  exact funext fun x => hEqP (mem_univ x)

end

end Uniruledness.AbelianCover
