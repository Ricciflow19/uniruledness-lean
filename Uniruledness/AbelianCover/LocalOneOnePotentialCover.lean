import Uniruledness.AbelianCover.HolomorphicAtlasChange
import Uniruledness.AbelianCover.LocalCurvaturePotentialCechClass
import Uniruledness.AbelianCover.LocalOneOneCurvaturePotential
import Uniruledness.AbelianCover.RealOneOneChartClasses

/-!
# A finite cover by local real ddᶜ potentials
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set TopologicalSpace
open scoped ContDiff Topology

noncomputable section

private abbrev C (n : ℕ) := Fin n → ℂ

set_option maxHeartbeats 6700000 in
set_option backward.isDefEq.respectTransparency false in
/-- A smooth closed real form of type (1,1) admits a real local
potential around every point of its domain. -/
theorem exists_realOneOneCurvaturePotential_near
    {n : ℕ} {U : Set (C n)} (hU : IsOpen U)
    (η : C n → (C n) [⋀^Fin 2]→L[ℝ] ℝ) (hη : ContDiffOn ℝ ∞ η U)
    (hClosed : ∀ y ∈ U, extDeriv η y = 0)
    (hType : ∀ y ∈ U, ∀ u v : C n, η y ![I • u, I • v] = η y ![u, v])
    (x : C n) (hx : x ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ball x r ⊆ U ∧ ∃ p : C n → ℝ,
      ContDiffOn ℝ ∞ p (ball x r) ∧ EqOn (extDeriv (complexPotentialOneForm p)) η (ball x r) := by
  obtain ⟨R, hR, hBall⟩ := Metric.isOpen_iff.mp hU x hx
  let η₀ (z : C n) := η (z + x)
  have hMap : MapsTo (fun z : C n => z + x) (ball 0 R) U := by
    intro z hz
    apply hBall
    simpa [mem_ball, dist_eq_norm] using hz
  have hη₀ : ContDiffOn ℝ ∞ η₀ (ball 0 R) :=
    hη.comp (contDiff_id.add contDiff_const).contDiffOn hMap
  have hClosed₀ (z : C n) (hz : z ∈ ball 0 R) : extDeriv η₀ z = 0 := by
    have hD := (hη.contDiffAt (hU.mem_nhds (hMap hz))).differentiableAt (by simp)
    exact (extDeriv_translate η x z hD).trans (hClosed _ (hMap hz))
  let r := R / 2
  have hr : 0 < r := by dsimp [r]; positivity
  have hrR : r < R := by dsimp [r]; linarith
  obtain ⟨p₀, hp₀, hEq₀⟩ := exists_realOneOneCurvaturePotentialOnBall hr hrR η₀ hη₀ hClosed₀
    (fun z hz => hType _ (hMap hz))
  let p (y : C n) := p₀ (y - x)
  have hSub : MapsTo (fun y : C n => y - x) (ball x r) (ball 0 r) := by
    intro y hy
    simpa only [mem_ball, dist_eq_norm, sub_zero] using hy
  refine ⟨r, hr, (ball_subset_ball hrR.le).trans hBall, p,
    hp₀.comp (contDiff_id.sub contDiff_const).contDiffOn hSub, ?_⟩
  intro y hy
  have hpAt : ContDiffAt ℝ 2 p₀ (y - x) :=
    (hp₀.of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds (hSub hy))
  have hT : AnalyticAt ℂ (fun z : C n => z - x) y := analyticAt_id.sub analyticAt_const
  have hC := extDeriv_complexPotentialOneForm_comp_of_holomorphic
    (x := y) (u := fun z : C n => z - x) hpAt hT
  have hL : fderiv ℝ (fun z : C n => z - x) y = ContinuousLinearMap.id ℝ (C n) :=
    ((hasFDerivAt_id y).sub_const x).fderiv
  rw [hL, hEq₀ (hSub hy)] at hC
  change extDeriv (complexPotentialOneForm (p₀ ∘ fun z : C n => z - x)) y = _
  rw [hC]
  ext w
  change η (y - x + x) w = η y w
  rw [sub_add_cancel]

set_option maxHeartbeats 8400000 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed real (1,1)-form on a compact complex atlas has local
real potentials on a finite covering family. -/
theorem exists_finite_smoothChartCurvaturePotentials {M : Type} [TopologicalSpace M] [CompactSpace M] {n : ℕ}
    (c : M → OpenPartialHomeomorph M (C n)) (hSource : ∀ q, q ∈ (c q).source)
    (hTrans : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (η : closedChartTwoForms c (holomorphicAtlasDerivative c))
    (hType : η ∈ realOneOneChartForms c (holomorphicAtlasDerivative c)) :
    ∃ (s : Finset M) (U : s → Opens M), iSup U = ⊤ ∧
      ∃ p : LocalCurvaturePotentials c U η.val,
        ∀ j i x, x ∈ cotangentChartDomain c (U j) i → ContDiffAt ℝ ∞ (p.potential j ∘ (c i).symm) x := by
  classical
  have hLocal (q : M) : ∃ (r : ℝ), 0 < r ∧ ball (c q q) r ⊆ (c q).target ∧
      ∃ p : C n → ℝ, ContDiffOn ℝ ∞ p (ball (c q q) r) ∧
        EqOn (extDeriv (complexPotentialOneForm p)) (η.val q) (ball (c q q) r) :=
    exists_realOneOneCurvaturePotential_near (c q).open_target (η.val q)
      (smoothCompatibleChartForms_smooth (closedChartTwoForms_compatible η) q)
      (closedChartTwoForms_closed η q) (fun x hx => hType q x hx) (c q q) ((c q).map_source (hSource q))
  choose r hr hrIn p hp hEq using hLocal
  let U (q : M) : Opens M :=
    ⟨(c q).source ∩ (c q) ⁻¹' ball (c q q) (r q),
      (c q).continuousOn.isOpen_inter_preimage (c q).open_source isOpen_ball⟩
  have hSelf (q : M) : q ∈ U q := ⟨hSource q, (show c q q ∈ ball (c q q) (r q) from mem_ball_self (hr q))⟩
  have hCover : (univ : Set M) ⊆ ⋃ i : M, (U i : Set M) :=
    fun y _ => mem_iUnion_of_mem y (hSelf y)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun i : M => (U i : Set M))
    (fun i => (U i).isOpen) hCover
  let V (i : s) := U i.val
  have hV : iSup V = ⊤ := by
    apply top_unique
    intro q _
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hs (mem_univ q))
    obtain ⟨his, hiq⟩ := mem_iUnion.mp hi
    exact Opens.mem_iSup.mpr ⟨⟨i, his⟩, hiq⟩
  let f (j : s) (q : M) := p j.val (c j.val q)
  have hIn (j : s) (i : M) (x : C n) (hx : x ∈ cotangentChartDomain c (V j) i) :
      x ∈ ((c i).symm.trans (c j.val)).source ∧
        ((c i).symm.trans (c j.val)) x ∈ ball (c j.val j.val) (r j.val) :=
    ⟨⟨hx.1, hx.2.1⟩, hx.2.2⟩
  have hSmooth (j : s) (i : M) (x : C n) (hx : x ∈ cotangentChartDomain c (V j) i) :
      ContDiffAt ℝ ∞ (f j ∘ (c i).symm) x := by
    have h := hIn j i x hx
    have ht := hTrans i j.val x h.1
    have hφ := (hp j.val).contDiffAt (isOpen_ball.mem_nhds h.2)
    exact hφ.comp x (ht.contDiffAt.restrict_scalars ℝ)
  refine ⟨s, V, hV, ?_⟩
  refine ⟨{ potential := f, smooth := fun j i x hx => (hSmooth j i x hx).of_le (by simp),
            curvature := ?_ }, hSmooth⟩
  intro j i x hx
  let T := (c i).symm.trans (c j.val)
  have h := hIn j i x hx
  have ht := hTrans i j.val x h.1
  have hφ : ContDiffAt ℝ 2 (p j.val) (T x) :=
    ((hp j.val).of_le (by simp)).contDiffAt (isOpen_ball.mem_nhds h.2)
  have hR : fderiv ℝ T x = (fderiv ℂ T x).restrictScalars ℝ :=
    (ht.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  change extDeriv (complexPotentialOneForm (p j.val ∘ T)) x = _
  rw [extDeriv_complexPotentialOneForm_comp_of_holomorphic hφ ht, hEq j.val h.2, hR]
  exact (smoothCompatibleChartForms_pullback (closedChartTwoForms_compatible η) i j.val x h.1).symm

set_option backward.isDefEq.respectTransparency false in
/-- A closed real (1,1)-form on a compact complex atlas has real
curvature potentials on a finite covering family. -/
theorem exists_finite_chartCurvaturePotentials {M : Type} [TopologicalSpace M] [CompactSpace M] {n : ℕ}
    (c : M → OpenPartialHomeomorph M (C n)) (hSource : ∀ q, q ∈ (c q).source)
    (hTrans : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      AnalyticAt ℂ ((c i).symm.trans (c j)) x)
    (η : closedChartTwoForms c (holomorphicAtlasDerivative c))
    (hType : η ∈ realOneOneChartForms c (holomorphicAtlasDerivative c)) :
    ∃ (s : Finset M) (U : s → Opens M), iSup U = ⊤ ∧ Nonempty (LocalCurvaturePotentials c U η.val) := by
  obtain ⟨s, U, hU, p, _⟩ := exists_finite_smoothChartCurvaturePotentials c hSource hTrans η hType
  exact ⟨s, U, hU, ⟨p⟩⟩

end

end Uniruledness.AbelianCover
