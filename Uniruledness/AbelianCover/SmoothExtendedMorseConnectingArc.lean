import Uniruledness.AbelianCover.ExtendedConnectingOrbitHeight
import Uniruledness.AbelianCover.EscapingMorseBranchHeightCoordinates
import Uniruledness.AbelianCover.SmoothCompactMorseConnectingOrbit

/-! A compact Morse connecting arc extends through both
critical points along its opposite radial branches. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {D M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M]

private abbrev Model (Z : Type*) [NormedAddCommGroup Z] [NormedSpace ℝ Z] := 𝓘(ℝ, Z)
private abbrev R := Model ℝ

set_option maxHeartbeats 6000000 in
/-- Extend a compact connecting arc on both sides. The
exterior curves agree with its radial germs, and the three
pieces have disjoint images away from the endpoint joins. -/
theorem exists_smooth_extended_morse_connecting_arc
    (f : M → ℝ) {p q : M} (hpq : f p < f q)
    (Γ₀ : ℝ → M) (hSmooth : ∀ s ∈ Icc (0 : ℝ) 1, ContMDiffAt R (Model D) ∞ Γ₀ s)
    (hInj : InjOn Γ₀ (Icc 0 1))
    (hHeight : ∀ s ∈ Icc (0 : ℝ) 1, f (Γ₀ s) = connectingOrbitCompactHeight (f p) (f q) s)
    {a b : ℝ} (ha : a < f p) (hb : f q < b) {δ : ℝ} (hδ : 0 < δ)
    (γL γR : ℝ → M)
    (hSmL : ContMDiffOn R (Model D) ∞ γL (Ioo (f p) b))
    (hSmR : ContMDiffOn R (Model D) ∞ γR (Ioo a (f q)))
    (hHeightL : ∀ r ∈ Ioo (f p) b, f (γL r) = r)
    (hHeightR : ∀ r ∈ Ioo a (f q), f (γR r) = r)
    (hGermL : (fun s => γL (connectingOrbitCompactHeight (f p) (f q) s)) =ᶠ[𝓝[<] 0] Γ₀)
    (hGermR : (fun s => γR (connectingOrbitCompactHeight (f p) (f q) s)) =ᶠ[𝓝[>] 1] Γ₀)
    (hDisLC : Disjoint (γL '' Ioo (f p) b) (Γ₀ '' Icc 0 1))
    (hDisLR : Disjoint (γL '' Ioo (f p) b) (γR '' Ioo a (f q)))
    (hDisCR : Disjoint (Γ₀ '' Icc 0 1) (γR '' Ioo a (f q))) :
    let H := extendedConnectingOrbitHeight (f p) (f q) δ
    ∃ l < 0, ∃ u > 1, ∃ Γ : ℝ → M,
      InjOn Γ (Icc l u) ∧ (∀ s ∈ Icc l u, ContMDiffAt R (Model D) ∞ Γ s) ∧
      EqOn Γ Γ₀ (Icc 0 1) ∧ Γ =ᶠ[𝓝 0] Γ₀ ∧ Γ =ᶠ[𝓝 1] Γ₀ ∧
      EqOn Γ (γL ∘ H) (Iio 0) ∧ EqOn Γ (γR ∘ H) (Ioi 1) ∧
      MapsTo H (Ico l 0) (Ioo (f p) b) ∧ MapsTo H (Ioc 1 u) (Ioo a (f q)) ∧
      (∀ s ∈ Icc l u, f (Γ s) = H s) ∧
      f q < H l ∧ H u < f p ∧ deriv H l < 0 ∧ deriv H u < 0 := by
  dsimp only
  let H := extendedConnectingOrbitHeight (f p) (f q) δ
  let α := (a + f p) / 2
  let β := (f q + b) / 2
  have hα : α ∈ Ioo a (f p) := by dsimp [α]; constructor <;> linarith
  have hβ : β ∈ Ioo (f q) b := by dsimp [β]; constructor <;> linarith
  obtain ⟨l, hl, hL⟩ := exists_extendedConnectingOrbitHeight_left hpq hδ.le (hpq.trans hβ.1)
  obtain ⟨u, hu, hU⟩ := exists_extendedConnectingOrbitHeight_right hpq hδ.le (hα.2.trans hpq)
  change H l = β at hL
  change H u = α at hU
  have hH₀ : H 0 = f p := by
    rw [show H 0 = connectingOrbitCompactHeight (f p) (f q) 0 from
      extendedConnectingOrbitHeight_eq_compact ⟨by linarith, by linarith⟩,
      connectingOrbitCompactHeight_zero]
  have hH₁ : H 1 = f q := by
    rw [show H 1 = connectingOrbitCompactHeight (f p) (f q) 1 from
      extendedConnectingOrbitHeight_eq_compact ⟨by linarith, by linarith⟩,
      connectingOrbitCompactHeight_one]
  have hAntiL := strictAntiOn_extendedConnectingOrbitHeight_left hpq δ
  have hAntiR := strictAntiOn_extendedConnectingOrbitHeight_right hpq δ
  have hLeft (s : ℝ) (hs : s ∈ Ico l 0) : H s ∈ Ioo (f p) b := by
    have hs₀ : s ∈ Iic (0 : ℝ) := hs.2.le
    refine ⟨hH₀ ▸ hAntiL hs₀ (mem_Iic.mpr le_rfl) hs.2, ?_⟩
    have hlb : H l < b := by rw [hL]; exact hβ.2
    exact (hAntiL.antitoneOn (mem_Iic.mpr hl.le) hs₀ hs.1).trans_lt hlb
  have hRight (s : ℝ) (hs : s ∈ Ioc 1 u) : H s ∈ Ioo a (f q) := by
    have hs₁ : s ∈ Ici (1 : ℝ) := hs.1.le
    refine ⟨?_, hH₁ ▸ hAntiR (mem_Ici.mpr le_rfl) hs₁ hs.1⟩
    exact (hU.symm ▸ hα.1).trans_le (hAntiR.antitoneOn hs₁ (mem_Ici.mpr hu.le) hs.2)
  let Γ (s : ℝ) := if s < 0 then γL (H s) else if 1 < s then γR (H s) else Γ₀ s
  have hΓL (s : ℝ) (hs : s < 0) : Γ s = γL (H s) := ite_eq_left hs
  have hΓR (s : ℝ) (hs : 1 < s) : Γ s = γR (H s) := by
    simp [Γ, hs, (zero_lt_one.trans hs).not_gt]
  have hΓC : EqOn Γ Γ₀ (Icc 0 1) := by
    intro s hs
    simp [Γ, hs.1.not_gt, hs.2.not_gt]
  have hHEq₀ : H =ᶠ[𝓝 (0 : ℝ)] connectingOrbitCompactHeight (f p) (f q) :=
    (isOpen_Ioo.eventually_mem (show (0 : ℝ) ∈ Ioo (-δ) (1 + δ) from ⟨by linarith, by linarith⟩)).mono
      (fun s hs => extendedConnectingOrbitHeight_eq_compact (Ioo_subset_Icc_self hs))
  have hHEq₁ : H =ᶠ[𝓝 (1 : ℝ)] connectingOrbitCompactHeight (f p) (f q) :=
    (isOpen_Ioo.eventually_mem (show (1 : ℝ) ∈ Ioo (-δ) (1 + δ) from ⟨by linarith, by linarith⟩)).mono
      (fun s hs => extendedConnectingOrbitHeight_eq_compact (Ioo_subset_Icc_self hs))
  have hE₀ : Γ =ᶠ[𝓝 (0 : ℝ)] Γ₀ := by
    have hA : Γ =ᶠ[𝓝[<] (0 : ℝ)] Γ₀ := by
      filter_upwards [self_mem_nhdsWithin, hHEq₀.filter_mono nhdsWithin_le_nhds, hGermL] with s hs he hg
      rw [hΓL s hs, he]
      exact hg
    have hB : Γ =ᶠ[𝓝[≥] (0 : ℝ)] Γ₀ := by
      have hNear : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s < 1 := Iio_mem_nhds zero_lt_one
      filter_upwards [self_mem_nhdsWithin, hNear.filter_mono nhdsWithin_le_nhds] with s hs ht
      exact hΓC ⟨hs, ht.le⟩
    rw [← nhdsLT_sup_nhdsGE]
    exact eventually_sup.mpr ⟨hA, hB⟩
  have hE₁ : Γ =ᶠ[𝓝 (1 : ℝ)] Γ₀ := by
    have hA : Γ =ᶠ[𝓝[>] (1 : ℝ)] Γ₀ := by
      filter_upwards [self_mem_nhdsWithin, hHEq₁.filter_mono nhdsWithin_le_nhds, hGermR] with s hs he hg
      rw [hΓR s hs, he]
      exact hg
    have hB : Γ =ᶠ[𝓝[≤] (1 : ℝ)] Γ₀ := by
      have hNear : ∀ᶠ s : ℝ in 𝓝 (1 : ℝ), 0 < s := Ioi_mem_nhds zero_lt_one
      filter_upwards [self_mem_nhdsWithin, hNear.filter_mono nhdsWithin_le_nhds] with s hs ht
      exact hΓC ⟨ht.le, hs⟩
    rw [← nhdsLE_sup_nhdsGT]
    exact eventually_sup.mpr ⟨hB, hA⟩
  have hOn (s : ℝ) (hs : s ∈ Icc l u) : f (Γ s) = H s := by
    by_cases h₀ : s < 0
    · rw [hΓL s h₀]
      exact hHeightL _ (hLeft s ⟨hs.1, h₀⟩)
    by_cases h₁ : 1 < s
    · rw [hΓR s h₁]
      exact hHeightR _ (hRight s ⟨h₁, hs.2⟩)
    have hc : s ∈ Icc (0 : ℝ) 1 := ⟨le_of_not_gt h₀, le_of_not_gt h₁⟩
    rw [hΓC hc, hHeight s hc]
    exact (extendedConnectingOrbitHeight_eq_compact ⟨(neg_nonpos.mpr hδ.le).trans hc.1,
      hc.2.trans (le_add_of_nonneg_right hδ.le)⟩).symm
  have hImgL (s : ℝ) (hs : s ∈ Ico l 0) : Γ s ∈ γL '' Ioo (f p) b :=
    ⟨H s, hLeft s hs, (hΓL s hs.2).symm⟩
  have hImgR (s : ℝ) (hs : s ∈ Ioc 1 u) : Γ s ∈ γR '' Ioo a (f q) :=
    ⟨H s, hRight s hs, (hΓR s hs.1).symm⟩
  have hImgC (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : Γ s ∈ Γ₀ '' Icc 0 1 :=
    ⟨s, hs, (hΓC hs).symm⟩
  have hStrict (s t : ℝ) (hs : s ∈ Icc l u) (ht : t ∈ Icc l u) (hst : s < t)
      (he : Γ s = Γ t) : False := by
    have hVal : H s = H t := (hOn s hs).symm.trans ((congrArg f he).trans (hOn t ht))
    rcases lt_or_ge t 0 with htL | htNL
    · exact (hAntiL (hst.trans htL).le htL.le hst).ne hVal.symm
    rcases lt_or_ge 1 s with hsR | hsNR
    · exact (hAntiR hsR.le (hsR.trans hst).le hst).ne hVal.symm
    rcases lt_or_ge s 0 with hsL | hsNL
    · have hsI : s ∈ Ico l 0 := ⟨hs.1, hsL⟩
      rcases lt_or_ge 1 t with htR | htNR
      · exact Set.disjoint_left.mp hDisLR (hImgL s hsI) (he ▸ hImgR t ⟨htR, ht.2⟩)
      · exact Set.disjoint_left.mp hDisLC (hImgL s hsI) (he ▸ hImgC t ⟨htNL, htNR⟩)
    have hsC : s ∈ Icc (0 : ℝ) 1 := ⟨hsNL, hsNR⟩
    rcases lt_or_ge 1 t with htR | htNR
    · exact Set.disjoint_left.mp hDisCR (hImgC s hsC) (he ▸ hImgR t ⟨htR, ht.2⟩)
    have htC : t ∈ Icc (0 : ℝ) 1 := ⟨htNL, htNR⟩
    exact hst.ne (hInj hsC htC ((hΓC hsC).symm.trans (he.trans (hΓC htC))))
  have hInj' : InjOn Γ (Icc l u) := by
    intro s hs t ht he
    exact le_antisymm (le_of_not_gt (fun h => hStrict t s ht hs h he.symm))
      (le_of_not_gt (fun h => hStrict s t hs ht h he))
  have hHSm : ContMDiff R R ∞ H := (contDiff_extendedConnectingOrbitHeight hpq.le δ).contMDiff
  have hOuterL : f q < H l := by rw [hL]; exact hβ.1
  have hOuterR : H u < f p := by rw [hU]; exact hα.2
  refine ⟨l, hl, u, hu, Γ, hInj', ?_, hΓC, hE₀, hE₁, fun s hs => hΓL s hs,
    fun s hs => hΓR s hs, fun s hs => hLeft s hs, fun s hs => hRight s hs, hOn, hOuterL, hOuterR,
    deriv_extendedConnectingOrbitHeight_neg hpq (Or.inl hl),
    deriv_extendedConnectingOrbitHeight_neg hpq (Or.inr hu)⟩
  intro s hs
  rcases lt_trichotomy s 0 with hsL | rfl | hsNL
  · exact ((hSmL.contMDiffAt (isOpen_Ioo.mem_nhds (hLeft s ⟨hs.1, hsL⟩))).comp s
      hHSm.contMDiffAt).congr_of_eventuallyEq ((isOpen_Iio.eventually_mem (show s ∈ Iio (0 : ℝ) from hsL)).mono hΓL)
  · exact (hSmooth 0 ⟨le_rfl, zero_le_one⟩).congr_of_eventuallyEq hE₀
  rcases lt_trichotomy s 1 with hsC | rfl | hsR
  · exact (hSmooth s ⟨hsNL.le, hsC.le⟩).congr_of_eventuallyEq
      ((isOpen_Ioo.eventually_mem ⟨hsNL, hsC⟩).mono (fun _ ht => hΓC (Ioo_subset_Icc_self ht)))
  · exact (hSmooth 1 ⟨zero_le_one, le_rfl⟩).congr_of_eventuallyEq hE₁
  · exact ((hSmR.contMDiffAt (isOpen_Ioo.mem_nhds (hRight s ⟨hsR, hs.2⟩))).comp s
      hHSm.contMDiffAt).congr_of_eventuallyEq ((isOpen_Ioi.eventually_mem (show s ∈ Ioi (1 : ℝ) from hsR)).mono hΓR)

end

end Uniruledness.AbelianCover
