import Uniruledness.AbelianCover.FiniteMorseFlowConnectionElimination
import Uniruledness.AbelianCover.MorseConnectingOrbitTubeAtLevel
import Uniruledness.AbelianCover.TransportedMorseDisksOfUniqueConnection
import Uniruledness.AbelianCover.WideMorseTubeFromTransportedDisks
import Uniruledness.AbelianCover.CenteredTransverseMorseTube
import Uniruledness.AbelianCover.CubicWidthMorseCancellation
import Uniruledness.AbelianCover.RelativeMorsePairCancellation

/-! A native transverse index-two/index-three connecting orbit in
a seven-dimensional compact Morse band cancels the pair and identifies
its original six-dimensional end levels. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev S := J (Fin 7 → ℝ)
private abbrev L := J (Fin 6 → ℝ)
private abbrev R := J ℝ
private abbrev B₄ := sphere (0 : Euc 5) 1
private abbrev B₂ := sphere (0 : Euc 3) 1

local instance transverseIndexTwoThreeBeltDimension : Fact (finrank ℝ (Euc 5) = 4 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩
local instance transverseIndexTwoThreeCoreDimension : Fact (finrank ℝ (Euc 3) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {M : Type} [TopologicalSpace M] [T2Space M] [SigmaCompactSpace M]
  [ChartedSpace (Fin 7 → ℝ) M] [IsManifold S ∞ M]

set_option maxHeartbeats 41000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- Under the exact Morse charts, gradient matching, and complementary
transverse limiting slices, the two marked regular end levels are
diffeomorphic. -/
theorem exists_level_diffeomorph_of_transverse_indexTwoThree_connection
    (f : M → ℝ) (hf : ContMDiff S R ∞ f)
    (G : CompactGradientLikeFlow (D := Fin 7 → ℝ) f)
    {p q x : M} {a m b l u : ℝ} (hp : a < f p) (hpm : f p < m) (hmq : m < f q) (hq : f q < b)
    (hx : f x = m) (hK : IsCompact (f ⁻¹' Icc a b))
    (hCrit : {z | f z ∈ Icc a b ∧ mfderiv S R f z = 0} = {p, q})
    (hPos : ∀ y, f y ∈ Ioo (f p) (f q) → (0 : ℝ) < mfderiv S R f y (G.field y))
    (hBack : Tendsto (fun t => G.flow (x, t)) atBot (𝓝 p))
    (hForward : Tendsto (fun t => G.flow (x, t)) atTop (𝓝 q))
    (hUnique : ∀ y, Tendsto (fun t => G.flow (y, t)) atBot (𝓝 p) →
      Tendsto (fun t => G.flow (y, t)) atTop (𝓝 q) → ∃ t : ℝ, G.flow (y, t) = x)
    (hMiddle : m ∈ Ioo l u) (hMK : IsCompact (f ⁻¹' Icc l u))
    (hMPos : ∀ y, f y ∈ Icc l u → (0 : ℝ) < mfderiv S R f y (G.field y))
    (Kp : OpenPartialHomeomorph M (ℂ × Euc 5))
    (Kq : OpenPartialHomeomorph M (Euc 3 × Euc 4))
    (hKp : ContMDiffOn S (J (ℂ × Euc 5)) ∞ Kp Kp.source)
    (hKpi : ContMDiffOn (J (ℂ × Euc 5)) S ∞ Kp.symm Kp.target)
    (hKq : ContMDiffOn S (J (Euc 3 × Euc 4)) ∞ Kq Kq.source)
    (hKqi : ContMDiffOn (J (Euc 3 × Euc 4)) S ∞ Kq.symm Kq.target)
    (hKp₀ : Kp p = 0) (hKq₀ : Kq q = 0)
    (hKpF : ∀ y ∈ Kp.source, f y = f p + quadraticMorseFunction (Kp y))
    (hKqF : ∀ y ∈ Kq.source, f y = f q + quadraticMorseFunction (Kq y))
    (Up Uq : Set M) (hUp : IsOpen Up) (hUq : IsOpen Uq)
    (hpUp : p ∈ Up) (hqUq : q ∈ Uq) (hUpK : Up ⊆ Kp.source) (hUqK : Uq ⊆ Kq.source)
    (hPMatch : ∀ y ∈ Up, G.field y = morseChartGradientField Kp y)
    (hQMatch : ∀ y ∈ Uq, G.field y = morseChartGradientField Kq y)
    (A : RegularLevelAtlas (I := Fin 7) f a 6)
    (B : RegularLevelAtlas (I := Fin 7) f b 6)
    (C : RegularLevelAtlas (I := Fin 7) f m 6) :
    letI := A.chartedSpace
    letI := B.chartedSpace
    letI := C.chartedSpace
    ∀ (e : B₄ → {y // f y = m}) (j : B₂ → {y // f y = m})
      (_he : ContMDiff (𝓡 4) L ∞ e) (_hj : ContMDiff (𝓡 2) L ∞ j)
      (_hE : IsClosedEmbedding e) (_hJ : IsClosedEmbedding j)
      (_hB : range e = {z | Tendsto (fun t => G.flow (z.val, t)) atBot (𝓝 p)})
      (_hF : range j = {z | Tendsto (fun t => G.flow (z.val, t)) atTop (𝓝 q)})
      (v : B₄) (w : B₂) (_hMeet : e v = j w)
      (_hTrans : IsTransverseIntersectionAt (D := Euc 4) (D' := Euc 2) (F := Fin 6 → ℝ) e j v w),
      Nonempty ({y // f y = a} ≃ₘ^∞⟮L, L⟯ {y // f y = b}) := by
  let := A.chartedSpace
  let := B.chartedSpace
  let := C.chartedSpace
  intro e j he hj hE hJ hB hF v w hMeet hTrans
  obtain ⟨b₁, b₂, V₀, K₀, σ, _, hbV, hK₀S, hK₀s, hK₀i, _, hK₀L, _⟩ :=
    exists_morse_connecting_orbit_tube_at_level f hf G.field G.smooth_field G.flow G.smooth_flow
      G.flow_zero G.integral_curve G.flow_add G.nonnegative_height hMK hMPos hMiddle C
      (by simp) p q e j he hj hE hJ hB hF v w hMeet hTrans
  have hKpq : IsCompact (f ⁻¹' Icc (f p) (f q)) :=
    hK.of_isClosed_subset (isClosed_Icc.preimage hf.continuous) (preimage_mono (Icc_subset_Icc hp.le hq.le))
  have hUniqueAt (y : M) (hy : f y = m)
      (hP : Tendsto (fun t => G.flow (y, t)) atBot (𝓝 p))
      (hQ : Tendsto (fun t => G.flow (y, t)) atTop (𝓝 q)) : y = x := by
    obtain ⟨t, ht⟩ := hUnique y hP hQ
    have hZero := eq_orbit_times_of_same_regular_height f hf G.field G.flow G.integral_curve
      G.nonnegative_height (fun z hz => hPos z (hz.symm ▸ ⟨hpm, hmq⟩)) y
      ((congrArg f ht).trans hx) ((congrArg f (G.flow_zero y)).trans hy)
    exact (G.flow_zero y).symm.trans (hZero ▸ ht)
  let lo := (f p + m) / 2
  let hi := (m + f q) / 2
  have hlo : lo ∈ Ioo (f p) m := by dsimp [lo]; constructor <;> linarith
  have hhi : hi ∈ Ioo m (f q) := by dsimp [hi]; constructor <;> linarith
  have hDisks := exists_transported_morse_disks_of_unique_connection f hf G.field G.smooth_field
    G.flow G.smooth_flow G.flow_zero G.integral_curve G.flow_add G.nonnegative_height
    hKpq hPos (hx.symm ▸ ⟨hpm, hmq⟩) hBack hForward hUnique
    ⟨hlo.1, hlo.2.trans hmq⟩ ⟨hpm.trans hhi.1, hhi.2⟩
    Kp Kq hKp hKpi hKq hKqi hKp₀ hKq₀ hKpF hKqF hUp hUq hpUp hqUq hUpK hUqK hPMatch hQMatch
  have hCenterK : ((b₁, b₂), m) ∈ K₀.source := hK₀S.symm ▸ ⟨hbV, hMiddle⟩
  obtain ⟨hCenterF, hCenterP, hCenterQ⟩ := hK₀L _ hCenterK
  have hCenterEq : K₀ ((b₁, b₂), m) = x :=
    hUniqueAt _ hCenterF (hCenterP.mpr rfl) (hCenterQ.mpr rfl)
  obtain ⟨D, hDs, hDi, hDAt, hDEq, hDT, hDL⟩ :=
    exists_centered_transverse_morse_tube f
      (fun y => Tendsto (fun t => G.flow (y, t)) atBot (𝓝 p))
      (fun y => Tendsto (fun t => G.flow (y, t)) atTop (𝓝 q)) K₀ hK₀s hK₀i b₁ b₂
      ⟨hpm, hmq⟩ hCenterK hK₀L Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  have hDAt' : (f x, (0 : ℂ × Euc 4)) ∈ D.source := hx.symm ▸ hDAt
  have hDEq' : D (f x, 0) = x := by rw [hx, hDEq, hCenterEq]
  have hpOut : p ∉ D.target := fun he => (hDT he).1.false
  have hqOut : q ∉ D.target := fun he => (hDT he).2.false
  obtain ⟨l', hl', u', hu', hlH, huH, SWidth, hSs, hSi, hSH, hSp, hSq, hWidths⟩ :=
    exists_wide_morse_tube_of_transported_disks f hf G.field G.flow G.flow_zero
      G.integral_curve G.flow_add G.nonnegative_height (hx.symm ▸ ⟨hpm, hmq⟩)
      hPos hUnique hlo.1 (hx.symm ▸ hlo.2) (hx.symm ▸ hhi.1) hhi.2 Kp Kq
      hDisks (by simp [Complex.finrank_real_complex]) (by simp) D hDs hDi hDAt' hDEq' (fun y hy => (hDL y hy).1)
      (fun y hy => (hDL y hy).2.1) (fun y hy => (hDL y hy).2.2) hpOut hqOut
  obtain ⟨g, hg, ⟨J₀, _, _, hEq, hFJ, hGJ⟩, hRemoved⟩ :=
    exists_cancel_morse_pair_of_cubic_width_chart f hf p q hp (hx.symm ▸ hpm) (hx.symm ▸ hmq)
      hq SWidth hSs hSi hl' hu' hSp hSq
      (fun y hy hd => hCrit ▸ (show y ∈ {z | f z ∈ Icc a b ∧ mfderiv S R f z = 0}
        from ⟨Ioo_subset_Icc_self hy, hd⟩)) hlH huH hSH hWidths
  exact exists_originalLevelDiffeomorph_of_supported_morse_pair_removal hg
    (hp.trans (hpm.trans (hmq.trans hq))) (by simp : Fintype.card (Fin 7) = 6 + 1)
    A B hK hCrit hEq hFJ hGJ hRemoved

end

end Uniruledness.AbelianCover
