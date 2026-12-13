import Mathlib.Order.Filter.Finite
import Mathlib.Topology.OpenPartialHomeomorph.Basic
import Uniruledness.AbelianCover.AnalyticCubicRoot

/-!
# Local coordinates for mixed ramified and unramified cubic equations
-/

namespace Uniruledness.AbelianCover

open Complex Filter
open scoped Topology

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

private abbrev V := I → ℂ

/-- The explicit system of cubics in a chart with a common nonvanishing denominator. -/
def cubicChartSolution (d : V (I := I) → ℂ) (s : I → V (I := I) → ℂ)
    (p : V (I := I) × V (I := I)) : Prop :=
  d p.1 ≠ 0 ∧ ∀ i, p.2 i ^ 3 = s i p.1 / d p.1

/-- Cubic powers in the ramified coordinates and the identity in the other coordinates. -/
def mixedCubicBaseCoordinates (B : Finset I) (v : V (I := I)) (i : I) : ℂ :=
  if i ∈ B then v i ^ 3 else v i

/-- Rescale the coordinates corresponding to the ramified roots. -/
def mixedCubicCoordinateScale (B : Finset I) (m : V (I := I)) : V (I := I) →L[ℂ] V (I := I) :=
  ContinuousLinearMap.pi fun i =>
    if i ∈ B then m i • ContinuousLinearMap.proj i else ContinuousLinearMap.proj i

/-- The local encoder respects diagonal rescaling of the radical coordinates. -/
def MixedCubicEncodeEquivariant (B : Finset I) (encode : V (I := I) × V (I := I) → V (I := I)) : Prop :=
  ∀ (m : V (I := I)) (p : V (I := I) × V (I := I)),
    encode (p.1, m * p.2) = mixedCubicCoordinateScale B m (encode p)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Replace active cubic coordinates by the rescaled roots, and solve
the other cubic equations by their analytic branches. The two maps
give inverse coordinates in neighborhoods of the chosen solution. -/
theorem cubicChartSolution_has_analyticLocalCoordinateMaps_with_diagonalEncoding
    (d : V (I := I) → ℂ) (s : I → V (I := I) → ℂ)
    (B : Finset I) (e : OpenPartialHomeomorph (V (I := I)) (V (I := I)))
    (a u : V (I := I)) (ha : a ∈ e.source)
    (hd : AnalyticAt ℂ d a) (hs : ∀ i, AnalyticAt ℂ (s i) a)
    (he : ∀ i ∈ B, ∀ x, e x i = s i x)
    (hu : cubicChartSolution d s (a, u)) (hOff : ∀ i ∉ B, u i ≠ 0) :
    ∃ (q : V (I := I)) (decode : V (I := I) → V (I := I) × V (I := I))
      (encode : V (I := I) × V (I := I) → V (I := I)),
      decode q = (a, u) ∧ encode (a, u) = q ∧
      (∀ᶠ v in 𝓝 q, ContinuousAt decode v) ∧
      (∀ᶠ p in 𝓝 (a, u), ContinuousAt encode p) ∧
      (∀ᶠ v in 𝓝 q, cubicChartSolution d s (decode v) ∧ encode (decode v) = v) ∧
      (∀ᶠ p in 𝓝 (a, u), cubicChartSolution d s p → decode (encode p) = p) ∧
      (∀ᶠ v in 𝓝 q, e (decode v).1 = mixedCubicBaseCoordinates B v) ∧
      (AnalyticAt ℂ e a → AnalyticAt ℂ encode (a, u)) ∧
      (AnalyticAt ℂ e.symm (e a) → AnalyticAt ℂ decode q) ∧
      MixedCubicEncodeEquivariant B encode := by
  have hd₀ : d a ≠ 0 := hu.1
  let v₀ := Complex.exp (Complex.log (d a) / 3)
  have hv₀ : v₀ ^ 3 = d a := by
    dsimp only [v₀]
    rw [← Complex.exp_nat_mul]
    norm_num only [Nat.cast_ofNat]
    rw [show (3 : ℂ) * (Complex.log (d a) / 3) = Complex.log (d a) by ring, Complex.exp_log hd₀]
  have hv : v₀ ≠ 0 := Complex.exp_ne_zero _
  obtain ⟨rootD, hrootD, hRootDAna, hRootDPow, _⟩ := exists_analyticCubicRoot hd hv hv₀
  have hRootDNZ : ∀ᶠ x in 𝓝 a, rootD x ≠ 0 :=
    hRootDAna.continuousAt.eventually (isOpen_compl_singleton.eventually_mem (hrootD.symm ▸ hv))
  have hdNZ : ∀ᶠ x in 𝓝 a, d x ≠ 0 :=
    hd.continuousAt.eventually (isOpen_compl_singleton.eventually_mem hd₀)
  let ρ (i : I) (x : V (I := I)) := s i x / d x
  have hρ (i : I) : AnalyticAt ℂ (ρ i) a := (hs i).div hd hd₀
  have hRoots (i : I) : ∃ ψ : V (I := I) → ℂ,
      ψ a = u i ∧ AnalyticAt ℂ ψ a ∧
      (i ∉ B → (∀ᶠ x in 𝓝 a, ψ x ^ 3 = ρ i x) ∧
        ∀ᶠ p : V (I := I) × ℂ in 𝓝 (a, u i), p.2 ^ 3 = ρ i p.1 ↔ p.2 = ψ p.1) := by
    by_cases h : i ∈ B
    · exact ⟨fun _ => u i, rfl, analyticAt_const, fun hn => (hn h).elim⟩
    · obtain ⟨ψ, hψ, hAna, hPow, hLocal⟩ := exists_analyticCubicRoot (hρ i) (hOff i h) (hu.2 i)
      exact ⟨ψ, hψ, hAna, fun _ => ⟨hPow, hLocal⟩⟩
  choose ψ hψ using hRoots
  let encode (p : V (I := I) × V (I := I)) (i : I) : ℂ :=
    if i ∈ B then rootD p.1 * p.2 i else e p.1 i
  let cubic (v : V (I := I)) (i : I) : ℂ := if i ∈ B then v i ^ 3 else v i
  let q := encode (a, u)
  let x (v : V (I := I)) := e.symm (cubic v)
  let decode (v : V (I := I)) : V (I := I) × V (I := I) :=
    (x v, fun i => if i ∈ B then v i / rootD (x v) else ψ i (x v))
  have hRootDa : rootD a ≠ 0 := hrootD.symm ▸ hv
  have hPowerBase (i : I) : (rootD a * u i) ^ 3 = s i a := by
    have hEq : u i ^ 3 = s i a / d a := hu.2 i
    rw [mul_pow, hrootD, hv₀, hEq]
    field_simp [hd₀]
  have hCubicQ : cubic q = e a := by
    funext i
    by_cases hi : i ∈ B
    · simp only [q, cubic, encode, if_pos hi, hPowerBase, he i hi]
    · simp only [q, cubic, encode, if_neg hi]
  have hXQ : x q = a := by
    change e.symm (cubic q) = a
    rw [hCubicQ, e.left_inv ha]
  have hDQ : decode q = (a, u) := by
    apply Prod.ext hXQ
    funext i
    by_cases hi : i ∈ B
    · simp only [decode, hXQ, if_pos hi, q, encode]
      field_simp [hRootDa]
    · simp only [decode, hXQ, if_neg hi, (hψ i).1]
  have hCubCont : Continuous cubic := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ B
    · have h : Continuous (fun v : V (I := I) => v i ^ 3) := (continuous_apply i).pow 3
      simpa only [cubic, if_pos hi] using h
    · simpa only [cubic, if_neg hi] using (continuous_apply i : Continuous (fun a : V (I := I) => a i))
  have hTarget : e a ∈ e.target := e.map_source ha
  have hInv : ContinuousAt e.symm (e a) := e.symm.continuousAt hTarget
  have hCX : ContinuousAt x q := by
    have hC : ContinuousAt e.symm (cubic q) := hCubicQ.symm ▸ hInv
    exact hC.comp hCubCont.continuousAt
  have hXt : Tendsto x (𝓝 q) (𝓝 a) := hXQ ▸ hCX
  have hIn : ∀ᶠ v in 𝓝 q, cubic v ∈ e.target := by
    have h : cubic q ∈ e.target := hCubicQ.symm ▸ hTarget
    exact hCubCont.continuousAt.eventually (e.open_target.eventually_mem h)
  have hPsiCont : ∀ᶠ v in 𝓝 q, ∀ i, ContinuousAt (ψ i) (x v) :=
    eventually_all.mpr (fun i => hXt.eventually (hψ i).2.1.eventually_continuousAt)
  have hDecCont : ∀ᶠ v in 𝓝 q, ContinuousAt decode v := by
    filter_upwards [hIn, hXt.eventually hRootDAna.eventually_continuousAt,
      hXt.eventually hRootDNZ, hPsiCont] with v hv hRoot hnz hP
    have hC : ContinuousAt x v := (e.symm.continuousAt hv).comp hCubCont.continuousAt
    change ContinuousAt (fun v => (x v, fun i => if i ∈ B then v i / rootD (x v) else ψ i (x v))) v
    apply hC.prodMk
    apply continuousAt_pi.mpr
    intro i
    by_cases hi : i ∈ B
    · simp only [if_pos hi]
      exact (continuous_apply i).continuousAt.div (hRoot.comp hC) hnz
    · simp only [if_neg hi]
      exact (hP i).comp hC
  have hFst : Tendsto (Prod.fst : V (I := I) × V (I := I) → V (I := I)) (𝓝 (a, u)) (𝓝 a) :=
    continuous_fst.continuousAt
  have hEncCont : ∀ᶠ p in 𝓝 (a, u), ContinuousAt encode p := by
    filter_upwards [hFst.eventually (e.open_source.eventually_mem ha),
      hFst.eventually hRootDAna.eventually_continuousAt] with p hSrc hRoot
    apply continuousAt_pi.mpr
    intro i
    by_cases hi : i ∈ B
    · simp only [encode, if_pos hi]
      exact (hRoot.comp continuous_fst.continuousAt).mul
        ((continuous_apply i).continuousAt.comp continuous_snd.continuousAt)
    · simp only [encode, if_neg hi]
      have h : ContinuousAt (fun v : V (I := I) => e v i) p.1 :=
        (continuous_apply i).continuousAt.comp (e.continuousAt hSrc)
      exact h.comp (continuous_fst.continuousAt : ContinuousAt Prod.fst p)
  have hOffPow : ∀ᶠ v in 𝓝 q, ∀ i ∉ B, ψ i (x v) ^ 3 = ρ i (x v) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : i ∈ B
    · exact Eventually.of_forall (fun _ h => (h hi).elim)
    · exact (hXt.eventually ((hψ i).2.2 hi).1).mono (fun _ h _ => h)
  refine ⟨q, decode, encode, hDQ, rfl, hDecCont, hEncCont, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [hIn, hXt.eventually hRootDPow, hXt.eventually hRootDNZ, hXt.eventually hdNZ, hOffPow]
      with v hT hRootDE hRootDNe hdNe hψE
    have hEX : e (x v) = cubic v := e.right_inv hT
    refine ⟨⟨hdNe, ?_⟩, ?_⟩
    · intro i
      by_cases hi : i ∈ B
      · change (if i ∈ B then v i / rootD (x v) else ψ i (x v)) ^ 3 = _
        rw [if_pos hi, div_pow, hRootDE]
        have h := congrFun hEX i
        simp only [cubic, if_pos hi, he i hi] at h
        rw [h]
      · simpa only [decode, if_neg hi, ρ] using hψE i hi
    · funext i
      by_cases hi : i ∈ B
      · simp only [decode, encode, if_pos hi]
        field_simp [hRootDNe]
      · have h := congrFun hEX i
        simpa only [encode, decode, cubic, if_neg hi] using h
  · have hActive (p : V (I := I) × V (I := I)) (hRoot : cubicChartSolution d s p)
        (hRootDE : rootD p.1 ^ 3 = d p.1) : cubic (encode p) = e p.1 := by
      funext i
      by_cases hi : i ∈ B
      · simp only [cubic, encode, if_pos hi, mul_pow, hRootDE, hRoot.2 i, he i hi]
        field_simp [hRoot.1]
      · simp only [cubic, encode, if_neg hi]
    have hUnram : ∀ᶠ p in 𝓝 (a, u), ∀ i ∉ B, p.2 i ^ 3 = ρ i p.1 ↔ p.2 i = ψ i p.1 := by
      apply eventually_all.mpr
      intro i
      by_cases hi : i ∈ B
      · exact Eventually.of_forall (fun _ h => (h hi).elim)
      · have hC : ContinuousAt (fun p : V (I := I) × V (I := I) => (p.1, p.2 i)) (a, u) :=
          continuous_fst.continuousAt.prodMk ((continuous_apply i).continuousAt.comp continuous_snd.continuousAt)
        exact (hC.eventually ((hψ i).2.2 hi).2).mono (fun _ h _ => h)
    filter_upwards [hFst.eventually (e.open_source.eventually_mem ha), hFst.eventually hRootDPow,
      hFst.eventually hRootDNZ, hUnram] with p hS hRootDE hRootDNe hψE
    intro hA
    have hX : x (encode p) = p.1 := by
      change e.symm (cubic (encode p)) = p.1
      rw [hActive p hA hRootDE, e.left_inv hS]
    apply Prod.ext hX
    funext i
    by_cases hi : i ∈ B
    · simp only [decode, encode, hX, if_pos hi]
      field_simp [hRootDNe]
    · simp only [decode, if_neg hi, hX]
      exact ((hψE i hi).mp (hA.2 i)).symm
  · exact hIn.mono (fun _ h => e.right_inv h)
  · intro hE
    let P := ContinuousLinearMap.fst ℂ (V (I := I)) (V (I := I))
    let Q := ContinuousLinearMap.snd ℂ (V (I := I)) (V (I := I))
    have hP : AnalyticAt ℂ (Prod.fst : V (I := I) × V (I := I) → V (I := I)) (a, u) := P.analyticAt _
    have hQ : AnalyticAt ℂ (Prod.snd : V (I := I) × V (I := I) → V (I := I)) (a, u) := Q.analyticAt _
    apply AnalyticAt.pi
    intro i
    let L : V (I := I) →L[ℂ] ℂ := ContinuousLinearMap.proj i
    by_cases hi : i ∈ B
    · simp only [encode, if_pos hi]
      change AnalyticAt ℂ (fun r => rootD r.1 * L r.2) (a, u)
      exact (hRootDAna.comp hP).mul ((L.analyticAt u).comp hQ)
    · simp only [encode, if_neg hi]
      change AnalyticAt ℂ (fun r => L (e r.1)) (a, u)
      have hE' : AnalyticAt ℂ (fun r : V (I := I) × V (I := I) => e r.1) (a, u) := hE.comp hP
      exact AnalyticAt.comp (g := fun y => L y) (f := fun r : V (I := I) × V (I := I) => e r.1)
        (x := (a, u)) (L.analyticAt (e a)) hE'
  · intro hE
    have hPow : AnalyticAt ℂ cubic q := by
      apply AnalyticAt.pi
      intro i
      let L : V (I := I) →L[ℂ] ℂ := ContinuousLinearMap.proj i
      by_cases hi : i ∈ B
      · simp only [cubic, if_pos hi]
        change AnalyticAt ℂ (fun v => L v ^ 3) q
        exact (L.analyticAt q).pow 3
      · simp only [cubic, if_neg hi]
        change AnalyticAt ℂ L q
        exact L.analyticAt q
    have hInv : AnalyticAt ℂ e.symm (cubic q) := hCubicQ.symm ▸ hE
    have hX : AnalyticAt ℂ x q := hInv.comp hPow
    have hR : AnalyticAt ℂ rootD (x q) := hXQ.symm ▸ hRootDAna
    have hD : AnalyticAt ℂ (fun v => rootD (x v)) q := hR.comp hX
    change AnalyticAt ℂ (fun v => (x v, fun i => if i ∈ B then v i / rootD (x v) else ψ i (x v))) q
    apply hX.prod
    apply AnalyticAt.pi
    intro i
    by_cases hi : i ∈ B
    · simp only [if_pos hi]
      let L : V (I := I) →L[ℂ] ℂ := ContinuousLinearMap.proj i
      exact (L.analyticAt q).div hD (by rw [hXQ]; exact hRootDa)
    · simp only [if_neg hi]
      have hΨ : AnalyticAt ℂ (ψ i) (x q) := hXQ.symm ▸ (hψ i).2.1
      exact hΨ.comp hX

  · intro m p
    funext i
    by_cases hi : i ∈ B
    · simp [encode, mixedCubicCoordinateScale, hi, mul_left_comm]
    · simp [encode, mixedCubicCoordinateScale, hi]

/-- The local coordinate maps give the analytic mixed cubic projection. -/
theorem cubicChartSolution_has_analyticLocalCoordinateMaps
    (d : V (I := I) → ℂ) (s : I → V (I := I) → ℂ)
    (B : Finset I) (e : OpenPartialHomeomorph (V (I := I)) (V (I := I)))
    (a u : V (I := I)) (ha : a ∈ e.source)
    (hd : AnalyticAt ℂ d a) (hs : ∀ i, AnalyticAt ℂ (s i) a)
    (he : ∀ i ∈ B, ∀ x, e x i = s i x)
    (hu : cubicChartSolution d s (a, u)) (hOff : ∀ i ∉ B, u i ≠ 0) :
    ∃ (q : V (I := I)) (decode : V (I := I) → V (I := I) × V (I := I))
      (encode : V (I := I) × V (I := I) → V (I := I)),
      decode q = (a, u) ∧ encode (a, u) = q ∧
      (∀ᶠ v in 𝓝 q, ContinuousAt decode v) ∧
      (∀ᶠ p in 𝓝 (a, u), ContinuousAt encode p) ∧
      (∀ᶠ v in 𝓝 q, cubicChartSolution d s (decode v) ∧ encode (decode v) = v) ∧
      (∀ᶠ p in 𝓝 (a, u), cubicChartSolution d s p → decode (encode p) = p) ∧
      (∀ᶠ v in 𝓝 q, e (decode v).1 = mixedCubicBaseCoordinates B v) ∧
      (AnalyticAt ℂ e a → AnalyticAt ℂ encode (a, u)) ∧
      (AnalyticAt ℂ e.symm (e a) → AnalyticAt ℂ decode q) := by
  obtain ⟨q, decode, encode, hQ, hP, hD, hE, hL, hR, hProj, hEA, hDA, _⟩ :=
    cubicChartSolution_has_analyticLocalCoordinateMaps_with_diagonalEncoding d s B e a u ha hd hs he hu hOff
  exact ⟨q, decode, encode, hQ, hP, hD, hE, hL, hR, hProj, hEA, hDA⟩

/-- The local solution coordinates expose the mixed cubic base projection. -/
theorem cubicChartSolution_has_continuousLocalCoordinates_with_baseProjection
    (d : V (I := I) → ℂ) (s : I → V (I := I) → ℂ)
    (B : Finset I) (e : OpenPartialHomeomorph (V (I := I)) (V (I := I)))
    (a u : V (I := I)) (ha : a ∈ e.source)
    (hd : AnalyticAt ℂ d a) (hs : ∀ i, AnalyticAt ℂ (s i) a)
    (he : ∀ i ∈ B, ∀ x, e x i = s i x)
    (hu : cubicChartSolution d s (a, u)) (hOff : ∀ i ∉ B, u i ≠ 0) :
    ∃ (q : V (I := I)) (decode : V (I := I) → V (I := I) × V (I := I))
      (encode : V (I := I) × V (I := I) → V (I := I)),
      decode q = (a, u) ∧ encode (a, u) = q ∧
      (∀ᶠ v in 𝓝 q, ContinuousAt decode v) ∧
      (∀ᶠ p in 𝓝 (a, u), ContinuousAt encode p) ∧
      (∀ᶠ v in 𝓝 q, cubicChartSolution d s (decode v) ∧ encode (decode v) = v) ∧
      (∀ᶠ p in 𝓝 (a, u), cubicChartSolution d s p → decode (encode p) = p) ∧
      ∀ᶠ v in 𝓝 q, e (decode v).1 = mixedCubicBaseCoordinates B v := by
  obtain ⟨q, decode, encode, hQ, hP, hD, hE, hL, hR, hProj, _, _⟩ :=
    cubicChartSolution_has_analyticLocalCoordinateMaps d s B e a u ha hd hs he hu hOff
  exact ⟨q, decode, encode, hQ, hP, hD, hE, hL, hR, hProj⟩

/-- The mixed cubic system has mutually inverse local solution coordinates. -/
theorem cubicChartSolution_has_continuousLocalCoordinates
    (d : V (I := I) → ℂ) (s : I → V (I := I) → ℂ)
    (B : Finset I) (e : OpenPartialHomeomorph (V (I := I)) (V (I := I)))
    (a u : V (I := I)) (ha : a ∈ e.source)
    (hd : AnalyticAt ℂ d a) (hs : ∀ i, AnalyticAt ℂ (s i) a)
    (he : ∀ i ∈ B, ∀ x, e x i = s i x)
    (hu : cubicChartSolution d s (a, u)) (hOff : ∀ i ∉ B, u i ≠ 0) :
    ∃ (q : V (I := I)) (decode : V (I := I) → V (I := I) × V (I := I))
      (encode : V (I := I) × V (I := I) → V (I := I)),
      decode q = (a, u) ∧ encode (a, u) = q ∧
      (∀ᶠ v in 𝓝 q, ContinuousAt decode v) ∧
      (∀ᶠ p in 𝓝 (a, u), ContinuousAt encode p) ∧
      (∀ᶠ v in 𝓝 q, cubicChartSolution d s (decode v) ∧ encode (decode v) = v) ∧
      ∀ᶠ p in 𝓝 (a, u), cubicChartSolution d s p → decode (encode p) = p := by
  obtain ⟨q, decode, encode, hQ, hP, hD, hE, hL, hR, _⟩ :=
    cubicChartSolution_has_continuousLocalCoordinates_with_baseProjection d s B e a u ha hd hs he hu hOff
  exact ⟨q, decode, encode, hQ, hP, hD, hE, hL, hR⟩

/-- In particular, the inverse coordinate maps are continuous at
the chosen points. -/
theorem cubicChartSolution_has_localCoordinates
    (d : V (I := I) → ℂ) (s : I → V (I := I) → ℂ)
    (B : Finset I) (e : OpenPartialHomeomorph (V (I := I)) (V (I := I)))
    (a u : V (I := I)) (ha : a ∈ e.source)
    (hd : AnalyticAt ℂ d a) (hs : ∀ i, AnalyticAt ℂ (s i) a)
    (he : ∀ i ∈ B, ∀ x, e x i = s i x)
    (hu : cubicChartSolution d s (a, u)) (hOff : ∀ i ∉ B, u i ≠ 0) :
    ∃ (q : V (I := I)) (decode : V (I := I) → V (I := I) × V (I := I))
      (encode : V (I := I) × V (I := I) → V (I := I)),
      decode q = (a, u) ∧ encode (a, u) = q ∧
      ContinuousAt decode q ∧ ContinuousAt encode (a, u) ∧
      (∀ᶠ v in 𝓝 q, cubicChartSolution d s (decode v) ∧ encode (decode v) = v) ∧
      ∀ᶠ p in 𝓝 (a, u), cubicChartSolution d s p → decode (encode p) = p := by
  obtain ⟨q, decode, encode, hQ, hP, hD, hE, hL, hR⟩ :=
    cubicChartSolution_has_continuousLocalCoordinates d s B e a u ha hd hs he hu hOff
  exact ⟨q, decode, encode, hQ, hP, hD.self_of_nhds, hE.self_of_nhds, hL, hR⟩

end

end Uniruledness.AbelianCover
