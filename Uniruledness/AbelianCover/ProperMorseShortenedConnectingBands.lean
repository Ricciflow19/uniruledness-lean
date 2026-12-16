import Uniruledness.AbelianCover.ProperMorseTransverseConnectingOrbits
import Uniruledness.AbelianCover.MorseCriticalValueLoweringWithSections
import Uniruledness.AbelianCover.PartialDiffeomorphismOfRegularLevels
import Uniruledness.AbelianCover.MorseHessianChangeCoordinates

/-! Shorten the height interval between adjacent proper
Morse critical points while keeping the actual transverse
descending and ascending spheres on a regular section. -/

namespace Uniruledness.AbelianCover

open Filter Function Metric Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {I M : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

private abbrev Model (I : Type) [Fintype I] := 𝓘(ℝ, I → ℝ)
private abbrev R := 𝓘(ℝ, ℝ)

omit [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] in
/-- Adding a constant to a height germ preserves its
Hessian in the centered preferred coordinates. -/
theorem centeredMorseHessian_eq_of_add_constant_germ
    {f g : M → ℝ} {x : M} {a : ℝ} (he : g =ᶠ[𝓝 x] fun y => f y + a) :
    morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x) 0 =
      morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0 := by
  let T := chartAt (I → ℝ) x
  let k (z : I → ℝ) := T.symm (z + T x)
  have hx : x ∈ T.source := mem_chart_source _ _
  have hT := T.continuousOn_symm.continuousAt (T.open_target.mem_nhds (T.map_source hx))
  have hAdd : ContinuousAt (fun z : I → ℝ => z + T x) 0 :=
    continuousAt_id.add continuousAt_const
  have hAddLim : Tendsto (fun z : I → ℝ => z + T x) (𝓝 0) (𝓝 (T x)) := by
    have he : ContinuousAt (fun z : I → ℝ => z + T x) 0 := hAdd
    simpa [ContinuousAt] using he
  have hTendsto : Tendsto k (𝓝 0) (𝓝 x) := by
    have hkLim : Tendsto k (𝓝 0) (𝓝 (T.symm (T x))) := hT.tendsto.comp hAddLim
    rwa [T.left_inv hx] at hkLim
  have hNear : centeredMorseCoordinateFunction (I := I) g x =ᶠ[𝓝 0]
      fun z => centeredMorseCoordinateFunction (I := I) f x z + a := hTendsto.eventually he
  refine (morseHessianMatrix_congr_of_eventuallyEq hNear).trans ?_
  unfold morseHessianMatrix
  rw [show fderiv ℝ (fun z => centeredMorseCoordinateFunction (I := I) f x z + a) =
    fderiv ℝ (centeredMorseCoordinateFunction (I := I) f x) from funext (fun _ => fderiv_add_const a)]

set_option maxHeartbeats 11000000 in
set_option maxRecDepth 1500 in
/-- Adjacent critical heights of a proper Morse function
can be brought arbitrarily close. The transverse level
spheres are carried by a smooth section change along the
same flow, and the critical Hessians are preserved. -/
theorem exists_properMorse_shortened_transverse_connecting_band
    (f : M → ℝ) (hf : ContMDiff (Model I) R ∞ f)
    (hCompact : ∀ l u : ℝ, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {p | mfderiv (Model I) R f p = 0}.Finite)
    (hNondegenerate : ∀ p, mfderiv (Model I) R f p = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f p) 0).det) :
    let Crit := {p : M // mfderiv (Model I) R f p = 0}
    let H (p : Crit) := morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0
    ∃ hH : ∀ p : Crit, (H p).IsSymm,
      let E (p : Crit) := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue (H p) (hH p) i}
      let V (p : Crit) := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue (H p) (hH p) i}
      ∀ (p q : Crit) (b : ℝ), f p.val < b → b < f q.val →
        (∀ x : Crit, f x.val ∉ Ioo (f p.val) (f q.val)) →
        ∀ (m n d : ℕ) (hm : finrank ℝ (V p) = m + 1) (hn : finrank ℝ (E q) = n + 1),
          Fintype.card I = d + 1 → m + n = d →
          let : Fact (finrank ℝ (V p) = m + 1) := ⟨hm⟩
          let : Fact (finrank ℝ (E q) = n + 1) := ⟨hn⟩
          ∃ Φ : M × ℝ → M, ∀ a c : ℝ, f p.val < c → c < a → a < f q.val →
            ∃ (g : M → ℝ) (B : RegularLevelAtlas (I := I) g c d),
              letI := B.chartedSpace
              ∃ (e : sphere (0 : V p) 1 → {y : M // g y = c})
                (j : sphere (0 : E q) 1 → {y : M // g y = c}),
                ContMDiff (Model I) R ∞ g ∧ (∀ l u, IsCompact (g ⁻¹' Icc l u)) ∧
                g p.val = f p.val ∧ g q.val = a ∧
                {x | mfderiv (Model I) R g x = 0} = {x | mfderiv (Model I) R f x = 0} ∧
                (∀ x : Crit, x ≠ q → g x.val = f x.val) ∧
                (∀ x : Crit, morseHessianMatrix (centeredMorseCoordinateFunction (I := I) g x.val) 0 =
                  morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x.val) 0) ∧
                IsClosedEmbedding e ∧ IsClosedEmbedding j ∧
                ContMDiff (𝓡 m) (Model (Fin d)) ∞ e ∧ ContMDiff (𝓡 n) (Model (Fin d)) ∞ j ∧
                (∀ x y, e x = j y → IsTransverseIntersectionAt
                  (D := EuclideanSpace ℝ (Fin m)) (D' := EuclideanSpace ℝ (Fin n))
                  (F := Fin d → ℝ) e j x y) ∧
                (range e ∩ range j).Finite ∧
                range e = {x | Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p.val)} ∧
                range j = {x | Tendsto (fun t => Φ (x.val, t)) atTop (𝓝 q.val)} := by
  dsimp only
  obtain ⟨hH, T, hPairs⟩ := exists_properMorse_transverse_connecting_orbits f hf hCompact hFinite hNondegenerate
  refine ⟨hH, ?_⟩
  intro p q b hpb hbq hAdj m n d hm hn hd hDim
  let V := EuclideanSpace ℝ {i : I // ¬ morseNegativeEigenvalue
    (morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f p.val) 0) (hH p) i}
  let E := EuclideanSpace ℝ {i : I // morseNegativeEigenvalue
    (morseTaylorMatrix (centeredMorseCoordinateFunction (I := I) f q.val) 0) (hH q) i}
  let : Fact (finrank ℝ V = m + 1) := ⟨hm⟩
  let : Fact (finrank ℝ E = n + 1) := ⟨hn⟩
  obtain ⟨A, W, Φ, e, j, hW, hΦ, hZero, hFlow, hAdd, hNonneg, hPos, _, hTrans,
    hFin, hCharts, he, heEmb, hj, hjEmb, heRange, hjRange, _⟩ :=
    hPairs p q b hpb hbq hAdj m n d hm hn hd hDim
  refine ⟨Φ, ?_⟩
  intro a c hpc hca haq
  obtain ⟨U, hU, hqU, hUS, h₀, hT, hTi, hHeight, hMatch⟩ := hCharts q
  obtain ⟨g, S, hg, hCompactG, hValue, _, _, hCrit, hGerm, _, hSrc, hTgt, hS, hSi, hSF, _⟩ :=
    exists_lower_morse_critical_value_with_transverse_sections f hf W hW Φ hΦ hZero hFlow hAdd
      hNonneg hCompact (hpc.trans hca) haq ⟨hpb, hbq⟩ ⟨hpc, hca⟩ hPos (T q)
      hT hTi h₀ hHeight hU hqU hUS hMatch
  have hOther (x : {p | mfderiv (Model I) R f p = 0}) (hx : x ≠ q) : g x.val = f x.val :=
    ((hGerm x.val x.property).2 (fun heq => hx (Subtype.ext heq))).eq_of_nhds
  have hReg (x : M) (hx : g x = c) : mfderiv (Model I) R g x ≠ 0 := by
    intro h
    have he : x ∈ {y | mfderiv (Model I) R f y = 0} := hCrit ▸ h
    let y : {p | mfderiv (Model I) R f p = 0} := ⟨x, he⟩
    by_cases hY : y = q
    · have hEq := congrArg Subtype.val hY
      exact hca.ne (hx.symm.trans ((congrArg g hEq).trans hValue))
    · have hEq : f x = c := (hOther y hY).symm.trans hx
      exact hAdj y (hEq.symm ▸ ⟨hpc, hca.trans haq⟩)
  obtain ⟨B⟩ := exists_regularLevelAtlas g c d hd hg hReg
  let := A.chartedSpace
  let := B.chartedSpace
  have hSEq (y : M) (hy : y ∈ S.source) : f y = b ↔ g (S y) = c := by
    constructor <;> intro h <;> linarith [(hSF y hy).1]
  let J := A.restrictPartialDiffeomorph B S hSrc hTgt hS hSi hSEq
  have hJInj : Injective (J : {y : M // f y = b} → {y : M // g y = c}) := J.injective
  have hOrbit (x : {y : M // f y = b}) : ∃ t, (J x).val = Φ (x.val, t) :=
    (hSF x.val (hSrc x.property)).2
  have hBoth (x : {y : M // f y = b}) (z : M) :
      (Tendsto (fun t => Φ ((J x).val, t)) atBot (𝓝 z) ↔
        Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 z)) ∧
      (Tendsto (fun t => Φ ((J x).val, t)) atTop (𝓝 z) ↔
        Tendsto (fun t => Φ (x.val, t)) atTop (𝓝 z)) := by
    obtain ⟨t, ht⟩ := hOrbit x
    rw [ht]
    exact ⟨tendsto_atBot_orbit_time_shift_iff Φ hZero hAdd x.val z t,
      tendsto_atTop_orbit_time_shift_iff Φ hZero hAdd x.val z t⟩
  have hPNe : p ≠ q := fun heq => (hpb.trans hbq).ne (congrArg (fun x => f x.val) heq)
  refine ⟨g, B, J ∘ e, J ∘ j, hg, hCompactG, hOther p hPNe, hValue, hCrit, hOther, ?_,
    J.toHomeomorph.isClosedEmbedding.comp heEmb, J.toHomeomorph.isClosedEmbedding.comp hjEmb,
    J.contMDiff.comp he, J.contMDiff.comp hj, ?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨k, hk⟩ := (hGerm x.val x.property).1
    exact centeredMorseHessian_eq_of_add_constant_germ hk
  · intro x y h
    exact (hTrans x y (J.injective h)).comp_diffeomorph J
  · rw [range_comp, range_comp, ← Set.image_inter hJInj]
    exact hFin.image J
  · ext x
    let x₀ := J.symm x
    have hInv : J x₀ = x := J.apply_symm_apply _
    rw [range_comp, ← hInv, hJInj.mem_set_image, heRange]
    exact (hBoth x₀ p.val).1.symm
  · ext x
    let x₀ := J.symm x
    have hInv : J x₀ = x := J.apply_symm_apply _
    rw [range_comp, ← hInv, hJInj.mem_set_image, hjRange]
    exact (hBoth x₀ q.val).2.symm

end

end Uniruledness.AbelianCover
