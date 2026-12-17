import Uniruledness.AbelianCover.ConnectingOrbitParameterCharts
import Uniruledness.AbelianCover.ExtendedConnectingOrbitHeight
import Uniruledness.AbelianCover.LongitudinalMorseCoordinate

/-! Put the narrow orbit chart and the wider upper Morse chart
in the same longitudinal and transverse coordinates. -/

namespace Uniruledness.AbelianCover

open Filter Function Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)

variable {E V E' V' D M : Type}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace M] [ChartedSpace D M]

set_option maxHeartbeats 9400000 in
/-- A quadratic box at the upper point and the connecting-orbit chart
have identical terminal germs after changing the transverse coordinates. -/
theorem exists_reparametrized_terminal_morse_disk_charts
    (f : M → ℝ) {p q : M} (hpq : f p < f q)
    (P : OpenPartialHomeomorph (ℝ × (E × V)) M)
    (hP : ContMDiffOn (J (ℝ × (E × V))) (J D) ∞ P P.source)
    (hPi : ContMDiffOn (J D) (J (ℝ × (E × V))) ∞ P.symm P.target)
    (c : OpenPartialHomeomorph M (E' × V')) (w : E') (hw : ‖w‖ = 1)
    (L : (ℝ × (E × V)) ≃L[ℝ] (E' × V'))
    (hAxis : ∀ t, L (t, 0) = (t • w, 0))
    (hL : ∀ t z, quadraticMorseFunction (L (t, z)) = -t ^ 2 + quadraticMorseFunction z)
    (hPGerm : (P : ℝ × (E × V) → M) =ᶠ[𝓝 ((1 : ℝ), 0)]
      fun z => c.symm (L (connectingOrbitTerminalRadius (f p) (f q) z.1, z.2)))
    (Q : OpenPartialHomeomorph (ℝ × (OrthogonalTo w × V')) M)
    (hQ : ContMDiffOn (J (ℝ × (OrthogonalTo w × V'))) (J D) ∞ Q Q.source)
    (hQi : ContMDiffOn (J D) (J (ℝ × (OrthogonalTo w × V'))) ∞ Q.symm Q.target)
    (hQGerm : (Q : ℝ × (OrthogonalTo w × V') → M) =ᶠ[𝓝 0]
      fun z => c.symm (negativeMorseAxisLinearEquiv w hw z))
    (hQHeight : ∀ z ∈ Q.source, f (Q z) = f q - z.1 ^ 2 + quadraticMorseFunction z.2) :
    let H := extendedConnectingOrbitHeight (f p) (f q) 1
    (∀ z ∈ P.source, f (P z) = H z.1 + quadraticMorseFunction z.2) →
    ∃ P' Q' : OpenPartialHomeomorph (ℝ × (OrthogonalTo w × V')) M,
      ContMDiffOn (J (ℝ × (OrthogonalTo w × V'))) (J D) ∞ P' P'.source ∧
      ContMDiffOn (J D) (J (ℝ × (OrthogonalTo w × V'))) ∞ P'.symm P'.target ∧
      ContMDiffOn (J (ℝ × (OrthogonalTo w × V'))) (J D) ∞ Q' Q'.source ∧
      ContMDiffOn (J D) (J (ℝ × (OrthogonalTo w × V'))) ∞ Q'.symm Q'.target ∧
      (∀ t : ℝ, ((t, (0 : OrthogonalTo w × V')) ∈ P'.source ↔ (t, 0) ∈ P.source) ∧
        P' (t, 0) = P (t, 0)) ∧
      (∀ z : OrthogonalTo w × V', ((1, z) ∈ Q'.source ↔ (0, z) ∈ Q.source) ∧ Q' (1, z) = Q (0, z)) ∧
      (∀ z ∈ P'.source, f (P' z) = H z.1 + quadraticMorseFunction z.2) ∧
      (∀ z ∈ Q'.source, f (Q' z) = H z.1 + quadraticMorseFunction z.2) ∧
      (P' : ℝ × (OrthogonalTo w × V') → M) =ᶠ[𝓝 ((1 : ℝ), 0)] Q' := by
  dsimp only
  intro hPHeight
  let H := extendedConnectingOrbitHeight (f p) (f q) 1
  let S := negativeMorseAxisLinearEquiv (V := V') w hw
  let A := L.trans S.symm
  obtain ⟨hAF, hAQ, hAA⟩ := negative_morse_axis_coordinate_change w hw L hAxis hL
  let D₀ := A.symm.toHomeomorph.toOpenPartialHomeomorph
  let P' := D₀.trans P
  have hAS (t : ℝ) (z : E × V) : S (A (t, z)) = L (t, z) := S.apply_symm_apply _
  have hA₁ (z : ℝ × (OrthogonalTo w × V')) : (A.symm z).1 = z.1 := by
    have he := (hAF (A.symm z).1 (A.symm z).2).1
    rw [Prod.mk.eta, A.apply_symm_apply] at he
    exact he.symm
  have hA₂ (z : ℝ × (OrthogonalTo w × V')) :
      quadraticMorseFunction (A.symm z).2 = quadraticMorseFunction z.2 := by
    have he := hAQ (A.symm z).1 (A.symm z).2
    rw [Prod.mk.eta, A.apply_symm_apply] at he
    exact he.symm
  have hAiAxis (t : ℝ) : A.symm (t, 0) = (t, 0) := by rw [← hAA t, A.symm_apply_apply]
  have hP's : ContMDiffOn (J (ℝ × (OrthogonalTo w × V'))) (J D) ∞ P' P'.source :=
    hP.comp A.symm.contDiff.contMDiff.contMDiffOn (fun _ hz => hz.2)
  have hP'i : ContMDiffOn (J D) (J (ℝ × (OrthogonalTo w × V'))) ∞ P'.symm P'.target :=
    A.contDiff.contMDiff.comp_contMDiffOn (hPi.mono inter_subset_left)
  obtain ⟨_, B, _, hB₁, _, hBEq, _, _, hBs, hBi⟩ := exists_connectingOrbit_radial_parameter_charts hpq
  let D₁ := B.prod (OpenPartialHomeomorph.refl (OrthogonalTo w × V'))
  let Q₀ := D₁.trans Q
  let Q' := Q₀.restrOpen (Ioo (-1 : ℝ) 2 ×ˢ univ) (isOpen_Ioo.prod isOpen_univ)
  have hD₁ : ContDiffOn ℝ ∞ D₁ D₁.source := hBs.prodMap contDiffOn_id
  have hD₁i : ContDiffOn ℝ ∞ D₁.symm D₁.target := hBi.prodMap contDiffOn_id
  have hQ₀s : ContMDiffOn (J (ℝ × (OrthogonalTo w × V'))) (J D) ∞ Q₀ Q₀.source :=
    hQ.comp (hD₁.contMDiffOn.mono inter_subset_left) (fun _ hz => hz.2)
  have hQ₀i : ContMDiffOn (J D) (J (ℝ × (OrthogonalTo w × V'))) ∞ Q₀.symm Q₀.target :=
    hD₁i.contMDiffOn.comp (hQi.mono inter_subset_left) (fun _ hz => hz.2)
  have hBzero : B 1 = 0 := (congrFun hBEq 1).trans (connectingOrbitTerminalRadius_one _ _)
  refine ⟨P', Q', hP's, hP'i, hQ₀s.mono inter_subset_left, hQ₀i.mono inter_subset_left, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    change (((t, (0 : OrthogonalTo w × V')) ∈ D₀.source ∧ A.symm (t, 0) ∈ P.source) ↔ _) ∧
      P (A.symm (t, 0)) = P (t, 0)
    simp [D₀, hAiAxis]
  · intro z
    have hD : (1, z) ∈ D₁.source := ⟨hB₁, mem_univ _⟩
    have he : D₁ (1, z) = (0, z) := Prod.ext hBzero rfl
    have hOne : (1, z) ∈ Ioo (-1 : ℝ) 2 ×ˢ (univ : Set (OrthogonalTo w × V')) :=
      ⟨by norm_num, mem_univ _⟩
    change (((1, z) ∈ D₁.source ∧ D₁ (1, z) ∈ Q.source) ∧
      (1, z) ∈ Ioo (-1 : ℝ) 2 ×ˢ univ ↔ _) ∧ Q (D₁ (1, z)) = Q (0, z)
    simp [hD, he, hOne]
  · intro z hz
    have hAP : A.symm z ∈ P.source := hz.2
    change f (P (A.symm z)) = H z.1 + quadraticMorseFunction z.2
    rw [hPHeight _ hAP, hA₁, hA₂]
  · intro z hz
    have hDQ : D₁ z ∈ Q.source := hz.1.2
    have hzI : z.1 ∈ Ioo (-1 : ℝ) 2 := hz.2.1
    have he : D₁ z = (B z.1, z.2) := rfl
    change f (Q (D₁ z)) = H z.1 + quadraticMorseFunction z.2
    rw [hQHeight _ hDQ, he, hBEq]
    change f q - connectingOrbitTerminalRadius (f p) (f q) z.1 ^ 2 + quadraticMorseFunction z.2 =
      H z.1 + quadraticMorseFunction z.2
    rw [show H z.1 = connectingOrbitCompactHeight (f p) (f q) z.1 from
      extendedConnectingOrbitHeight_eq_compact (by simpa only [one_add_one_eq_two] using Ioo_subset_Icc_self hzI),
      connectingOrbitCompactHeight_terminal hpq.le]
  · let z₀ : ℝ × (OrthogonalTo w × V') := (1, 0)
    let label (t : ℝ) := connectingOrbitTerminalRadius (f p) (f q) t
    have hACont : Tendsto A.symm (𝓝 z₀) (𝓝 ((1 : ℝ), 0)) := by
      have h := (A.symm.continuous.continuousAt (x := z₀)).tendsto
      rwa [show A.symm z₀ = (1, 0) from hAiAxis 1] at h
    have hDC : Tendsto D₁ (𝓝 z₀) (𝓝 0) := by
      have hD : z₀ ∈ D₁.source := ⟨hB₁, mem_univ _⟩
      have h := (D₁.continuousAt hD).tendsto
      rwa [show D₁ z₀ = 0 from Prod.ext hBzero rfl] at h
    filter_upwards [hACont.eventually hPGerm, hDC.eventually hQGerm] with z hp hq
    change P (A.symm z) = Q (D₁ z)
    have hComm : A (label (A.symm z).1, (A.symm z).2) = D₁ z := by
      apply Prod.ext
      · change (A (label (A.symm z).1, (A.symm z).2)).1 = B z.1
        rw [(hAF _ _).1, hA₁, hBEq]
      · change (A (label (A.symm z).1, (A.symm z).2)).2 = z.2
        rw [(hAF _ _).2, ← (hAF (A.symm z).1 (A.symm z).2).2, Prod.mk.eta, A.apply_symm_apply]
    have he : L (label (A.symm z).1, (A.symm z).2) = S (D₁ z) :=
      (hAS _ _).symm.trans (congrArg S hComm)
    exact hp.trans ((congrArg c.symm he).trans hq.symm)

end

end Uniruledness.AbelianCover
