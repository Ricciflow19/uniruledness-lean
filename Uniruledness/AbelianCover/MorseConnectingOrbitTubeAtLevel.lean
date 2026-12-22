import Uniruledness.AbelianCover.TransverseConnectingOrbitTube
import Uniruledness.AbelianCover.GradientFlowAgreementOnHeightIntervals

/-! A regular tube around a transverse connecting orbit
describes the actual asymptotic conditions by coordinate
planes. -/

namespace Uniruledness.AbelianCover

open Bundle Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {I M D D' P Q : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold 𝓘(ℝ, I → ℝ) ∞ M] [T2Space M]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup D'] [NormedSpace ℝ D'] [FiniteDimensional ℝ D']
  [TopologicalSpace P] [ChartedSpace D P] [TopologicalSpace Q] [ChartedSpace D' Q]

private abbrev Model (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := Model ℝ

set_option maxHeartbeats 6200000 in
/-- Coordinates along the regular segment of a transverse
connecting orbit. The backward and forward limit conditions
are the two coordinate planes, with intersection the central
line of the tube. -/
theorem exists_morse_connecting_orbit_tube_at_level
    (f : M → ℝ) (hf : ContMDiff (Model (I → ℝ)) R ∞ f)
    (W : ∀ x : M, TangentSpace (Model (I → ℝ)) x)
    (hW : ContMDiff (Model (I → ℝ)) ((Model (I → ℝ)).prod (Model (I → ℝ))) ∞
      (fun x => TotalSpace.mk' (I → ℝ) x (W x)))
    (Φ : M × ℝ → M) (hΦ : ContMDiff ((Model (I → ℝ)).prod R) (Model (I → ℝ)) ∞ Φ)
    (hZero : ∀ x, Φ (x, 0) = x)
    (hFlow : ∀ x, IsMIntegralCurve (I := Model (I → ℝ)) (fun t => Φ (x, t)) W)
    (hAdd : ∀ x s t, Φ (x, s + t) = Φ (Φ (x, s), t))
    (hNonneg : ∀ x, (0 : ℝ) ≤ mfderiv (Model (I → ℝ)) R f x (W x))
    {l u b : ℝ} (hK : IsCompact (f ⁻¹' Icc l u))
    (hPos : ∀ x, f x ∈ Icc l u → (0 : ℝ) < mfderiv (Model (I → ℝ)) R f x (W x))
    (hb : b ∈ Ioo l u) {d : ℕ} (B : RegularLevelAtlas (I := I) f b d)
    (hDim : finrank ℝ D + finrank ℝ D' = d) (p q : M) :
    let N := {x : M // f x = b}
    letI := B.chartedSpace
    ∀ (e : P → N) (j : Q → N),
      ContMDiff (Model D) (Model (Fin d → ℝ)) ∞ e →
      ContMDiff (Model D') (Model (Fin d → ℝ)) ∞ j →
      IsClosedEmbedding e → IsClosedEmbedding j →
      (range e = {x : N | Tendsto (fun t => Φ (x.val, t)) atBot (𝓝 p)}) →
      (range j = {x : N | Tendsto (fun t => Φ (x.val, t)) atTop (𝓝 q)}) →
      ∀ (x : P) (y : Q), e x = j y →
        IsTransverseIntersectionAt (D := D) (D' := D') (F := Fin d → ℝ) e j x y →
        ∃ (a : D) (c : D') (A : Set (D × D')) (T : OpenPartialHomeomorph ((D × D') × ℝ) M)
          (σ : (D × D') × ℝ → ℝ),
          IsOpen A ∧ (a, c) ∈ A ∧ T.source = A ×ˢ Ioo l u ∧
          ContMDiffOn ((Model (D × D')).prod R) (Model (I → ℝ)) ∞ T T.source ∧
          ContMDiffOn (Model (I → ℝ)) ((Model (D × D')).prod R) ∞ T.symm T.target ∧
          T ((a, c), b) = (e x).val ∧
          (∀ z ∈ T.source, f (T z) = z.2 ∧
            (Tendsto (fun t => Φ (T z, t)) atBot (𝓝 p) ↔ z.1.2 = c) ∧
            (Tendsto (fun t => Φ (T z, t)) atTop (𝓝 q) ↔ z.1.1 = a)) ∧
          ∀ z ∈ A, ∀ s t, s ∈ Ioo l u → t ∈ Ioo l u →
            Φ (T (z, s), σ (z, t) - σ (z, s)) = T (z, t) := by
  dsimp only
  let := B.chartedSpace
  intro e j he hj heEmb hjEmb heLimit hjLimit x y hMeet hTrans
  let : Nonempty {z : M // f z = b} := ⟨e x⟩
  obtain ⟨C, τ, hCS, hCT, hC, hCi, _, hCΦ, hHeight, _, hBase⟩ :=
    exists_regularBand_orbitChart f hf W hW Φ hΦ hZero hFlow hAdd hNonneg hK hPos hb B
  have hDims : finrank ℝ D + finrank ℝ D' = finrank ℝ (Fin d → ℝ) :=
    hDim.trans (Module.finrank_fin_fun (R := ℝ) (n := d)).symm
  obtain ⟨a, c, A, T, σ, hA, hAC, hTS, hT, hTi, hTB, hTLevel, hTFlow⟩ :=
    exists_transverse_connecting_orbit_tube f Subtype.val Φ hAdd C hC hCi hCS hHeight hBase
      (fun z => τ (z.1.val, z.2)) (fun z _ => hCΦ z) e j he hj heEmb hjEmb hDims hMeet hTrans
  refine ⟨a, c, A, T, σ, hA, hAC, hTS, hT, hTi, hTB, ?_, hTFlow⟩
  intro z hz
  obtain ⟨hF, hLower, hUpper⟩ := hTLevel z hz
  have hInterval : z.2 ∈ Ioo l u := (show z ∈ A ×ˢ Ioo l u from hTS ▸ hz).2
  have hIn : T z ∈ C.target := by
    rw [hCT]
    change f (T z) ∈ Ioo l u
    rwa [hF]
  let w := C.symm (T z)
  have hWsrc : w ∈ C.source := C.map_target hIn
  have hCW : C w = T z := C.right_inv hIn
  have hWr : w.2 ∈ Ioo l u := (show w ∈ univ ×ˢ Ioo l u from hCS ▸ hWsrc).2
  have hImage (S : Set {x : M // f x = b}) : T z ∈ C '' (S ×ˢ Ioo l u) ↔ w.1 ∈ S := by
    constructor
    · rintro ⟨w', hw', hEq⟩
      have hw'S : w' ∈ C.source := hCS.symm ▸ ⟨mem_univ _, hw'.2⟩
      have h : w'.1 = w.1 := congrArg Prod.fst (C.injOn hw'S hWsrc (hEq.trans hCW.symm))
      exact h ▸ hw'.1
    · intro hw
      exact ⟨w, ⟨hw, hWr⟩, hCW⟩
  have hΦW : T z = Φ (w.1.val, τ (w.1.val, w.2)) := hCW.symm.trans (hCΦ w)
  refine ⟨hF, ?_, ?_⟩
  · rw [hΦW, tendsto_atBot_orbit_time_shift_iff Φ hZero hAdd]
    have hE : w.1 ∈ range e ↔ Tendsto (fun t => Φ (w.1.val, t)) atBot (𝓝 p) := by
      rw [heLimit]
      rfl
    exact (hE.symm.trans (hImage _).symm).trans hLower
  · rw [hΦW, tendsto_atTop_orbit_time_shift_iff Φ hZero hAdd]
    have hJ : w.1 ∈ range j ↔ Tendsto (fun t => Φ (w.1.val, t)) atTop (𝓝 q) := by
      rw [hjLimit]
      rfl
    exact (hJ.symm.trans (hImage _).symm).trans hUpper

end

end Uniruledness.AbelianCover
