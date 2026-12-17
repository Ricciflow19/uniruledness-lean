import Uniruledness.AbelianCover.TorpedoProductCollar
import Uniruledness.AbelianCover.TorpedoProductPositiveScalarCurvature

/-! An overlap with a compact positive-scalar-curvature cap. -/

namespace Uniruledness.AbelianCover

open Filter Matrix Metric Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private abbrev V (I : Type*) := I → ℝ
private abbrev Radial := PUnit.{1}
private abbrev Slice := V (I ⊕ J)
private abbrev Collar := V (Radial ⊕ (I ⊕ J))
private abbrev PoleOrthogonal (v : E) := (ℝ ∙ v)ᗮ

omit [DecidableEq K] in
private theorem norm_le_one_of_dotProduct_self_eq_one (ξ : V K) (hξ : ξ ⬝ᵥ ξ = 1) :
    ‖ξ‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  have hSum : (∑ k, ξ k ^ 2) = 1 := by simpa only [dotProduct, sq] using hξ
  have hSq : ξ i ^ 2 ≤ 1 :=
    (Finset.single_le_sum (f := fun k => ξ k ^ 2) (fun k _ => sq_nonneg (ξ k)) (Finset.mem_univ i)).trans_eq hSum
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

omit [Fintype I] [Fintype J] [Fintype K] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem torpedoProductCollarMap_second (A : E →L[ℝ] V K) (v : E)
    (e : V I →L[ℝ] PoleOrthogonal v) (ρ d t : ℝ) (z : Slice (I := I) (J := J)) :
    secondCoordinateProjection (torpedoProductCollarMap A v e ρ d (collarCoordinatePoint t z)) =
      secondCoordinateProjection z := rfl

omit [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J] [DecidableEq K] in
theorem torpedoProductCollarMap_mem_bounded_normal (A : E →L[ℝ] V K)
    (hA : ∀ u w, A u ⬝ᵥ A w = ⟪u, w⟫_ℝ) {v : E} (hv : ‖v‖ = 1)
    (e : V I →L[ℝ] PoleOrthogonal v) (ρ d t : ℝ) (z : Slice (I := I) (J := J))
    (ht : t / ρ + d ≤ 2) :
    firstCoordinateProjection (torpedoProductCollarMap A v e ρ d (collarCoordinatePoint t z)) ∈
      closedBall 0 (Real.exp 2) := by
  let ξ₀ := scaledStereographicEmbedding v (e (firstCoordinateProjection z))
  let ξ := A ξ₀
  have hξ : ξ ⬝ᵥ ξ = 1 := by
    rw [show ξ = A ξ₀ from rfl, hA, real_inner_self_eq_norm_sq, scaledStereographicEmbedding_norm hv, one_pow]
  change Real.exp (t / ρ + d) • ξ ∈ closedBall 0 (Real.exp 2)
  rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ Real.exp (t / ρ + d) * 1 :=
      mul_le_mul_of_nonneg_left (norm_le_one_of_dotProduct_self_eq_one ξ hξ) (Real.exp_pos _).le
    _ ≤ _ := by simpa only [mul_one] using Real.exp_le_exp.mpr ht

set_option maxHeartbeats 1000000 in
/-- One cap scale threshold suffices on the full radius-exp(2) cap
over a compact part of the base. A collar overlap of width ρ lands in
the fixed logarithmic annulus (1, 2), independently of the location
of the straightened end. -/
theorem exists_positiveTorpedoProductCollar_overlap
    (A : E →L[ℝ] V K) (hA : ∀ u w, A u ⬝ᵥ A w = ⟪u, w⟫_ℝ) {v : E} (hv : ‖v‖ = 1)
    (e : V I →L[ℝ] PoleOrthogonal v) (he : ∀ x y, ⟪e x, e y⟫_ℝ = x ⬝ᵥ y)
    (b : V J → Matrix J J ℝ) (hK : 3 ≤ Fintype.card K)
    (hCard : Fintype.card (Radial ⊕ (I ⊕ J)) = Fintype.card (K ⊕ J))
    {L : Set (V J)} (hL : IsCompact L) (hbPD : ∀ y ∈ L, (b y).PosDef)
    (hbSmooth : ∀ y ∈ L, ∀ i j, ContDiffAt ℝ ∞ (fun z => b z i j) y) :
    ∃ C c₀ : ℝ, 0 < C ∧ 0 < c₀ ∧ ∀ (ρ T : ℝ), 0 < ρ → ρ ^ 2 / C ≤ c₀ →
      let g := productCoordinateMetric (fun x : V K => (ρ ^ 2 / C) • torpedoConformalMetric x) b
      let F := torpedoProductCollarMap A v e ρ (2 + T / ρ)
      (∀ z : V (K ⊕ J), firstCoordinateProjection z ∈ closedBall 0 (Real.exp 2) → secondCoordinateProjection z ∈ L →
        positiveSmoothCoordinateMetricAt g z) ∧
      ∀ s ∈ Ioo (-T - ρ) (-T), ∀ z : Slice (I := I) (J := J), secondCoordinateProjection z ∈ L →
        let q := collarCoordinatePoint s z
        positiveSmoothCoordinateMetricAt g (F q) ∧
        (∃ D : Collar (I := I) (J := J) ≃L[ℝ] V (K ⊕ J),
          HasFDerivAt F (D : Collar (I := I) (J := J) →L[ℝ] V (K ⊕ J)) q) ∧
        coordinateMetricPullback g F =ᶠ[𝓝 q] collarCoordinateMetric (fun _ =>
          productCoordinateMetric (fun x => ρ ^ 2 • conformalCoordinateMetric roundStereographicScale x) b) := by
  obtain ⟨C, hC, hEq⟩ := exists_torpedoProductCollar_pullback (J := J) A hA hv e he
  obtain ⟨c₀, hc₀, hPos⟩ := torpedoProductMetric_exists_small_scale_positive (I := K)
    b hK (isCompact_closedBall (0 : V K) (Real.exp 2)) hL hbPD hbSmooth
  refine ⟨C, c₀, hC, hc₀, ?_⟩
  intro ρ T hρ hSmall
  let d := 2 + T / ρ
  let g := productCoordinateMetric (fun x : V K => (ρ ^ 2 / C) • torpedoConformalMetric x) b
  let F := torpedoProductCollarMap A v e ρ d (J := J)
  have hPSC := hPos (ρ ^ 2 / C) (div_pos (sq_pos_of_pos hρ) hC) hSmall
  refine ⟨hPSC, ?_⟩
  intro s hs z hz
  let q := collarCoordinatePoint s z
  have hsUpper : s / ρ + d ≤ 2 := by
    have h := div_le_div_of_nonneg_right hs.2.le hρ.le
    dsimp [d]
    rw [neg_div] at h
    linarith
  have hsLower : 0 < s / ρ + d := by
    have h := div_lt_div_of_pos_right hs.1 hρ
    rw [sub_div, neg_div, div_self hρ.ne'] at h
    dsimp [d]
    linarith
  have hSym := hbPD (secondCoordinateProjection z) hz
  have hTime : 0 < (collarCoordinateComponents q).1 / ρ + d := hsLower
  have hInner := hEq b ρ d hρ q hTime
  refine ⟨hPSC (F q) (torpedoProductCollarMap_mem_bounded_normal A hA hv e ρ d s z hsUpper)
      (by
        change secondCoordinateProjection (torpedoProductCollarMap A v e ρ d (collarCoordinatePoint s z)) ∈ L
        rwa [torpedoProductCollarMap_second]),
    torpedoProductCollar_hasFDerivAt_equiv A hv e b ρ d C hρ hCard q hSym hInner, ?_⟩
  have hCont : Continuous (fun p : Collar (I := I) (J := J) => (collarCoordinateComponents p).1 / ρ + d) :=
    ((continuous_fst.comp (collarCoordinateComponents (I := I ⊕ J)).continuous).div_const ρ).add continuous_const
  have hMem : (collarCoordinateComponents q).1 / ρ + d ∈ Ioi (0 : ℝ) := hTime
  exact (hCont.continuousAt.eventually (isOpen_Ioi.eventually_mem hMem)).mono fun p hp => hEq b ρ d hρ p hp

end

end Uniruledness.AbelianCover
