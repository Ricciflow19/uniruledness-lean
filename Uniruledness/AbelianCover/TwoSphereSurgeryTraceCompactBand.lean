import Uniruledness.AbelianCover.TwoSphereSurgeryTraceOpenGluing
import Uniruledness.AbelianCover.CompactHeightBandInOpenGluing

/-! The open surgery trace has compact closed bands at all heights
strictly inside its defining interval. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev HandleModel := Euc 3 × Euc 4

variable {M : Type} [TopologicalSpace M] [CompactSpace M]

private theorem isCompact_twoSphereTraceHandleCore {l u B R : ℝ}
    (hR : 0 < R) (hRB : R < B)
    {lo hi : ℝ} (hlo : l < lo) (hhi : hi < u) :
    let Y := twoSphereSurgeryTraceHandle l u B
    IsCompact {y : Y | quadraticMorseFunction y.val ∈ Icc lo hi ∧ quadraticMorseSquaredRadius y.val ≤ R} := by
  intro Y
  let K := {z : HandleModel | quadraticMorseFunction z ∈ Icc lo hi ∧ quadraticMorseSquaredRadius z ≤ R}
  have hf : Continuous (quadraticMorseFunction : HandleModel → ℝ) :=
    (continuous_snd.norm.pow 2).sub (continuous_fst.norm.pow 2)
  have hs : Continuous (quadraticMorseSquaredRadius : HandleModel → ℝ) :=
    (continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)
  have hClosed : IsClosed K := (isClosed_Icc.preimage hf).inter (isClosed_le hs continuous_const)
  have hBound : K ⊆ closedBall (0 : HandleModel) (Real.sqrt R) := by
    intro x hx
    have hR' : ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 ≤ R := hx.2
    apply mem_closedBall_zero_iff.mpr
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · exact (Real.le_sqrt (norm_nonneg _) hR.le).mpr (by linarith [sq_nonneg ‖x.2‖])
    · exact (Real.le_sqrt (norm_nonneg _) hR.le).mpr (by linarith [sq_nonneg ‖x.1‖])
  let : CompactSpace K := isCompact_iff_compactSpace.mp
    ((isCompact_closedBall (0 : HandleModel) (Real.sqrt R)).of_isClosed_subset hClosed hBound)
  let j (x : K) : Y := ⟨x.val,
    ⟨hlo.trans_le x.property.1.1, x.property.1.2.trans_lt hhi⟩, x.property.2.trans_lt hRB⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  have hIm : range j =
      {y : Y | quadraticMorseFunction y.val ∈ Icc lo hi ∧ quadraticMorseSquaredRadius y.val ≤ R} := by
    ext y
    exact ⟨fun ⟨x, hx⟩ => hx ▸ x.property, fun hy => ⟨⟨y.val, hy⟩, rfl⟩⟩
  rw [← hIm]
  exact isCompact_range hj

private theorem isCompact_twoSphereTraceOutsideCore {l u a c τ : ℝ} (ha : 0 < a) (hac : a < c)
    {lo hi : ℝ} (hlo : l < lo) (hhi : hi < u)
    (ρ : M → ℝ) (hρ : Continuous ρ) :
    let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
    let X := circleSurgeryTraceOutside U l u
    IsCompact {x : X | x.val.1 ∈ Icc lo hi ∧ τ + 2 * c ^ 2 ≤ τ + 2 * ρ x.val.2.val ^ 2} := by
  intro U X
  let K := Icc lo hi ×ˢ {x : M | c ≤ ρ x}
  have hK : IsCompact K := isCompact_Icc.prod (isClosed_le continuous_const hρ).isCompact
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let j (x : K) : X :=
    ⟨(x.val.1, ⟨x.val.2, hac.trans_le x.property.2⟩),
      ⟨hlo.trans_le x.property.1.1, x.property.1.2.trans_lt hhi⟩, mem_univ _⟩
  have hj : Continuous j :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)).subtype_mk _
  have h₁ (x : X) : c ≤ ρ x.val.2.val ↔ τ + 2 * c ^ 2 ≤ τ + 2 * ρ x.val.2.val ^ 2 := by
    have hx : a < ρ x.val.2.val := x.val.2.property
    have hSq := sq_le_sq₀ (ha.trans hac).le (ha.trans hx).le
    exact ⟨fun h => by linarith [hSq.mpr h], fun h => hSq.mp (by linarith)⟩
  have hIm : range j =
      {x : X | x.val.1 ∈ Icc lo hi ∧ τ + 2 * c ^ 2 ≤ τ + 2 * ρ x.val.2.val ^ 2} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.property.1, (h₁ (j y)).mp y.property.2⟩
    · intro hx
      exact ⟨⟨(x.val.1, x.val.2.val), hx.1, (h₁ x).mpr hx.2⟩, rfl⟩
  rw [← hIm]
  exact isCompact_range hj

set_option maxHeartbeats 7500000 in
/-- The glued trace height has compact inverse images of closed
intervals in the underlying open height band. -/
theorem isCompact_twoSphereSurgeryTrace_heightBand
    {τ l u a b : ℝ} (hτ : 0 < τ) (ha : 0 < a) (hab : a < b) (ρ : M → ℝ) (hρ : Continuous ρ) :
    let A := τ + 2 * a ^ 2
    let B := τ + 2 * b ^ 2
    let U : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
    let X := circleSurgeryTraceOutside U l u
    let Y := twoSphereSurgeryTraceHandle l u B
    let r := fun x : X => τ + 2 * ρ x.val.2.val ^ 2
    let s := fun y : Y => quadraticMorseSquaredRadius y.val
    ∀ (G : OpenPartialHomeomorph X Y),
      G.source = r ⁻¹' Iio B → G.target = s ⁻¹' Ioi A →
      (∀ x ∈ G.source, s (G x) = r x) →
      ∀ (F : OpenOverlapGlue G → ℝ),
        (∀ x, F (openOverlapGlueInl G x) = x.val.1) →
        (∀ y, F (openOverlapGlueInr G y) = quadraticMorseFunction y.val) →
        ∀ lo hi : ℝ, l < lo → hi < u → IsCompact (F ⁻¹' Icc lo hi) := by
  intro A B U X Y r s G hS hT hR F hF hG lo hi hlo hhi
  let c := (a + b) / 2
  let R := τ + 2 * c ^ 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  have hc := ha.trans hac
  have hb := ha.trans hab
  have hAR : A < R := by
    dsimp [A, R]
    linarith [(sq_lt_sq₀ ha.le hc.le).mpr hac]
  have hRB : R < B := by
    dsimp [R, B]
    linarith [(sq_lt_sq₀ hc.le hb.le).mpr hcb]
  have hPos : 0 < R := by dsimp [R]; nlinarith [sq_nonneg c]
  exact isCompact_openOverlapGlue_heightBand G F (fun x => x.val.1) r
    (fun y => quadraticMorseFunction y.val) s hF hG hAR hRB hS hT
    (fun x hx => (hR x hx).symm) (isCompact_twoSphereTraceOutsideCore ha hac hlo hhi ρ hρ)
    (isCompact_twoSphereTraceHandleCore hPos hRB hlo hhi)

end

end Uniruledness.AbelianCover
