import Uniruledness.AbelianCover.TwoSphereSurgeryTraceOverlap
import Uniruledness.AbelianCover.CircleSurgeryTraceOpenGluing
import Uniruledness.AbelianCover.RiemannianProductSelfModel

/-! The retained cylinder and the quadratic handle glue on their
common height and radius annulus. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev Core := sphere (0 : Euc 3) 1
private abbrev Belt := sphere (0 : Euc 4) 1
private abbrev OutsideModel := ℝ × Euc 6
private abbrev HandleModel := Euc 3 × Euc 4

/-- The open quadratic handle truncated at a constant squared
radius and at the two trace heights. -/
def twoSphereSurgeryTraceHandle (l u r : ℝ) : Opens (HandleModel) :=
  ⟨{z | quadraticMorseFunction z ∈ Ioo l u ∧ quadraticMorseSquaredRadius z < r},
    (isOpen_Ioo.preimage ((continuous_snd.norm.pow 2).sub (continuous_fst.norm.pow 2))).inter
      (isOpen_lt ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)) continuous_const)⟩

/-- Use the cylinder's Euclidean model also on the quadratic handle. -/
def twoSphereSurgeryTraceHandleCoordinates : HandleModel ≃L[ℝ] OutsideModel :=
  ContinuousLinearEquiv.ofFinrankEq (by
    change finrank ℝ (Euc 3 × Euc 4) = finrank ℝ (ℝ × Euc 6)
    simp [finrank_prod])

variable {M : Type} [TopologicalSpace M] [Nonempty M] [ChartedSpace (Euc 6) M]
  [IsManifold (J (Euc 6)) ∞ M]

set_option maxHeartbeats 14700000 in
/-- The prescribed surgery annulus extends to a gluing between
the retained cylinder and the truncated quadratic handle. -/
theorem exists_twoSphereSurgeryTrace_open_overlap
    (p₀ : Core) (q : Belt) {τ l u a b : ℝ} (hτ : 0 < τ) (hl₀ : l < 0) (hu₀ : 0 < u)
    (ha : 0 < a) (hab : a < b) (hl : -(τ + 2 * a ^ 2) ≤ l) (hu : u ≤ τ + 2 * a ^ 2)
    (ρ : M → ℝ) (hρ : ∀ x, a < ρ x)
    (e : OpenPartialHomeomorph M (twoSphereSurgeryCap b))
    (hES : e.source = ρ ⁻¹' Iio b) (hET : e.target = {y | a < ‖y.val.1‖})
    (hRadial : ∀ x ∈ e.source, ρ x = ‖(e x).val.1‖) :
    letI := twoSphereSurgeryCapEuclideanChartedSpace b
    ∀ (_he : ContMDiffOn (J (Euc 6)) (J (Euc 6)) ∞ e e.source)
      (_hei : ContMDiffOn (J (Euc 6)) (J (Euc 6)) ∞ e.symm e.target),
      let A := τ + 2 * a ^ 2
      let B := τ + 2 * b ^ 2
      let X := circleSurgeryTraceOutside M l u
      let Y := twoSphereSurgeryTraceHandle l u B
      let r := fun x : X => τ + 2 * ρ x.val.2 ^ 2
      let s := fun y : Y => quadraticMorseSquaredRadius y.val
      letI : ChartedSpace (OutsideModel) (ℝ × M) := productSelfChartedSpace
      letI : ChartedSpace (OutsideModel) Y := realLinearChartedSpace (twoSphereSurgeryTraceHandleCoordinates)
      ∃ (G : OpenPartialHomeomorph X Y),
        G.source = r ⁻¹' Iio B ∧ G.target = s ⁻¹' Ioi A ∧
        (∀ x ∈ G.source, quadraticMorseFunction (G x).val = x.val.1 ∧ s (G x) = r x ∧
          (x.val.1 = τ → (G x).val = (positiveQuadraticMorseLevel τ hτ (e x.val.2).val).val) ∧
          (x.val.1 = -τ → (G x).val = (negativeQuadraticMorseLevel τ hτ
            (((logarithmicPolarHomeomorph p₀).symm (e x.val.2).val.1).2,
              ‖(e x.val.2).val.1‖ • (e x.val.2).val.2.val)).val)) ∧
        ContMDiffOn (J (OutsideModel)) (J (OutsideModel)) ∞ G G.source ∧
        ContMDiffOn (J (OutsideModel)) (J (OutsideModel)) ∞ G.symm G.target := by
  let := twoSphereSurgeryCapEuclideanChartedSpace b
  intro he hei A B X Y r s
  let : ChartedSpace (OutsideModel) (ℝ × M) := productSelfChartedSpace
  let : IsManifold (J (OutsideModel)) ∞ (ℝ × M) := by
    rw [show J (OutsideModel) = (J ℝ).prod (J (Euc 6)) from modelWithCornersSelf_prod]
    exact IsManifold.prod ℝ M
  obtain ⟨D, hDS, hDT, hF⟩ := exists_twoSphereSurgeryTrace_ambient_overlap p₀ q hτ (hl₀.trans hu₀)
    ha hab hl hu ρ e hES hET hRadial he hei
  let D₀ : PartialDiffeomorph (J (OutsideModel)) (J (HandleModel))
      (ℝ × M) (HandleModel) ∞ :=
    { toPartialEquiv := D.toPartialEquiv
      open_source := D.open_source
      open_target := D.open_target
      contMDiffOn_toFun := by
        rw [show J (OutsideModel) = (J ℝ).prod (J (Euc 6)) from modelWithCornersSelf_prod]
        exact D.contMDiffOn_toFun
      contMDiffOn_invFun := by
        rw [show J (OutsideModel) = (J ℝ).prod (J (Euc 6)) from modelWithCornersSelf_prod]
        exact D.contMDiffOn_invFun }
  have hX : Nonempty X := ⟨⟨(0, Classical.choice inferInstance), ⟨hl₀, hu₀⟩, mem_univ _⟩⟩
  have hB : 0 < B := by dsimp [B]; nlinarith [sq_nonneg b]
  have hY : Nonempty Y := ⟨⟨0, by
    have ht : quadraticMorseFunction (0 : HandleModel) = 0 := by simp [quadraticMorseFunction]
    have hr : quadraticMorseSquaredRadius (0 : HandleModel) = 0 := by simp [quadraticMorseSquaredRadius]
    exact ⟨ht.symm ▸ ⟨hl₀, hu₀⟩, hr.symm ▸ hB⟩⟩⟩
  let i := opensInclusion_partialDiffeomorph (I := J (OutsideModel)) X hX
  let j := opensInclusion_partialDiffeomorph (I := J (HandleModel)) Y hY
  let G₀ := (i.trans D₀).trans j.symm
  have hj : j.target = (Y : Set (HandleModel)) := Opens.openPartialHomeomorphSubtypeCoe_target Y hY
  have hRange (x : ℝ × M) (hx : x ∈ D₀.source) : D₀ x ∈ Y := by
    have hT : D₀ x ∈ D.target := D.map_source hx
    rw [hDT] at hT
    exact ⟨hT.1, hT.2.2⟩
  have hDom (y : HandleModel) (hy : y ∈ D₀.target) : D₀.symm y ∈ X := by
    have hS : D.symm y ∈ D.source := D.map_target hy
    rw [hDS] at hS
    exact ⟨hS.1, mem_univ _⟩
  have hGS : G₀.source = r ⁻¹' Iio B := by
    ext x
    change ((x ∈ (univ : Set X) ∧ x.val ∈ D₀.source) ∧ D₀ x.val ∈ j.target) ↔ r x < B
    rw [hj]
    have hx : x.val ∈ D₀.source ↔ ρ x.val.2 < b := by
      change x.val ∈ D.source ↔ _
      rw [hDS]
      exact ⟨And.right, fun h => ⟨x.property.1, h⟩⟩
    have hR : ρ x.val.2 < b ↔ r x < B := by
      change ρ x.val.2 < b ↔ τ + 2 * ρ x.val.2 ^ 2 < τ + 2 * b ^ 2
      have hPos := ha.trans (hρ x.val.2)
      have hb := ha.trans hab
      exact ⟨fun h => by nlinarith [(sq_lt_sq₀ hPos.le hb.le).mpr h],
        fun h => (sq_lt_sq₀ hPos.le hb.le).mp (by linarith)⟩
    exact ⟨fun h => hR.mp (hx.mp h.1.2), fun h => by
      have hx' := hx.mpr (hR.mpr h)
      exact ⟨⟨mem_univ _, hx'⟩, hRange x.val hx'⟩⟩
  have hGT : G₀.target = s ⁻¹' Ioi A := by
    ext y
    change y ∈ (univ : Set Y) ∧ (y.val ∈ D₀.target ∧ D₀.symm y.val ∈ i.target) ↔ A < s y
    rw [show i.target = (X : Set (ℝ × M)) from Opens.openPartialHomeomorphSubtypeCoe_target X hX]
    have hy : y.val ∈ D₀.target ↔ A < s y := by
      change y.val ∈ D.target ↔ _
      rw [hDT]
      exact ⟨fun hz => hz.2.1, fun hz => ⟨y.property.1, hz, y.property.2⟩⟩
    exact ⟨fun h => hy.mp h.2.1, fun h => ⟨mem_univ _, hy.mpr h, hDom y.val (hy.mpr h)⟩⟩
  have hGF (x : X) (hx : x ∈ G₀.source) :
      quadraticMorseFunction (G₀ x).val = x.val.1 ∧ s (G₀ x) = r x ∧
      (x.val.1 = τ → (G₀ x).val = (positiveQuadraticMorseLevel τ hτ (e x.val.2).val).val) ∧
      (x.val.1 = -τ → (G₀ x).val = (negativeQuadraticMorseLevel τ hτ
        (((logarithmicPolarHomeomorph p₀).symm (e x.val.2).val.1).2,
          ‖(e x.val.2).val.1‖ • (e x.val.2).val.2.val)).val) := by
    have hx' : x.val ∈ D.source := hx.1.2
    have hYx : D₀ x.val ∈ j.target := hx.2
    have hEq : (G₀ x).val = D₀ x.val := j.right_inv hYx
    have h := hF x.val hx'
    exact ⟨(congrArg quadraticMorseFunction hEq).trans h.1,
      (congrArg quadraticMorseSquaredRadius hEq).trans h.2.1,
      fun hx => hEq.trans (h.2.2.1 hx), fun hx => hEq.trans (h.2.2.2 hx)⟩
  let G := G₀.toOpenPartialHomeomorph
  let F := diffeomorphToRealLinearChartedSpace (M := Y) (n := ∞) (twoSphereSurgeryTraceHandleCoordinates)
  let : ChartedSpace (OutsideModel) Y := realLinearChartedSpace (twoSphereSurgeryTraceHandleCoordinates)
  exact ⟨G, hGS, hGT, hGF, F.contMDiff.comp_contMDiffOn G₀.contMDiffOn_toFun,
    G₀.contMDiffOn_invFun.comp F.symm.contMDiff.contMDiffOn (fun _ h => h)⟩

end

end Uniruledness.AbelianCover
