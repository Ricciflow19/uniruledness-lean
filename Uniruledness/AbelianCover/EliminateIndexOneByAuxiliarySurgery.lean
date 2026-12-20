import Uniruledness.AbelianCover.LiftAuxiliarySurgeryIntoNormalFamily
import Uniruledness.AbelianCover.CancelDistinguishedCircleFromNormalFamily

/-! An auxiliary upper circle surgery is lifted back into the
normally generating attaching family, then used to cancel the
preceding index-one handle. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M P W Y ι : Type} [Finite ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace ι] [DiscreteTopology ι]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  [TopologicalSpace P] [TopologicalSpace W] [T2Space W] [CompactSpace W] [SimplyConnectedSpace W]
  [TopologicalSpace Y] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M] [IsManifold (J n) ∞ M]
  [ChartedSpace (Euc (n + 2)) P] [IsManifold (J n) ∞ P]
  [ChartedSpace (Euc (n + 2)) W] [IsManifold (J n) ∞ W] [ChartedSpace (Euc (n + 2)) Y]

set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- The auxiliary circle surgery on the simply connected upper mark
supplies a distinguished relator at the original lower mark. Replace
that relator geometrically by the canceling belt-crossing class and
cancel the preceding index-one handle. The auxiliary middle manifold
is then obtained from the preceding lower level by only the original
number of index-two framed circle surgeries. -/
theorem exists_indexOne_elimination_by_lifted_auxiliary_surgery
    (hn : 3 ≤ n) (q₀ : sphere (0 : Euc (n + 1)) 1)
    (hMOrient : PositiveJacobianAtlas (J n) M) (hWOrient : PositiveJacobianAtlas (J n) W)
    (T₀ : FramedInteriorCircleTube (J n) M (n + 1))
    (hCancel : ∀ (T : FramedInteriorCircleTube (J n) M (n + 1)), T.core.Homotopic T₀.core →
      ∀ (r s : ℝ), 0 < r → r < s → s < T.radius →
        ∀ (ρ : M → ℝ) (hρ : Continuous ρ),
          (∀ z v, ‖v‖ ≤ s → ρ (T.tube (z, v)) = ‖v‖) →
          ρ ⁻¹' Iio s = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s) →
          Nonempty (FramedCircleFamilySurgeryCover (fun _ : Unit => T) r s
            (circleFamilySurgeryExterior r (fun _ : Unit => hρ)) P))
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (ρ : ι → M → ℝ) (hρ : ∀ i, Continuous (ρ i))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i s, s ≤ b → ρ i ⁻¹' Iio s = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) W)
    (hNormal : ∀ (x : M) (s : ∀ j, Path x ((A j).core 1)),
      Subgroup.normalClosure (range (fun j => transportedLoop (s j)
        (fundamentalCircleLoop.map (A j).core.continuous))) = ⊤)
    (T : FramedInteriorCircleTube (J n) W (n + 1))
    {c d : ℝ} (hc : 0 < c) (hcd : c < d) (hd : d < T.radius)
    (τ : W → ℝ) (hτ : Continuous τ)
    (hRT : ∀ p v, ‖v‖ ≤ d → τ (T.tube (p, v)) = ‖v‖)
    (hBT : τ ⁻¹' Iio d = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) d))
    (Saux : FramedCircleFamilySurgeryCover (fun _ : Unit => T) c d
      (circleFamilySurgeryExterior c (fun _ : Unit => hτ)) Y) :
    ∃ (B : ι → FramedInteriorCircleTube (J n) P (n + 1)) (r s : ℝ),
      0 < r ∧ r < s ∧ (∀ j, s < (B j).radius) ∧
      Pairwise (fun j l => Disjoint (B j).tube.target (B l).tube.target) ∧
      ∃ (σ : ι → P → ℝ) (hσ : ∀ j, Continuous (σ j)),
        (∀ j p v, ‖v‖ ≤ s → σ j ((B j).tube (p, v)) = ‖v‖) ∧
        (∀ j t, t ≤ s → σ j ⁻¹' Iio t = (B j).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) t)) ∧
        (∀ j, EqOn (σ j) (fun _ => s) (B j).tube.targetᶜ) ∧
        Nonempty (FramedCircleFamilySurgeryCover B r s (circleFamilySurgeryExterior r hσ) Y) := by
  classical
  obtain ⟨A', C, r, s, hA', _, hr, hrs, hAR, hCR, hDisj', hAvoid, ρ', hρ', τ', hτ',
    hR', hRC, hB', hBC, hO', hOC, ⟨S'⟩⟩ :=
    exists_lifted_auxiliary_framedCircle_family_surgery hn q₀ hMOrient hWOrient A ha hab hRad hDisj
      ρ hρ hRadius hBelow hOff S T hc hcd hd τ hτ hRT hBT Saux (T₀.core 1)
  let AF (j : Option ι) := j.elim C A'
  let ρF (j : Option ι) := j.elim τ' ρ'
  let hρF (j : Option ι) : Continuous (ρF j) := by cases j with
    | none => exact hτ'
    | some i => exact hρ' i
  have hRadF (j : Option ι) : s < (AF j).radius := by
    cases j with
    | none => exact hCR
    | some j => exact hAR j
  have hDisjF : Pairwise (fun i j => Disjoint (AF i).tube.target (AF j).tube.target) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact (hAvoid j).symm
    | some i =>
      cases j with
      | none => exact hAvoid i
      | some j => exact hDisj' (fun e => hij (congrArg some e))
  have hRF (j : Option ι) (p : Circle) (v : Euc (n + 1)) (hv : ‖v‖ ≤ s) :
      ρF j ((AF j).tube (p, v)) = ‖v‖ := by cases j with
    | none => exact hRC p v hv
    | some j => exact hR' j p v hv
  have hBF (j : Option ι) (u : ℝ) (hu : u ≤ s) :
      ρF j ⁻¹' Iio u = (AF j).tube '' (univ ×ˢ ball 0 u) := by
    cases j with
    | none => exact hBC u hu
    | some j => exact hB' j u hu
  have hOF (j : Option ι) : EqOn (ρF j) (fun _ => s) (AF j).tube.targetᶜ := by
    cases j with
    | none => exact hOC
    | some j => exact hO' j
  let I := {j : Option ι // j ≠ none}
  let : Nonempty I := ⟨⟨some (Classical.choice inferInstance), by simp⟩⟩
  let E := retainedSomeEquiv ι
  have hNormal' := normally_generating_circle_maps_of_eq (fun j : ι => (A j).core)
    (fun j => (A' j).core) (funext fun j => (hA' j).1.symm) hNormal
  have hNormalE (x : M) (p : ∀ j : I, Path x ((A' (E j)).core 1)) :
      Subgroup.normalClosure (range (fun j => transportedLoop (p j)
        (fundamentalCircleLoop.map (A' (E j)).core.continuous))) = ⊤ := by
    let q (i : ι) := PathConnectedSpace.somePath x ((A' i).core 1)
    rw [normalClosure_transportedLoop_range_eq p (fun j => q (E j))]
    have he : range (fun j : I => transportedLoop (q (E j)) (fundamentalCircleLoop.map (A' (E j)).core.continuous)) =
        range (fun j : ι => transportedLoop (q j) (fundamentalCircleLoop.map (A' j).core.continuous)) := by
      ext w
      constructor
      · rintro ⟨j, rfl⟩; exact mem_range_self (E j)
      · rintro ⟨j, rfl⟩
        obtain ⟨i, rfl⟩ := E.surjective j
        exact mem_range_self i
    rw [he, hNormal' x q]
  have hEqCore : (fun j : I => (A' (E j)).core) = fun j => (AF j.val).core := by
    funext j
    rcases j with ⟨j, hj⟩
    cases j with
    | none => exact (hj rfl).elim
    | some j => rfl
  have hNormalF := normally_generating_circle_maps_of_eq _ _ hEqCore hNormalE
  let : TopologicalSpace (Option ι) := ⊥
  let : DiscreteTopology (Option ι) := ⟨rfl⟩
  obtain ⟨B, r', s', hr', hrs', hRad', hDisjB, σ, hσ, hR, hB, hO, ⟨T'⟩⟩ :=
    exists_family_surgery_after_canceling_distinguished_circle hn q₀ hMOrient T₀ hCancel AF none hr hrs
      hRadF hDisjF ρF hρF hRF hBF hOF S' hNormalF
  obtain ⟨S'', _, _⟩ := T'.exists_reindex E.symm
  refine ⟨fun i => B (E.symm i), r', s', hr', hrs', fun i => hRad' (E.symm i),
    (fun i j h => hDisjB (fun he => h (E.symm.injective he))), fun i => σ (E.symm i),
    fun i => hσ (E.symm i), fun i => hR (E.symm i), fun i => hB (E.symm i), fun i => hO (E.symm i), ⟨S''⟩⟩

end

end Uniruledness.AbelianCover
