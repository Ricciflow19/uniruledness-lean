import Uniruledness.AbelianCover.ReplaceDistinguishedFramedCircle
import Uniruledness.AbelianCover.FramedCircleFamilyReindexing

/-! Add an extra framed circle to a simultaneous family by exposing
its transported frame in the original surgery manifold. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M W Y ι : Type} [Finite ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  [TopologicalSpace W] [T2Space W] [CompactSpace W] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [IsManifold (J n) ∞ M]
  [ChartedSpace (Euc (n + 2)) W] [IsManifold (J n) ∞ W] [ChartedSpace (Euc (n + 2)) Y]

set_option maxHeartbeats 9000000 in
/-- The first family surgery and surgery on a disjoint transferred
additional frame together give one more member in the original
simultaneous surgery family. -/
theorem exists_composed_additional_framedCircle_surgery
    (hn : 2 ≤ n) (q₀ : sphere (0 : Euc (n + 1)) 1)
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1))
    (C : FramedInteriorCircleTube (J n) M (n + 1))
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hRad : ∀ i, b < (A i).radius) (hRadC : b < C.radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (hAvoid : ∀ i, Disjoint (A i).tube.target C.tube.target)
    (ρ : ι → M → ℝ) (hρ : ∀ i, Continuous (ρ i)) (τ : M → ℝ) (hτ : Continuous τ)
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hRadiusC : ∀ p v, ‖v‖ ≤ b → τ (C.tube (p, v)) = ‖v‖)
    (hBelow : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hBelowC : τ ⁻¹' Iio b = C.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (hOffC : EqOn τ (fun _ => b) C.tube.targetᶜ)
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) W)
    (B : FramedInteriorCircleTube (J n) W (n + 1)) (σ : W → ℝ) (hσ : Continuous σ)
    (hLeft : ∀ x, σ (S.exterior x) = τ x.val)
    (hRight : ∀ i y, σ (S.cap i y) = b)
    (hRadiusB : ∀ p v, ‖v‖ ≤ b → σ (B.tube (p, v)) = ‖v‖)
    (hCoords : ∀ z ∈ C.tube.source, ∃ x : circleFamilySurgeryExterior a hρ,
      x.val = C.tube z ∧ B.tube z = S.exterior x)
    (T : FramedCircleFamilySurgeryCover (fun _ : Unit => B) a b
      (circleFamilySurgeryExterior a (fun _ : Unit => hσ)) Y) :
    let AF : Option ι → FramedInteriorCircleTube (J n) M (n + 1) := fun j => j.elim C A
    let hρF : ∀ j : Option ι, Continuous (j.elim τ ρ) := fun j => by cases j with
      | none => exact hτ
      | some i => exact hρ i
    Nonempty (FramedCircleFamilySurgeryCover AF a b (circleFamilySurgeryExterior a hρF) Y) := by
  intro AF hρF
  let ρF (j : Option ι) := j.elim τ ρ
  have hRadF (j : Option ι) : b < (AF j).radius := by
    cases j with
    | none => exact hRadC
    | some j => exact hRad j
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
      | some j => exact hDisj (fun e => hij (congrArg some e))
  have hRF (j : Option ι) (p : Circle) (v : Euc (n + 1)) (hv : ‖v‖ ≤ b) :
      ρF j ((AF j).tube (p, v)) = ‖v‖ := by cases j with
      | none => exact hRadiusC p v hv
      | some j => exact hRadius j p v hv
  have hBF (j : Option ι) : ρF j ⁻¹' Iio b = (AF j).tube '' (univ ×ˢ ball 0 b) := by
    cases j with
    | none => exact hBelowC
    | some j => exact hBelow j
  have hOF (j : Option ι) : EqOn (ρF j) (fun _ => b) (AF j).tube.targetᶜ := by
    cases j with
    | none => exact hOffC
    | some j => exact hOff j
  let : PathConnectedSpace (circleFamilySurgeryExterior a hρF) :=
    (framedCircleFamilyExterior_fundamentalGroup_bijective hn q₀ AF hDisjF ha hab hRadF ρF hρF hRF hBF hOF).1
  let : Nonempty (circleSurgeryCap n b) := ⟨⟨(0, q₀), by simpa using ha.trans hab⟩⟩
  let I := {j : Option ι // j ≠ none}
  let : Nonempty I := ⟨⟨some (Classical.choice inferInstance), by simp⟩⟩
  let E := retainedSomeEquiv ι
  obtain ⟨S', hExt, hCap⟩ := S.exists_reindex E
  let V := circleFamilySurgeryExterior a (fun j : I => hρ (E j))
  let d (z : V) : circleFamilySurgeryExterior a hρ := ⟨z.val, fun i => (E.apply_symm_apply i) ▸ z.property (E.symm i)⟩
  let k (x : circleFamilySurgeryExterior a hρ) : V := ⟨x.val, fun j => x.property (E j)⟩
  have hLeft' (z : V) : σ (S'.exterior z) = τ z.val := by
    rw [← hExt (d z) z rfl, hLeft]
  have hRight' (j : I) (y : circleSurgeryCap n b) : σ (S'.cap j y) = b :=
    (congrArg σ (hCap j y)).trans (hRight (E j) y)
  have hCoords' (z : Circle × Euc (n + 1)) (hz : z ∈ C.tube.source) :
      ∃ x : V, x.val = C.tube z ∧ B.tube z = S'.exterior x := by
    obtain ⟨x, hx, he⟩ := hCoords z hz
    exact ⟨k x, hx, he.trans (hExt x (k x) rfl)⟩
  have hEqA : (fun j : I => A (E j)) = fun j => AF j.val := by
    funext j
    rcases j with ⟨j, hj⟩
    cases j with
    | none => exact (hj rfl).elim
    | some j => rfl
  have hEqρ : (fun j : I => ρ (E j)) = fun j => ρF j.val := by
    funext j
    rcases j with ⟨j, hj⟩
    cases j with
    | none => exact (hj rfl).elim
    | some j => rfl
  exact exists_composed_distinguished_surgery_of_equal_retained_data AF none ha hab ρF hρF
    (fun j : I => A (E j)) (fun j : I => ρ (E j)) (fun j => hρ (E j))
    hEqA hEqρ C τ rfl rfl hRadC S' B σ hσ hLeft' hRight' hRadiusB hCoords' T

end

end Uniruledness.AbelianCover
