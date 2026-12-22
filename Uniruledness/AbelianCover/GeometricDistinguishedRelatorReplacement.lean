import Uniruledness.AbelianCover.ReplaceDistinguishedFramedCircle

/-! Realize an arbitrary prescribed based relator by a distinguished
framed attaching circle, keeping the retained circles and the same
final surgery manifold. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M Y ι : Type} [Finite ι] [DecidableEq ι] [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M] [TopologicalSpace Y] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M] [IsManifold (J n) ∞ M] [ChartedSpace (Euc (n + 2)) Y]

theorem exists_common_positive_bound_of_finite {I : Type} [Finite I] (r : I → ℝ) (hr : ∀ i, 0 < r i) :
    ∃ t > 0, ∀ i, t < r i := by
  classical
  let := Fintype.ofFinite I
  have h (s : Finset I) : ∃ t > 0, ∀ i ∈ s, t < r i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | @insert i s hi hs =>
      obtain ⟨t, ht, hT⟩ := hs
      exact ⟨min t (r i / 2), lt_min ht (half_pos (hr i)), fun j hj => by
        rcases Finset.mem_insert.mp hj with hEq | hj'
        · subst j
          exact (min_le_right _ _).trans_lt (half_lt_self (hr i))
        · exact (min_le_left _ _).trans_lt (hT _ hj')⟩
  obtain ⟨t, ht, hT⟩ := h Finset.univ
  exact ⟨t, ht, fun i => hT i (Finset.mem_univ i)⟩

/-- Normal generation is unchanged when the retained parametrized
core maps are equal. -/
theorem normally_generating_circle_maps_of_eq {I : Type} (f g : I → C(Circle, M))
    (he : f = g)
    (h : ∀ (x : M) (s : ∀ i, Path x (f i 1)),
      Subgroup.normalClosure (range (fun i => transportedLoop (s i)
        (fundamentalCircleLoop.map (f i).continuous))) = ⊤) :
    ∀ (x : M) (s : ∀ i, Path x (g i 1)),
      Subgroup.normalClosure (range (fun i => transportedLoop (s i)
        (fundamentalCircleLoop.map (g i).continuous))) = ⊤ := by
  subst g
  exact h

set_option maxHeartbeats 17000000 in
set_option synthInstance.maxHeartbeats 600000 in
/-- If the retained geometric attaching circles normally generate
the original fundamental group, the distinguished framed surgery
circle can be changed to represent any prescribed based element.
The retained core parametrizations and framed germs are preserved,
and the new family still realizes exactly the original final surgery
manifold. -/
theorem exists_geometric_distinguished_relator_replacement
    [TopologicalSpace ι] [DiscreteTopology ι]
    (hn : 3 ≤ n) (q₀ : sphere (0 : Euc (n + 1)) 1)
    (hOrient : PositiveJacobianAtlas (J n) M)
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1)) (i : ι)
    [Nonempty {j : ι // j ≠ i}]
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hRad : ∀ j, b < (A j).radius)
    (hDisj : Pairwise (fun j l => Disjoint (A j).tube.target (A l).tube.target))
    (ρ : ι → M → ℝ) (hρ : ∀ j, Continuous (ρ j))
    (hRadius : ∀ j p v, ‖v‖ ≤ b → ρ j ((A j).tube (p, v)) = ‖v‖)
    (hBelow : ∀ j s, s ≤ b → ρ j ⁻¹' Iio s = (A j).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s))
    (hOff : ∀ j, EqOn (ρ j) (fun _ => b) (A j).tube.targetᶜ)
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hNormal : ∀ (x : M) (s : ∀ j : {j : ι // j ≠ i}, Path x ((A j.val).core 1)),
      Subgroup.normalClosure (range (fun j => transportedLoop (s j)
        (fundamentalCircleLoop.map (A j.val).core.continuous))) = ⊤)
    (o : M) (w : FundamentalGroup M o) :
    ∃ (B : ι → FramedInteriorCircleTube (J n) M (n + 1)) (κ : ℝ),
      (∃ s : Path o ((B i).core 1), transportedLoop s (fundamentalCircleLoop.map (B i).core.continuous) = w) ∧
      (∀ j, j ≠ i → (B j).core = (A j).core ∧ (B j).tube.target ⊆ (A j).tube.target ∧
        ((B j).tube : Circle × Euc (n + 1) → M) = (A j).tube) ∧
      0 < κ ∧ κ ≤ 1 ∧ (∀ j, κ * b < (B j).radius) ∧
      Pairwise (fun j l => Disjoint (B j).tube.target (B l).tube.target) ∧
      ∃ (τ : ι → M → ℝ) (hτ : ∀ j, Continuous (τ j)),
        (∀ j p v, ‖v‖ ≤ κ * b → τ j ((B j).tube (p, v)) = ‖v‖) ∧
        (∀ j s, s ≤ κ * b → τ j ⁻¹' Iio s = (B j).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s)) ∧
        (∀ j, EqOn (τ j) (fun _ => κ * b) (B j).tube.targetᶜ) ∧
        Nonempty (FramedCircleFamilySurgeryCover B (κ * a) (κ * b)
          (circleFamilySurgeryExterior (κ * a) hτ) Y) := by
  classical
  let I := {j : ι // j ≠ i}
  obtain ⟨C, s, hs, A', hGerm, hDisj', hAvoid⟩ :=
    exists_framed_circle_representing_class_avoiding_finite_link (by omega : 4 < n + 1 + 1) hOrient o w A hDisj
  obtain ⟨t, ht, htA⟩ := exists_common_positive_bound_of_finite (fun j => (A' j).radius) (fun j => (A' j).radius_pos)
  have hb := ha.trans hab
  let κ := min 1 (t / b)
  have hκ : 0 < κ := lt_min zero_lt_one (div_pos ht hb)
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκb (j : ι) : κ * b < (A' j).radius := by
    calc
      κ * b ≤ (t / b) * b := mul_le_mul_of_nonneg_right (min_le_right _ _) hb.le
      _ = t := div_mul_cancel₀ _ hb.ne'
      _ < (A' j).radius := htA j
  obtain ⟨ρ', hρ', hR', hB', hOff', S', _, _, _, _⟩ :=
    exists_shrunk_framedCircleFamilySurgeryCover A A' ha hab hκ hκ₁ hDisj hRad hκb
      (fun j p v _ => congrFun (hGerm j).2.2.2 (p, v)) ρ hρ hRadius
      (fun j => hBelow j b le_rfl) S
  have hNormal' := normally_generating_circle_maps_of_eq (fun j : I => (A j.val).core)
    (fun j : I => (A' j.val).core) (funext fun j => (hGerm j.val).1.symm) hNormal
  let Ar (j : I) := A' j.val
  have hDisjAr : Pairwise (fun j l => Disjoint (Ar j).tube.target (Ar l).tube.target) :=
    fun j l h => hDisj' (fun he => h (Subtype.ext he))
  obtain ⟨W, tW, hT2W, hCW, cW, hMW, hOW, ⟨R⟩⟩ :=
    exists_compact_oriented_framedCircleFamily_surgery (Nat.card I) rfl (by omega : 0 < n) q₀
      hOrient Ar hDisjAr (mul_pos hκ ha) (mul_lt_mul_of_pos_left hab hκ) (fun j => hκb j.val)
      (fun j => ρ' j.val) (fun j => hρ' j.val) (fun j => hR' j.val) (fun j => hB' j.val) (fun j => hOff' j.val)
  let := tW
  let := hT2W
  let := hCW
  let := cW
  let := hMW
  obtain ⟨B₀, k₂, hCore, _, hk₂, hk₂₁, hRB, hDB, τ, hτ, hR, hB, hO, S₀⟩ :=
    exists_replaced_distinguished_framedCircle_surgery hn q₀ hOW A' i (mul_pos hκ ha)
      (mul_lt_mul_of_pos_left hab hκ) hκb hDisj' ρ' hρ' hR' hB' hOff' S' R C
      (fun j => (hAvoid j).symm) hNormal'
  let B (j : ι) := if j = i then B₀ else A' j
  have hBi : B i = B₀ := ite_eq_left rfl
  have hBcore : B₀.core = C.core := hCore
  have hClass : ∃ s : Path o ((B i).core 1),
      transportedLoop s (fundamentalCircleLoop.map (B i).core.continuous) = w := by
    rw [hBi, hBcore]
    exact ⟨s, hs⟩
  have hFactor : (k₂ * κ) * b = k₂ * (κ * b) := mul_assoc _ _ _
  have hFactorA : (k₂ * κ) * a = k₂ * (κ * a) := mul_assoc _ _ _
  refine ⟨B, k₂ * κ, hClass, ?_, mul_pos hk₂ hκ, mul_le_one₀ hk₂₁ hκ.le hκ₁, ?_, hDB, τ, hτ, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [show B j = A' j from ite_eq_right hj]
    exact ⟨(hGerm j).1, (hGerm j).2.2.1, (hGerm j).2.2.2⟩
  · intro j
    rw [hFactor]
    exact hRB j
  · intro j p v hv
    exact hR j p v (hFactor ▸ hv)
  · intro j u hu
    exact hB j u (hFactor ▸ hu)
  · simpa only [hFactor] using hO
  · simpa only [hFactor, hFactorA] using S₀

end

end Uniruledness.AbelianCover
