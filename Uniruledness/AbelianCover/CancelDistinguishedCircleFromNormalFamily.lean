import Uniruledness.AbelianCover.GeometricDistinguishedRelatorReplacement
import Uniruledness.AbelianCover.FramedCircleFamilyCoverAfterOneSurgery

/-! Cancel the distinguished framed surgery against a preceding
index-one handle, and transfer every other attaching circle to
the lower marked manifold. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M P Y ι : Type} [Finite ι] [DecidableEq ι] [TopologicalSpace ι] [DiscreteTopology ι]
  [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [PathConnectedSpace M] [LocallyPathConnectedSpace M]
  [TopologicalSpace P] [TopologicalSpace Y] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M] [IsManifold (J n) ∞ M]
  [ChartedSpace (Euc (n + 2)) P] [IsManifold (J n) ∞ P]
  [ChartedSpace (Euc (n + 2)) Y]

set_option maxHeartbeats 14000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- If a marked framed core cancels an earlier index-one handle
independently of its freely homotopic representative, then a
distinguished member of a normally generating retained family of
index-two surgeries can be used to cancel it. The original final
manifold is realized by the remaining family on the lower mark. -/
theorem exists_family_surgery_after_canceling_distinguished_circle
    (hn : 3 ≤ n) (q₀ : sphere (0 : Euc (n + 1)) 1)
    (hOrient : PositiveJacobianAtlas (J n) M)
    (T₀ : FramedInteriorCircleTube (J n) M (n + 1))
    (hCancel : ∀ (T : FramedInteriorCircleTube (J n) M (n + 1)), T.core.Homotopic T₀.core →
      ∀ (r s : ℝ), 0 < r → r < s → s < T.radius →
        ∀ (ρ : M → ℝ) (hρ : Continuous ρ),
          (∀ z v, ‖v‖ ≤ s → ρ (T.tube (z, v)) = ‖v‖) →
          ρ ⁻¹' Iio s = T.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) s) →
          Nonempty (FramedCircleFamilySurgeryCover (fun _ : Unit => T) r s
            (circleFamilySurgeryExterior r (fun _ : Unit => hρ)) P))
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
        (fundamentalCircleLoop.map (A j.val).core.continuous))) = ⊤) :
    ∃ (B : {j : ι // j ≠ i} → FramedInteriorCircleTube (J n) P (n + 1)) (r s : ℝ),
      0 < r ∧ r < s ∧ (∀ j, s < (B j).radius) ∧
      Pairwise (fun j l => Disjoint (B j).tube.target (B l).tube.target) ∧
      ∃ (σ : {j : ι // j ≠ i} → P → ℝ) (hσ : ∀ j, Continuous (σ j)),
        (∀ j p v, ‖v‖ ≤ s → σ j ((B j).tube (p, v)) = ‖v‖) ∧
        (∀ j t, t ≤ s → σ j ⁻¹' Iio t = (B j).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) t)) ∧
        (∀ j, EqOn (σ j) (fun _ => s) (B j).tube.targetᶜ) ∧
        Nonempty (FramedCircleFamilySurgeryCover B r s (circleFamilySurgeryExterior r hσ) Y) := by
  classical
  let o := T₀.core 1
  let p := Path.refl o
  let w := transportedLoop p (fundamentalCircleLoop.map T₀.core.continuous)
  obtain ⟨A', κ, ⟨q, hq⟩, _, hκ, _, hRad', hDisj', τ, hτ, hR', hB', hOff', ⟨S'⟩⟩ :=
    exists_geometric_distinguished_relator_replacement hn q₀ hOrient A i ha hab hRad hDisj
      ρ hρ hRadius hBelow hOff S hNormal o w
  have hHom : (A' i).core.Homotopic T₀.core :=
    circle_homotopic_of_equal_transported_classes q p hq
  let r := κ * a
  let s := κ * b
  have hr : 0 < r := mul_pos hκ ha
  have hrs : r < s := mul_lt_mul_of_pos_left hab hκ
  let K := circleSurgeryCap n s
  let := circleSurgeryCapEuclideanChartedSpace n s
  let U₀ := circleFamilySurgeryExterior r (fun _ : Unit => hτ i)
  obtain ⟨C⟩ := hCancel (A' i) hHom r s hr hrs (hRad' i) (τ i) (hτ i)
    (hR' i) (hB' i s le_rfl)
  let I := {j : ι // j ≠ i}
  have hLift (j : I) := C.exists_transferred_extra_tube_with_cutoff hr hrs (fun _ => hRad' i)
    (fun _ => hOff' i) (A' j.val) (fun _ => hDisj' (Ne.symm j.property))
    (hRad' j.val) (τ j.val) (hτ j.val) (hR' j.val) (hB' j.val) (hOff' j.val)
  choose B σ hBR hσ hLeft hRight hCoord hRadiusB hBelowB hOffB hTargetB hCoreB using hLift
  have hDisjB : Pairwise (fun j l => Disjoint (B j).tube.target (B l).tube.target) := by
    intro j l hjl
    rw [hTargetB, hTargetB]
    apply disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact disjoint_left.mp (hDisj' (fun he' => hjl (Subtype.ext he'))) hx
      (C.exterior_injective he ▸ hy)
  have hFullPath := (framedCircleFamilyExterior_fundamentalGroup_bijective (by omega : 2 ≤ n)
    q₀ A' hDisj' hr hrs hRad' τ hτ hR' (fun j => hB' j s le_rfl) hOff').1
  let : PathConnectedSpace (circleFamilySurgeryExterior r hτ) := hFullPath
  let : Nonempty K := ⟨⟨(0, q₀), by change ‖(0 : ℂ)‖ < s; simpa using hr.trans hrs⟩⟩
  have hU₀ (x : M) : x ∈ U₀ ↔ r < τ i x := ⟨fun h => h (), fun h _ => h⟩
  have hCover (z : P) : z ∈ range C.exterior ∪ range (C.cap ()) := by
    rcases C.cover z with h | h
    · exact Or.inl h
    · obtain ⟨j, y, rfl⟩ := mem_iUnion.mp h
      cases j
      exact Or.inr (mem_range_self y)
  obtain ⟨T, _, _, _⟩ := exists_remaining_framed_family_surgery_cover A' i hr hrs hRad' τ hτ S' U₀ hU₀
    C.exterior (C.cap ()) C.exterior_injective (C.cap_injective ()) C.exterior_local (C.cap_local ())
    hCover (C.overlap ()) B σ hσ hLeft (fun j y => hRight j () y) hRadiusB hCoord
  exact ⟨B, r, s, hr, hrs, fun j => (hBR j).symm ▸ hRad' j.val, hDisjB,
    σ, hσ, hRadiusB, hBelowB, hOffB, ⟨T⟩⟩

end

end Uniruledness.AbelianCover
