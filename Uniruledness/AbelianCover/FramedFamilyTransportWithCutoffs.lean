import Uniruledness.AbelianCover.FramedCircleFamilyCoverTransport

/-! Transport an exact circle surgery together with the full cutoff
data along diffeomorphisms of either marked end. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {X X' Y Y' ι : Type} [Finite ι] [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y'] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) X] [ChartedSpace (Euc (n + 2)) X']
  [ChartedSpace (Euc (n + 2)) Y] [ChartedSpace (Euc (n + 2)) Y']

set_option maxHeartbeats 5000000 in
/-- The exterior cutoff, all framed tube coordinates, and the cap
cover are transported simultaneously along the two identifications. -/
theorem exists_transported_framed_circle_family_with_cutoffs
    (A : ι → FramedInteriorCircleTube (J n) X (n + 1))
    {a b : ℝ} (hRad : ∀ i, b < (A i).radius)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    (ρ : ι → X → ℝ) (hρ : ∀ i, Continuous (ρ i))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i t, t ≤ b → ρ i ⁻¹' Iio t = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) t))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (D : X' ≃ₘ^∞⟮J n, J n⟯ X) (E : Y ≃ₘ^∞⟮J n, J n⟯ Y') :
    ∃ (B : ι → FramedInteriorCircleTube (J n) X' (n + 1)),
      (∀ i, b < (B i).radius) ∧ Pairwise (fun i j => Disjoint (B i).tube.target (B j).tube.target) ∧
      ∃ (σ : ι → X' → ℝ) (hσ : ∀ i, Continuous (σ i)),
        (∀ i p v, ‖v‖ ≤ b → σ i ((B i).tube (p, v)) = ‖v‖) ∧
        (∀ i t, t ≤ b → σ i ⁻¹' Iio t = (B i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) t)) ∧
        (∀ i, EqOn (σ i) (fun _ => b) (B i).tube.targetᶜ) ∧
        Nonempty (FramedCircleFamilySurgeryCover B a b (circleFamilySurgeryExterior a hσ) Y') := by
  let B (i : ι) := (A i).map_to_diffeomorph D.symm
  let σ (i : ι) := ρ i ∘ D
  have hσ (i : ι) : Continuous (σ i) := (hρ i).comp D.continuous
  have hCoord (i : ι) (z : Circle × Euc (n + 1)) : D ((B i).tube z) = (A i).tube z :=
    D.apply_symm_apply _
  have hTarget (i : ι) : (B i).tube.target = D ⁻¹' (A i).tube.target := by
    ext x
    rw [← (B i).tube.image_source_eq_target, ← (A i).tube.image_source_eq_target]
    have hSrc : (B i).tube.source = (A i).tube.source := by
      rw [(B i).tube_source, (A i).tube_source]
      rfl
    rw [hSrc]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hCoord i z).symm⟩
    · rintro ⟨z, hz, he⟩
      exact ⟨z, hz, D.injective ((hCoord i z).trans he)⟩
  have hDisj' : Pairwise (fun i j => Disjoint (B i).tube.target (B j).tube.target) := by
    intro i j hij
    rw [hTarget, hTarget]
    exact (hDisj hij).preimage D
  have hR (i : ι) (p : Circle) (v : Euc (n + 1)) (hv : ‖v‖ ≤ b) :
      σ i ((B i).tube (p, v)) = ‖v‖ :=
    (congrArg (ρ i) (hCoord i (p, v))).trans (hRadius i p v hv)
  have hBelow' (i : ι) (v : ℝ) (hv : v ≤ b) :
      σ i ⁻¹' Iio v = (B i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) v) := by
    ext x
    change D x ∈ ρ i ⁻¹' Iio v ↔ _
    rw [hBelow i v hv]
    constructor
    · rintro ⟨z, hz, he⟩
      exact ⟨z, hz, D.injective ((hCoord i z).trans he)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hCoord i z).symm⟩
  have hOff' (i : ι) : EqOn (σ i) (fun _ => b) (B i).tube.targetᶜ := by
    rw [hTarget]
    intro x hx
    exact hOff i hx
  obtain ⟨S', _, _⟩ := exists_mapped_framed_circle_family_surgery_cover A B D E hCoord
    (circleFamilySurgeryExterior a hρ) (circleFamilySurgeryExterior a hσ) (fun _ => Iff.rfl) S
  exact ⟨B, hRad, hDisj', σ, hσ, hR, hBelow', hOff', ⟨S'⟩⟩

end

end Uniruledness.AbelianCover
