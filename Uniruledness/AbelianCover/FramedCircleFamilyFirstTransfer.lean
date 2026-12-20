import Uniruledness.AbelianCover.FramedCircleFamilyCoverAfterOneSurgery
import Uniruledness.AbelianCover.CircleSurgeryWithPrescribedCutoff

/-! Transfer a finite family through a selected first circle surgery,
independently of the existence of a final simultaneous surgery cover. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M ι : Type} [Finite ι] [TopologicalSpace M] [T2Space M]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M]

set_option maxHeartbeats 12000000 in
/-- The other tubes and their cutoff functions transfer through the
retained piece of one surgery, including the exact tube coordinates. -/
theorem exists_transferred_framedCircleFamily_after_first_surgery
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1)) (i : ι)
    (hDisj : Pairwise (fun j k => Disjoint (A j).tube.target (A k).tube.target))
    {a b : ℝ} (hab : a < b) (hRad : ∀ j, b < (A j).radius)
    (ρ : ι → M → ℝ) (hρ : ∀ j, Continuous (ρ j))
    (hRadius : ∀ j p v, ‖v‖ ≤ b → ρ j ((A j).tube (p, v)) = ‖v‖)
    (hBelow : ∀ j u, u ≤ b → ρ j ⁻¹' Iio u = (A j).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) u))
    (hOff : ∀ j, EqOn (ρ j) (fun _ => b) (A j).tube.targetᶜ)
    (e : OpenPartialHomeomorph (⟨{x | a < ρ i x}, isOpen_lt continuous_const (hρ i)⟩ : Opens M)
      (circleSurgeryCap n b))
    (hES : e.source = {x | ρ i x.val < b})
    [ChartedSpace (Euc (n + 2)) (OpenOverlapGlue e)]
    (hL : IsLocalDiffeomorph (J n) (J n) ∞ (openOverlapGlueInl e)) :
    let U₀ : Opens M := ⟨{x | a < ρ i x}, isOpen_lt continuous_const (hρ i)⟩
    let K := circleSurgeryCap n b
    ∃ (B : {j : ι // j ≠ i} → FramedInteriorCircleTube (J n) (OpenOverlapGlue e) (n + 1))
      (σ : {j : ι // j ≠ i} → OpenOverlapGlue e → ℝ) (hσ : ∀ j, Continuous (σ j)),
      Pairwise (fun j k => Disjoint (B j).tube.target (B k).tube.target) ∧
      (∀ j, (B j).radius = (A j.val).radius) ∧
      (∀ j p v, ‖v‖ ≤ b → σ j ((B j).tube (p, v)) = ‖v‖) ∧
      (∀ j u, u ≤ b → σ j ⁻¹' Iio u = (B j).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) u)) ∧
      (∀ j, EqOn (σ j) (fun _ => b) (B j).tube.targetᶜ) ∧
      (∀ j z, z ∈ (A j.val).tube.source → ∃ x : U₀,
        x.val = (A j.val).tube z ∧ (B j).tube z = openOverlapGlueInl e x) ∧
      (∀ j (x : U₀), σ j (openOverlapGlueInl e x) = ρ j.val x.val) ∧
      (∀ j (y : K), σ j (openOverlapGlueInr e y) = b) := by
  intro U₀ K
  have hA (x : M) (hx : ρ i x < b) : x ∈ (A i).tube.target := by
    obtain ⟨z, hz, rfl⟩ := hBelow i b le_rfl ▸ (show x ∈ ρ i ⁻¹' Iio b from hx)
    exact (A i).tube.map_source ((A i).tube_source.symm ▸ ⟨hz.1, ball_subset_ball (hRad i).le hz.2⟩)
  have hKeep (j : {j : ι // j ≠ i}) : (A j.val).tube.target ⊆ U₀ := by
    intro x hx
    exact hab.trans_le (le_of_not_gt fun h => disjoint_left.mp (hDisj (Ne.symm j.property)) (hA x h) hx)
  have hMiss (j : {j : ι // j ≠ i}) (x : U₀) (hx : x ∈ e.source) : x.val ∉ (A j.val).tube.target :=
    fun h => disjoint_left.mp (hDisj (Ne.symm j.property)) (hA x.val (show x ∈ {x | ρ i x.val < b} from hES ▸ hx)) h
  have hTransfer (j : {j : ι // j ≠ i}) : ∃ (B : FramedInteriorCircleTube (J n) (OpenOverlapGlue e) (n + 1))
      (σ : OpenOverlapGlue e → ℝ),
      B.radius = (A j.val).radius ∧ Continuous σ ∧
      (∀ x : U₀, σ (openOverlapGlueInl e x) = ρ j.val x.val) ∧ (∀ y : K, σ (openOverlapGlueInr e y) = b) ∧
      (∀ z ∈ (A j.val).tube.source, ∃ x : U₀, x.val = (A j.val).tube z ∧ B.tube z = openOverlapGlueInl e x) ∧
      (∀ p v, ‖v‖ ≤ b → σ (B.tube (p, v)) = ‖v‖) ∧
      (∀ u ≤ b, σ ⁻¹' Iio u = B.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) u)) := by
    obtain ⟨B, σ, hRadB, hσ, hLeft, hRight, hCoords, hRadius', hBelow'⟩ :=
      exists_transferred_framed_circle_tube_with_prescribed_radial_cutoff (A j.val) U₀ (hKeep j) e hL
        (hMiss j) (hRad j.val) (ρ j.val) (hρ j.val) (hRadius j.val) (hBelow j.val) (hOff j.val)
    exact ⟨B, σ, hRadB, hσ, hLeft, hRight, hCoords, fun p v hv => (hRadius' p v hv).2,
      fun u hu => (hBelow' u hu).2⟩
  choose B σ hRadB hσ hLeft hRight hCoords hRadiusB hBelowB using hTransfer
  have hTargets (j : {j : ι // j ≠ i}) : (B j).tube.target =
      openOverlapGlueInl e '' (Subtype.val ⁻¹' (A j.val).tube.target : Set U₀) := by
    have hSrc : (B j).tube.source = (A j.val).tube.source := by
      rw [(B j).tube_source, (A j.val).tube_source, hRadB]
    ext y
    rw [← (B j).tube.image_source_eq_target, hSrc]
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, hx, he⟩ := hCoords j z hz
      exact ⟨x, show x.val ∈ (A j.val).tube.target from hx.symm ▸ (A j.val).tube.map_source hz, he.symm⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨x', hx', he⟩ := hCoords j _ ((A j.val).tube.map_target hx)
      have hEq : x' = x := Subtype.ext (hx'.trans ((A j.val).tube.right_inv hx))
      exact ⟨(A j.val).tube.symm x.val, (A j.val).tube.map_target hx, he.trans (congrArg _ hEq)⟩
  have hDisjB : Pairwise (fun j k => Disjoint (B j).tube.target (B k).tube.target) := by
    intro j k hjk
    rw [hTargets, hTargets]
    apply disjoint_left.mpr
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy := (openOverlapGlueInl_isOpenEmbedding e).injective he
    exact disjoint_left.mp (hDisj (fun h => hjk (Subtype.ext h))) hx (hxy ▸ hy)
  have hOffB (j : {j : ι // j ≠ i}) : EqOn (σ j) (fun _ => b) (B j).tube.targetᶜ := by
    intro z hz
    rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · rw [hLeft]
      exact hOff j.val (fun hx => hz (hTargets j ▸ ⟨x, hx, rfl⟩))
    · exact hRight j y
  exact ⟨B, σ, hσ, hDisjB, hRadB, hRadiusB, hBelowB, hOffB, hCoords, hLeft, hRight⟩

end

end Uniruledness.AbelianCover
