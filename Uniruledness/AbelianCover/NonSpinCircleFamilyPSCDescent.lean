import Uniruledness.AbelianCover.NonSpinCircleSurgeryPSCDescent
import Uniruledness.AbelianCover.SequentialFramedCircleFamilyStep
import Uniruledness.AbelianCover.SingleFramedCircleSurgeryCover
import Uniruledness.AbelianCover.SimplyConnectedMarkedCircleSurgery

/-! The odd tangent sphere and simple connectivity survive each
forward circle surgery, allowing PSC to descend over a finite
family of actual marked framed circle surgeries. -/

namespace Uniruledness.AbelianCover

open Function Metric Module Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev H := 𝓘(ℝ, Euc 6)
private abbrev Belt := sphere (0 : Euc 5) 1

variable {I Y : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [Nonempty Y]
  [ChartedSpace (Euc 6) Y] [IsManifold H ∞ Y]

set_option maxHeartbeats 22500000 in
set_option synthInstance.maxHeartbeats 1100000 in
/-- A finite exact framed circle surgery family on a simply
connected six-manifold with an odd tangent sphere preserves the
ability to transfer PSC backwards from its final marked result. -/
theorem FramedCircleFamilySurgeryCover.psc_descent_of_unframed_tangent_sphere_family
    {ι M : Type} [Finite ι] [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SimplyConnectedSpace M] [LocallyPathConnectedSpace M]
    [ChartedSpace (Euc 6) M] [IsManifold H ∞ M]
    (k : ℕ) (hk : Nat.card ι = k)
    (hOdd : HasUnframedTangentSphere (V := Euc 6) (W := M) I)
    (hDim : finrank ℝ (Euc 6) = Fintype.card I)
    (hI : 3 ≤ Fintype.card I) (u : sphere (0 : EuclideanSpace ℝ I) 1)
    (A : ι → FramedInteriorCircleTube H M 5)
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (ρ : ι → M → ℝ) (hρ : ∀ i, Continuous (ρ i))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i s, s ≤ b → ρ i ⁻¹' Iio s = (A i).tube '' (univ ×ˢ ball (0 : Euc 5) s))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ)
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hY : HasEuclideanSixPSC Y) : HasEuclideanSixPSC M := by
  classical
  induction k using Nat.strong_induction_on generalizing ι M with
  | ind k ih =>
    by_cases hEmpty : IsEmpty ι
    · let := hEmpty
      let U := circleFamilySurgeryExterior a hρ
      let d (x : M) : U := ⟨x, fun i => isEmptyElim i⟩
      have hd : IsLocalDiffeomorph H H ∞ d :=
        isLocalDiffeomorph_to_opens (Diffeomorph.refl H M ∞).isLocalDiffeomorph U (fun x => (d x).property)
      let F := S.exterior ∘ d
      have hF : IsLocalDiffeomorph H H ∞ F :=
        fun x => (hd x).comp _ _ (S.exterior_local (d x))
      have hInj : Injective F := S.exterior_injective.comp (fun _ _ h => congrArg Subtype.val h)
      have hSurj : Surjective F := by
        intro y
        rcases S.cover y with ⟨x, hx⟩ | hy
        · exact ⟨x.val, hx⟩
        · obtain ⟨i, _⟩ := mem_iUnion.mp hy
          exact isEmptyElim i
      exact hY.of_diffeomorph (hF.diffeomorphOfBijective ⟨hInj, hSurj⟩)
    · let : Nonempty ι := not_isEmpty_iff.mp hEmpty
      let := Fintype.ofFinite ι
      let i : ι := Classical.choice inferInstance
      let q : Belt := ⟨EuclideanSpace.single (0 : Fin 5) 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩
      let := circleSurgeryCapEuclideanChartedSpace 4 b
      let := circleSurgeryCap_isManifold 4 b
      obtain ⟨e, he, hei, hCompact, hHaus, hES, hET, hGraph, hTransfer⟩ :=
        exists_first_step_of_framed_circle_family_surgery A i hDisj q ha hab hRad ρ hρ hRadius hBelow hOff S
      let W := OpenOverlapGlue e
      let := openOverlapChartedSpace (E := Euc 6) e
      let := openOverlapGlue_isManifold e he hei
      let : CompactSpace W := hCompact
      let : T2Space W := hHaus
      obtain ⟨S₀⟩ := exists_single_framedCircleSurgeryCover_of_gluing (A i)
        (ρ i) (hρ i) e he hei (Diffeomorph.refl H W ∞) hGraph
      let : SimplyConnectedSpace W := S₀.simplyConnected_of_single_circle_surgery
        (by decide : 2 ≤ 4) q (A i) ha hab (hRad i) (ρ i) (hρ i) (hRadius i)
        (hBelow i b le_rfl) (hOff i)
      let : LocallyPathConnectedSpace W := ChartedSpace.locallyPathConnectedSpace (Euc 6) W
      have hDisj₀ : Pairwise (fun j k : Unit => Disjoint (A i).tube.target (A i).tube.target) :=
        fun j k h => (h (Subsingleton.elim j k)).elim
      let U := circleFamilySurgeryExterior a (fun _ : Unit => hρ i)
      let : SimplyConnectedSpace U := framedCircleFamilyExterior_simplyConnected
        (by decide : 2 ≤ 4) q (fun _ : Unit => A i) hDisj₀ ha hab (fun _ => hRad i)
        (fun _ => ρ i) (fun _ => hρ i) (fun _ => hRadius i) (fun _ => hBelow i b le_rfl) (fun _ => hOff i)
      let x₀ : U := Classical.choice inferInstance
      have hSurj := (framedCircleFamilyExterior_homotopyGroup_bijective (N := Fin 2)
        (by decide : Fintype.card (Fin 2) + 1 < 4 + 1)
        (fun _ : Unit => A i) hDisj₀ ha hab (fun _ => hRad i) (fun _ => ρ i) (fun _ => hρ i)
        (fun _ => hRadius i) (fun _ => hBelow i b le_rfl) (fun _ => hOff i) x₀).surjective
      have hOddW := hOdd.of_openEmbedding_surjective_secondHomotopy hDim hDim hI u
        U S₀.exterior S₀.exterior_local S₀.exterior_injective x₀ hSurj
      obtain ⟨B, σ, hσ, hDisjB, hRadB, hRadiusB, hBelowB, hOffB, _, _, _, T, _, _, _⟩ := hTransfer
      have hCard : Nat.card {j : ι // j ≠ i} < k := by
        rw [← hk, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)
      have hW : HasEuclideanSixPSC W :=
        ih (Nat.card {j : ι // j ≠ i}) hCard (M := W) rfl hOddW
          B hDisjB (fun j => (hRadB j).symm ▸ hRad j.val) σ hσ hRadiusB hBelowB hOffB T
      exact S₀.psc_descent_of_unframed_tangent_sphere (A i) ha hab (hRad i) (ρ i) (hρ i)
        (hRadius i) (hBelow i b le_rfl) (hOff i) hOdd hDim hI u hW

end

end Uniruledness.AbelianCover
