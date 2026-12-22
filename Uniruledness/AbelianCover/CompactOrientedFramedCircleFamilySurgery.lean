import Uniruledness.AbelianCover.FramedCircleFamilyFirstTransfer
import Uniruledness.AbelianCover.FramedCircleFamilyCoverComposition
import Uniruledness.AbelianCover.OrientedCircleSurgeryCap
import Uniruledness.AbelianCover.PositiveJacobianInterior

/-! A finite disjoint collection of framed circle surgeries can
be realized on a compact oriented smooth manifold, retaining
its common exterior and all marked cap attachments. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {n : ℕ}

set_option maxHeartbeats 18000000 in
set_option synthInstance.maxHeartbeats 500000 in
/-- Realize a disjoint family by successively attaching its caps,
and carry their exact marked overlaps to one compact oriented result. -/
theorem exists_compact_oriented_framedCircleFamily_surgery
    {ι M : Type} [Finite ι] [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (Euc (n + 2)) M] [IsManifold (J n) ∞ M]
    (k : ℕ) (hk : Nat.card ι = k)
    (hn : 0 < n) (q₀ : sphere (0 : Euc (n + 1)) 1)
    (hOrient : PositiveJacobianAtlas (J n) M)
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1))
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hRad : ∀ j, b < (A j).radius)
    (ρ : ι → M → ℝ) (hρ : ∀ j, Continuous (ρ j))
    (hRadius : ∀ j p v, ‖v‖ ≤ b → ρ j ((A j).tube (p, v)) = ‖v‖)
    (hBelow : ∀ j u, u ≤ b → ρ j ⁻¹' Iio u = (A j).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) u))
    (hOff : ∀ j, EqOn (ρ j) (fun _ => b) (A j).tube.targetᶜ) :
    ∃ (Y : Type) (tY : TopologicalSpace Y),
      letI := tY
      ∃ (_ : T2Space Y) (_ : CompactSpace Y) (cY : ChartedSpace (Euc (n + 2)) Y),
        letI := cY
        ∃ (_ : IsManifold (J n) ∞ Y), PositiveJacobianAtlas (J n) Y ∧
          Nonempty (FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y) := by
  classical
  induction k using Nat.strong_induction_on generalizing ι M with
  | ind k ih =>
    by_cases hEmpty : IsEmpty ι
    · let := hEmpty
      let U := circleFamilySurgeryExterior a hρ
      let S : FramedCircleFamilySurgeryCover A a b U M :=
        { exterior := Subtype.val
          cap := fun i => isEmptyElim i
          exterior_injective := Subtype.val_injective
          cap_injective := fun i => isEmptyElim i
          exterior_local := isLocalDiffeomorph_opensInclusion (I := J n) U
          cap_local := fun i => isEmptyElim i
          overlap := fun i => isEmptyElim i
          disjoint_caps := fun {i} => isEmptyElim i
          cover := fun x => Or.inl ⟨⟨x, fun i => isEmptyElim i⟩, rfl⟩ }
      exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hOrient, ⟨S⟩⟩
    · let : Nonempty ι := not_isEmpty_iff.mp hEmpty
      let := Fintype.ofFinite ι
      let i : ι := Classical.choice inferInstance
      let U₀ : Opens M := ⟨{x | a < ρ i x}, isOpen_lt continuous_const (hρ i)⟩
      let K := circleSurgeryCap n b
      let := circleSurgeryCapEuclideanChartedSpace n b
      let := circleSurgeryCap_isManifold n b
      obtain ⟨e, hES, hET, hSwap, _, hPolar, he, hei, hC, hT2, hL⟩ :=
        exists_framedCircleSurgery_of_prescribed_cutoff (A i) q₀ ha hab (hRad i)
          (ρ i) (hρ i) (hRadius i) (hBelow i b le_rfl)
      let := hC
      let := hT2
      let cW₀ := openOverlapChartedSpace (E := Euc (n + 2)) e
      let := cW₀
      let := openOverlapGlue_isManifold e he hei
      have hR := (openOverlapGlue_isLocalDiffeomorph_inclusions e he hei).2
      have hGraph := framedCircleSurgery_overlap_iff_annulusRel (A i) ha (hRad i) (ρ i) (hρ i)
        (hRadius i) e hES hSwap hPolar
      obtain ⟨cap₁, hCap₁, hW₁, hO, D, hD⟩ := exists_oriented_circleSurgery_glue_atlas hn
        (positiveJacobianAtlas_opens hOrient U₀) ha hab q₀ e hET he hei
      let cW : ChartedSpace (Euc (n + 2)) (OpenOverlapGlue e) := by
        let := cap₁
        exact openOverlapChartedSpace (E := Euc (n + 2)) e
      let := cW
      let := hW₁
      let := circleSurgeryCapEuclideanChartedSpace n b
      have hDLocal := @Diffeomorph.isLocalDiffeomorph _ _ _ _ _ _ _ _ _ _ _ _ (J n) (J n) (OpenOverlapGlue e) _ cW₀ (OpenOverlapGlue e) _ cW ∞ D
      have hL' : IsLocalDiffeomorph (J n) (J n) ∞ (openOverlapGlueInl e) := by
        have hComp : IsLocalDiffeomorph (J n) (J n) ∞ (fun x => D (openOverlapGlueInl e x)) :=
          fun x => @IsLocalDiffeomorphAt.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (J n) (J n) (J n) U₀ _ _ (OpenOverlapGlue e) _ cW₀ (OpenOverlapGlue e) _ cW ∞ _ x (hL x) _ (hDLocal (openOverlapGlueInl e x))
        exact (funext (fun x => hD (openOverlapGlueInl e x))) ▸ hComp
      have hR' : IsLocalDiffeomorph (J n) (J n) ∞ (openOverlapGlueInr e) := by
        have hComp : IsLocalDiffeomorph (J n) (J n) ∞ (fun y => D (openOverlapGlueInr e y)) :=
          fun y => @IsLocalDiffeomorphAt.comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (J n) (J n) (J n) K _ (circleSurgeryCapEuclideanChartedSpace n b) (OpenOverlapGlue e) _ cW₀ (OpenOverlapGlue e) _ cW ∞ _ y (hR y) _ (hDLocal (openOverlapGlueInr e y))
        exact (funext (fun y => hD (openOverlapGlueInr e y))) ▸ hComp
      obtain ⟨B, σ, hσ, hDisjB, hRadB, hRadiusB, hBelowB, hOffB, hCoords, hLeft, hRight⟩ :=
        exists_transferred_framedCircleFamily_after_first_surgery A i hDisj hab hRad ρ hρ hRadius
          hBelow hOff e hES hL'
      have hCard : Nat.card {j : ι // j ≠ i} < k := by
        rw [← hk, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        exact Fintype.card_subtype_lt (x := i) (not_not_intro rfl)
      obtain ⟨Y, tY, hTY, hCY, cY, hMY, hOY, ⟨T⟩⟩ :=
        ih (Nat.card {j : ι // j ≠ i}) hCard (M := OpenOverlapGlue e) rfl hO
          B hDisjB (fun j => (hRadB j).symm ▸ hRad j.val) σ hσ hRadiusB hBelowB hOffB
      let := tY
      let := cY
      obtain ⟨S, _, _, _⟩ := exists_composed_framedCircleFamilySurgeryCover A i ha hab hRad ρ hρ U₀
        (fun _ => Iff.rfl) (openOverlapGlueInl e) (openOverlapGlueInr e)
        (openOverlapGlueInl_isOpenEmbedding e).injective (openOverlapGlueInr_isOpenEmbedding e).injective
        hL' hR' (openOverlapGlue_cover e) (fun x y => (openOverlapGlueInl_eq_inr_iff e x y).trans (hGraph x y))
        B σ hσ hLeft hRight hRadiusB hCoords T
      exact ⟨Y, tY, hTY, hCY, cY, hMY, hOY, ⟨S⟩⟩

end

end Uniruledness.AbelianCover
