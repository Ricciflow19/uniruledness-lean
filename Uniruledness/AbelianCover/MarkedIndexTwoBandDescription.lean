import Uniruledness.AbelianCover.MorseBandRegularCutFillings

import Uniruledness.AbelianCover.FiniteIndexTwoMarkedLevelSurgery
import Uniruledness.AbelianCover.MarkedRegularLevelDiffeomorphisms

/-! A consecutive band of index-two handles either is regular or has
an indexed exact framed surgery description at its original levels. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

private abbrev J (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := J ℝ

variable {I M : Type} [Fintype I] [DecidableEq I] [TopologicalSpace M]
  [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

/-- At any marked lower and upper atlases, a band with only index-two
critical points has either no critical points or a finite marked
family surgery with one member per actual critical point. -/
def HasMarkedIndexTwoBandDescription (f : M → ℝ) (l u : ℝ) : Prop :=
  ∀ (A₀ : RegularLevelAtlas (I := I) f l 6) (A₁ : RegularLevelAtlas (I := I) f u 6),
    letI := A₀.chartedSpace
    letI := A₁.chartedSpace
    ((∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x ≠ 0) ∧
      Nonempty ({x // f x = l} ≃ₘ^∞⟮J (Fin 6 → ℝ), J (Fin 6 → ℝ)⟯ {x // f x = u})) ∨
    ∃ (k : ℕ) (p : Fin (k + 1) → M),
      Injective p ∧ range p = {x | f x ∈ Icc l u ∧ mfderiv (J (I → ℝ)) R f x = 0} ∧
      HasFramedCircleFamilySurgeryBetweenMarkedLevels (ι := Fin (k + 1)) f l u A₀ A₁

set_option maxHeartbeats 7500000 in
/-- Enumerate the actual critical points between the regular marks,
then construct their simultaneous surgery on the marked lower level. -/
theorem exists_marked_index_two_band_description
    (f : M → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hCompact : ∀ l u, IsCompact (f ⁻¹' Icc l u))
    (hFinite : {x | mfderiv (J (I → ℝ)) R f x = 0}.Finite)
    (hDistinct : InjOn f {x | mfderiv (J (I → ℝ)) R f x = 0})
    (hMorse : ∀ x, mfderiv (J (I → ℝ)) R f x = 0 →
      IsUnit (morseHessianMatrix (centeredMorseCoordinateFunction (I := I) f x) 0).det)
    (hDim : Fintype.card I = 7) {l u : ℝ} (hlu : l < u)
    (hRegL : ∀ x, f x = l → mfderiv (J (I → ℝ)) R f x ≠ 0)
    (hRegU : ∀ x, f x = u → mfderiv (J (I → ℝ)) R f x ≠ 0)
    (hIndex : ∀ x, f x ∈ Icc l u → mfderiv (J (I → ℝ)) R f x = 0 →
      morseCriticalIndex (I := I) f x = 2) :
    HasMarkedIndexTwoBandDescription (I := I) f l u := by
  classical
  intro A₀ A₁
  let := A₀.chartedSpace
  let := A₁.chartedSpace
  let C := {x | f x ∈ Icc l u ∧ mfderiv (J (I → ℝ)) R f x = 0}
  by_cases h : C = ∅
  · have hReg (x : M) (hx : f x ∈ Icc l u) : mfderiv (J (I → ℝ)) R f x ≠ 0 := by
      intro hc
      exact (show x ∉ C from h.symm ▸ notMem_empty x) ⟨hx, hc⟩
    exact Or.inl ⟨hReg, exists_regularLevelDiffeomorph_of_compact_critical_free_height_band hf hCompact hFinite
      hlu.le hReg A₀ A₁⟩
  · have hC : C.Finite := hFinite.subset fun _ hx => hx.2
    let : Fintype C := hC.fintype
    let : Nonempty C := (nonempty_iff_ne_empty.mpr h).to_subtype
    let k := Fintype.card C - 1
    have hk : k + 1 = Fintype.card C := by
      have hc := Fintype.card_pos (α := C)
      dsimp [k]
      omega
    let E : Fin (k + 1) ≃ C := (finCongr hk).trans (Fintype.equivFin C).symm
    let p (i : Fin (k + 1)) := (E i).val
    have hp : Injective p := Subtype.val_injective.comp E.injective
    have hRange : range p = C := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact (E i).property
      · intro hx
        exact ⟨E.symm ⟨x, hx⟩, congrArg Subtype.val (E.apply_symm_apply ⟨x, hx⟩)⟩
    have hCrit (i : Fin (k + 1)) : mfderiv (J (I → ℝ)) R f (p i) = 0 := (E i).property.2
    obtain ⟨δ, hδ, hWindow⟩ := exists_closed_regular_height_window f hFinite l hRegL
    let a := l + min (δ / 2) ((u - l) / 2)
    let c := (l + a) / 2
    have hla : l < a := lt_add_of_pos_right _ (lt_min (half_pos hδ) (half_pos (sub_pos.mpr hlu)))
    have hau : a < u := by dsimp [a]; linarith [min_le_right (δ / 2) ((u - l) / 2)]
    have hlaδ : a < l + δ := by dsimp [a]; linarith [min_le_left (δ / 2) ((u - l) / 2)]
    have hVal (i : Fin (k + 1)) : f (p i) ∈ Ioo a u := by
      have hIn := (E i).property.1
      refine ⟨?_, hIn.2.lt_of_ne (fun he => hRegU (p i) he (hCrit i))⟩
      by_contra! hle
      exact hWindow (p i) ⟨by linarith [hIn.1], hle.trans hlaδ.le⟩ (hCrit i)
    refine Or.inr ⟨k, p, hp, hRange, ?_⟩
    exact exists_framed_circle_family_surgery_between_marked_index_two_levels f hf hCompact hFinite hDistinct
      hMorse hDim (show l < c from by dsimp [c]; linarith) (show c < a from by dsimp [c]; linarith)
      p hp hVal hCrit (fun i => hIndex (p i) (E i).property.1 (hCrit i))
      (fun x hx hc => hRange.symm ▸ (show x ∈ C from ⟨hx, hc⟩)) A₀ A₁

end

end Uniruledness.AbelianCover
