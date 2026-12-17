import Uniruledness.AbelianCover.GluedMorseHeightBands
import Uniruledness.AbelianCover.LocalDiffeomorphismOpenRange

/-! Levels wholly in one open piece keep their native smooth structures. -/

namespace Uniruledness.AbelianCover

open Function Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev J (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := 𝓘(ℝ, E)
private abbrev R := J ℝ

variable {I M N P : Type} [Fintype I] [DecidableEq I]
  [TopologicalSpace M] [ChartedSpace (I → ℝ) M] [IsManifold (J (I → ℝ)) ∞ M]
  [TopologicalSpace N] [ChartedSpace (I → ℝ) N] [IsManifold (J (I → ℝ)) ∞ N]
  [TopologicalSpace P] [ChartedSpace (I → ℝ) P] [IsManifold (J (I → ℝ)) ∞ P]

set_option maxHeartbeats 12000000 in
/-- If a level and its image are fully contained in identified open
pieces, the identification gives the exact regular-level diffeomorphism. -/
theorem exists_regularLevelDiffeomorph_from_open_piece
    {f : M → ℝ} {F : P → ℝ} {t : ℝ} {d : ℕ}
    (hDim : Fintype.card I = d + 1)
    (hf : ContMDiff (J (I → ℝ)) R ∞ f) (hF : ContMDiff (J (I → ℝ)) R ∞ F)
    (A : RegularLevelAtlas (I := I) f t d) (U : Opens M) (i : U → P)
    (hi : IsLocalDiffeomorph (J (I → ℝ)) (J (I → ℝ)) ∞ i) (hInj : Injective i)
    (hEq : ∀ x, F (i x) = f x.val)
    (hReg : ∀ x, f x = t → mfderiv (J (I → ℝ)) R f x ≠ 0)
    (hU : ∀ x, f x = t → x ∈ U)
    (hCov : ∀ z, F z = t → z ∈ range i) :
    ∃ B : RegularLevelAtlas (I := I) F t d,
      letI := A.chartedSpace
      letI := B.chartedSpace
      ∃ D : {x // f x = t} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {z // F z = t},
        ∀ x, (D x).val = i ⟨x.val, hU x.val x.property⟩ := by
  let f₀ (x : U) := f x.val
  have hReg' (z : P) (hz : F z = t) : mfderiv (J (I → ℝ)) R F z ≠ 0 := by
    obtain ⟨x, rfl⟩ := hCov z hz
    intro hCrit
    have hCrit₀ := (smoothHeight_critical_iff_in_localDiffeomorph_piece hEq hi hF x).mp hCrit
    have hCrit' := (smoothHeight_critical_iff_in_localDiffeomorph_piece (fun _ => rfl)
      (isLocalDiffeomorph_opensInclusion (I := J (I → ℝ)) U) hf x).mpr hCrit₀
    exact hReg x.val ((hEq x).symm.trans hz) hCrit'
  obtain ⟨B⟩ := exists_regularLevelAtlas F t d hDim hF hReg'
  let := A.chartedSpace
  let := B.chartedSpace
  let V := hi.image
  let E := IsLocalDiffeomorph.diffeomorphToOpenRange hi hInj
  let j (x : {x // f x = t}) : U := ⟨x.val, hU x.val x.property⟩
  let k (z : {z // F z = t}) : V := ⟨z.val, hCov z.val z.property⟩
  have hJ : ContMDiff (J (Fin d → ℝ)) (J (I → ℝ)) ∞ j :=
    (ContMDiff.subtypeVal_comp_iff U j).mp A.contMDiff_subtype_val
  have hK : ContMDiff (J (Fin d → ℝ)) (J (I → ℝ)) ∞ k :=
    (ContMDiff.subtypeVal_comp_iff V k).mp B.contMDiff_subtype_val
  let ψ (x : {x // f x = t}) : {z // F z = t} := ⟨i (j x), (hEq (j x)).trans x.property⟩
  have hEK (z : {z // F z = t}) : i (E.symm (k z)) = z.val :=
    congrArg Subtype.val (E.apply_symm_apply (k z))
  let η (z : {z // F z = t}) : {x // f x = t} :=
    ⟨(E.symm (k z)).val, (hEq _).symm.trans ((congrArg F (hEK z)).trans z.property)⟩
  refine ⟨B, ?_⟩
  let D : {x // f x = t} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {z // F z = t} := {
    toFun := ψ
    invFun := η
    left_inv := fun x => Subtype.ext (congrArg (fun u : U => u.val) (hInj (hEK (ψ x))))
    right_inv := fun z => Subtype.ext (hEK z)
    contMDiff_toFun := (B.contMDiff_into_iff (J (Fin d → ℝ)) ψ).mpr (hi.contMDiff.comp hJ)
    contMDiff_invFun := (A.contMDiff_into_iff (J (Fin d → ℝ)) η).mpr
      (contMDiff_subtype_val.comp (E.symm.contMDiff.comp hK)) }
  exact ⟨D, fun _ => rfl⟩

set_option maxHeartbeats 11000000 in
/-- Below the overlap the glued level is precisely the original lower level.
Above the overlap the glued level is precisely the original upper level. -/
theorem exists_gluedHeight_outer_diffeomorphisms
    (f : M → ℝ) (g : N → ℝ) (hf : ContMDiff (J (I → ℝ)) R ∞ f)
    (hg : ContMDiff (J (I → ℝ)) R ∞ g) {l u t₀ t₁ : ℝ} (hlu : l < u)
    (ht₀ : t₀ ≤ l) (ht₁ : u ≤ t₁) {d : ℕ} (hDim : Fintype.card I = d + 1)
    (A₀ : RegularLevelAtlas (I := I) f t₀ d) (A₁ : RegularLevelAtlas (I := I) g t₁ d)
    (hr₀ : ∀ x, f x = t₀ → mfderiv (J (I → ℝ)) R f x ≠ 0)
    (hr₁ : ∀ y, g y = t₁ → mfderiv (J (I → ℝ)) R g y ≠ 0) :
    let U := heightBandLowerOpen f hf.continuous u
    let V := heightBandUpperOpen g hg.continuous l
    ∀ (e : OpenPartialHomeomorph U V)
      (he : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e e.source)
      (hei : ContMDiffOn (J (I → ℝ)) (J (I → ℝ)) ∞ e.symm e.target),
      letI := openOverlapChartedSpace (E := I → ℝ) e
      letI := openOverlapGlue_isManifold e he hei
      ∀ (F : OpenOverlapGlue e → ℝ) (_hF : ContMDiff (J (I → ℝ)) R ∞ F)
        (_hLeft : ∀ x, F (openOverlapGlueInl e x) = f x.val)
        (_hRight : ∀ y, F (openOverlapGlueInr e y) = g y.val),
        ∃ (B₀ : RegularLevelAtlas (I := I) F t₀ d)
          (B₁ : RegularLevelAtlas (I := I) F t₁ d),
          letI := A₀.chartedSpace
          letI := A₁.chartedSpace
          letI := B₀.chartedSpace
          letI := B₁.chartedSpace
          ∃ (D₀ : {x // f x = t₀} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {z // F z = t₀})
            (D₁ : {y // g y = t₁} ≃ₘ^∞⟮J (Fin d → ℝ), J (Fin d → ℝ)⟯ {z // F z = t₁}),
            (∀ x, (D₀ x).val = openOverlapGlueInl e ⟨x.val, x.property.trans_lt (ht₀.trans_lt hlu)⟩) ∧
            ∀ y, (D₁ y).val = openOverlapGlueInr e ⟨y.val, (hlu.trans_le ht₁).trans_eq y.property.symm⟩ := by
  intro U V e he hei
  let := openOverlapChartedSpace (E := I → ℝ) e
  let := openOverlapGlue_isManifold e he hei
  intro F hF hLeft hRight
  obtain ⟨hi₀, hi₁⟩ := openOverlapGlue_isLocalDiffeomorph_inclusions e he hei
  have hCov₀ (z : OpenOverlapGlue e) (hz : F z = t₀) : z ∈ range (openOverlapGlueInl e) := by
    rcases openOverlapGlue_cover e z with hz₀ | ⟨y, rfl⟩
    · exact hz₀
    · rw [hRight] at hz
      exact ((ht₀.trans_lt y.property).ne hz.symm).elim
  have hCov₁ (z : OpenOverlapGlue e) (hz : F z = t₁) : z ∈ range (openOverlapGlueInr e) := by
    rcases openOverlapGlue_cover e z with ⟨x, rfl⟩ | hz₁
    · rw [hLeft] at hz
      exact ((x.property.trans_le ht₁).ne hz).elim
    · exact hz₁
  obtain ⟨B₀, D₀, hD₀⟩ := exists_regularLevelDiffeomorph_from_open_piece hDim hf hF A₀ U
    (openOverlapGlueInl e) hi₀ (openOverlapGlueInl_isOpenEmbedding e).injective
    hLeft hr₀ (fun _ hx => hx.trans_lt (ht₀.trans_lt hlu)) hCov₀
  obtain ⟨B₁, D₁, hD₁⟩ := exists_regularLevelDiffeomorph_from_open_piece hDim hg hF A₁ V
    (openOverlapGlueInr e) hi₁ (openOverlapGlueInr_isOpenEmbedding e).injective
    hRight hr₁ (fun _ hy => (hlu.trans_le ht₁).trans_eq hy.symm) hCov₁
  exact ⟨B₀, B₁, D₀, D₁, hD₀, hD₁⟩

end

end Uniruledness.AbelianCover
