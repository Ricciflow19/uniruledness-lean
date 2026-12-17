import Uniruledness.AbelianCover.SplitCoverPointLabels

/-!
# Compare local sheet labels by their lifts of the generic point
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

universe u

variable {U X Y W : Scheme.{u}} {I : Type u}
variable {j : U ⟶ X} {p : Y ⟶ X}

/-- The inclusion of a labelled local sheet, viewed over the ambient base. -/
noncomputable def splitCoverChartSheet (e : pullback j p ≅ ∐ fun _ : I => U)
    (i : I) : U ⟶ Y :=
  Sigma.ι (fun _ : I => U) i ≫ e.inv ≫ pullback.snd j p

@[reassoc]
theorem splitCoverChartSheet_comp (e : pullback j p ≅ ∐ fun _ : I => U)
    (he : ∀ i : I, Sigma.ι _ i ≫ e.inv ≫ pullback.fst j p = 𝟙 U) (i : I) :
    splitCoverChartSheet e i ≫ p = j := by
  calc
    splitCoverChartSheet e i ≫ p =
        (Sigma.ι (fun _ : I => U) i ≫ e.inv ≫ pullback.fst j p) ≫ j := by
      simp only [splitCoverChartSheet, Category.assoc, pullback.condition]
    _ = j := by rw [he, Category.id_comp]

set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem splitCoverLifts_bijective [Nonempty W]
    (hLabel : ∀ t : W ⟶ ∐ fun _ : I => U,
      ∃! i : I, t = (t ≫ Sigma.desc (fun _ : I => 𝟙 U)) ≫ Sigma.ι (fun _ : I => U) i)
    (e : pullback j p ≅ ∐ fun _ : I => U)
    (he : ∀ i : I, Sigma.ι _ i ≫ e.inv ≫ pullback.fst j p = 𝟙 U)
    (d : W ⟶ X) (dU : W ⟶ U) (hdU : dU ≫ j = d) :
    Function.Bijective (fun i : I =>
      (⟨dU ≫ splitCoverChartSheet e i,
        by rw [Category.assoc, splitCoverChartSheet_comp e he, hdU]⟩ :
        {a : W ⟶ Y // a ≫ p = d})) := by
  let F : I → Scheme.{u} := fun _ => U
  let f (i : I) : W ⟶ pullback j p := dU ≫ Sigma.ι F i ≫ e.inv
  have hF (i : I) : f i ≫ pullback.fst j p = dU := by
    simp only [f, Category.assoc]
    change dU ≫ (Sigma.ι (fun _ : I => U) i ≫ e.inv ≫ pullback.fst j p) = dU
    rw [he, Category.comp_id]
  have hS (i : I) : f i ≫ pullback.snd j p = dU ≫ splitCoverChartSheet e i := by
    simp only [f, F, splitCoverChartSheet, Category.assoc]
  constructor
  · intro i k hik
    have h : f i = f k := by
      apply pullback.hom_ext
      · rw [hF, hF]
      · rw [hS, hS]
        exact congrArg Subtype.val hik
    have h' : dU ≫ Sigma.ι F i = dU ≫ Sigma.ι F k := by
      simpa only [f, Category.assoc, Iso.inv_hom_id, Category.comp_id] using
        congrArg (fun l : W ⟶ pullback j p => l ≫ e.hom) h
    let w : W := Classical.choice inferInstance
    have h'' : (⟨i, dU w⟩ : Σ i, F i) = ⟨k, dU w⟩ :=
      (sigmaMk F).injective (by
        simpa only [sigmaMk_mk, Scheme.Hom.comp_apply] using
          congrArg (fun l : W ⟶ ∐ F => l w) h')
    exact congrArg Sigma.fst h''
  · intro a
    let l := pullback.lift dU a.val (hdU.trans a.property.symm)
    let π := Sigma.desc (fun _ : I => 𝟙 U)
    have hπ : e.inv ≫ pullback.fst j p = π := by
      apply Sigma.hom_ext
      intro i
      rw [he]
      simp [π]
    have hProj : (l ≫ e.hom) ≫ π = dU := by
      rw [← hπ, Category.assoc, Iso.hom_inv_id_assoc]
      exact pullback.lift_fst ..
    obtain ⟨i, hi, _⟩ := hLabel (l ≫ e.hom)
    change l ≫ e.hom = ((l ≫ e.hom) ≫ π) ≫ Sigma.ι F i at hi
    rw [hProj] at hi
    have hi' : l = f i := by
      apply (cancel_mono e.hom).mp
      simpa only [f, Category.assoc, Iso.inv_hom_id, Category.comp_id] using hi
    refine ⟨i, Subtype.ext ?_⟩
    change dU ≫ splitCoverChartSheet e i = a.val
    rw [← hS, ← hi']
    exact pullback.lift_snd ..

/-- On every split chart containing a one-point source, local sheet labels
are canonically in bijection with the lifts of this source to the cover. -/
theorem splitCoverGenericLifts_bijective [Unique W]
    (e : pullback j p ≅ ∐ fun _ : I => U)
    (he : ∀ i : I, Sigma.ι _ i ≫ e.inv ≫ pullback.fst j p = 𝟙 U)
    (d : W ⟶ X) (dU : W ⟶ U) (hdU : dU ≫ j = d) :
    Function.Bijective (fun i : I =>
      (⟨dU ≫ splitCoverChartSheet e i,
        by rw [Category.assoc, splitCoverChartSheet_comp e he, hdU]⟩ :
        {a : W ⟶ Y // a ≫ p = d})) :=
  splitCoverLifts_bijective (existsUnique_splitCoverPointLabel I) e he d dU hdU

/-- When the base change splits over an integral scheme, every
global lift is exactly one of the labelled sheets. -/
theorem splitCoverIntegralLifts_bijective [IsIntegral U]
    (e : pullback j p ≅ ∐ fun _ : I => U)
    (he : ∀ i : I, Sigma.ι _ i ≫ e.inv ≫ pullback.fst j p = 𝟙 U) :
    Function.Bijective (fun i : I =>
      (⟨splitCoverChartSheet e i, splitCoverChartSheet_comp e he i⟩ : {a : U ⟶ Y // a ≫ p = j})) := by
  simpa only [Category.id_comp] using
    splitCoverLifts_bijective (existsUnique_splitCoverIntegralLabel I) e he j (𝟙 U) (Category.id_comp j)

end Uniruledness.AbelianCover
