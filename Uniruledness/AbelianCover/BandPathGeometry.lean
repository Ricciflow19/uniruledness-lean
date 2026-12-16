import Uniruledness.AbelianCover.EmbeddedBandWithEndCollars
import Uniruledness.AbelianCover.RelatorSlideAlongBand

/-! The sides of an embedded band realize the relator slide.
A relative adjustment of the band preserves its connector classes. -/

namespace Uniruledness.AbelianCover

open Function Set Topology Path.Homotopic.Quotient
open scoped unitInterval

noncomputable section

variable {M : Type*} [TopologicalSpace M]

/-- A point of the band with the transverse coordinate
rescaled from the unit interval. -/
def bandPoint (t s : I) : bandRectangle 0 1 :=
  ⟨bandCoordinates.symm (t.val, 2 * s.val - 1), by
    change bandCoordinates (bandCoordinates.symm (t.val, 2 * s.val - 1)) ∈
      Icc 0 1 ×ˢ Icc (-1) 1
    rw [bandCoordinates.apply_symm_apply]
    exact ⟨t.property, by constructor <;> linarith [s.property.1, s.property.2]⟩⟩

theorem continuous_bandPoint : Continuous (fun z : I × I => bandPoint z.1 z.2) := by
  apply Continuous.subtype_mk
  exact bandCoordinates.symm.continuous.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk
      ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).sub continuous_const))

/-- A track running from the initial to the terminal end of the band. -/
def bandLongitudinalPath (f : C(bandRectangle 0 1, M)) (s : I) :
    Path (f (bandPoint 0 s)) (f (bandPoint 1 s)) where
  toFun t := f (bandPoint t s)
  continuous_toFun := f.continuous.comp (continuous_bandPoint.comp (continuous_id.prodMk continuous_const))
  source' := rfl
  target' := rfl

/-- The transverse arc at a given longitudinal coordinate. -/
def bandTransversePath (f : C(bandRectangle 0 1, M)) (t : I) :
    Path (f (bandPoint t 0)) (f (bandPoint t 1)) where
  toFun s := f (bandPoint t s)
  continuous_toFun := f.continuous.comp (continuous_bandPoint.comp (continuous_const.prodMk continuous_id))
  source' := rfl
  target' := rfl

/-- The band is the homotopy between its two attaching arcs. -/
def bandTransverseHomotopy (f : C(bandRectangle 0 1, M)) :
    (bandTransversePath f 0).toContinuousMap.Homotopy (bandTransversePath f 1).toContinuousMap where
  toFun z := f (bandPoint z.1 z.2)
  continuous_toFun := f.continuous.comp continuous_bandPoint
  map_zero_left _ := rfl
  map_one_left _ := rfl

private theorem bandPoint_first_mem (s : I) :
    (bandPoint 0 s).val ∈ bandRectangle 0 (1 / 8) := by
  change bandCoordinates (bandCoordinates.symm ((0 : I).val, 2 * s.val - 1)) ∈
    Icc 0 (1 / 8) ×ˢ Icc (-1) 1
  rw [bandCoordinates.apply_symm_apply]
  exact ⟨⟨le_rfl, by norm_num⟩, by constructor <;> linarith [s.property.1, s.property.2]⟩

private theorem bandPoint_last_mem (s : I) :
    (bandPoint 1 s).val ∈ bandRectangle (7 / 8) 1 := by
  change bandCoordinates (bandCoordinates.symm ((1 : I).val, 2 * s.val - 1)) ∈
    Icc (7 / 8) 1 ×ˢ Icc (-1) 1
  rw [bandCoordinates.apply_symm_apply]
  exact ⟨⟨by norm_num, le_rfl⟩, by constructor <;> linarith [s.property.1, s.property.2]⟩

/-- The approximating band keeps the relative class of
every longitudinal path, including its central connector. -/
theorem bandLongitudinalPath_homotopic_of_relative_collars
    {f g : C(bandRectangle 0 1, M)}
    (H : f.HomotopyRel g (Subtype.val ⁻¹' (bandRectangle 0 (1 / 8) ∪ bandRectangle (7 / 8) 1)))
    (s : I) :
    (bandLongitudinalPath f s).Homotopic
      ((bandLongitudinalPath g s).cast
        (H.fst_eq_snd (Or.inl (bandPoint_first_mem s)))
        (H.fst_eq_snd (Or.inr (bandPoint_last_mem s)))) := by
  refine ⟨{
    toFun := fun z => H (z.1, bandPoint z.2 s)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk
      (continuous_bandPoint.comp (continuous_snd.prodMk continuous_const)))
    map_zero_left := fun t => H.apply_zero (bandPoint t s)
    map_one_left := fun t => H.apply_one (bandPoint t s)
    prop' := ?_ }⟩
  intro t v hv
  rcases (show v = 0 ∨ v = 1 by simpa only [mem_insert_iff, mem_singleton_iff] using hv) with h | h
  · exact h ▸ H.prop t (bandPoint 0 s) (Or.inl (bandPoint_first_mem s))
  · exact h ▸ H.prop t (bandPoint 1 s) (Or.inr (bandPoint_last_mem s))

/-- The elementary geometric replacement furnished by the four
sides of the band acts as a relator slide. -/
theorem relatorSlide_of_parametrized_band
    (f : C(bandRectangle 0 1, M))
    (pRest : Path (f (bandPoint 0 1)) (f (bandPoint 0 0)))
    (qRest : Path (f (bandPoint 1 1)) (f (bandPoint 1 0)))
    (rels : Set (FundamentalGroup M (f (bandPoint 0 0))))
    (u : Path (f (bandPoint 0 0)) (f (bandPoint 1 0)))
    (hRetained : transportedLoop u ((bandTransversePath f 1).trans qRest) ∈ rels) :
    RelatorSlide rels (FundamentalGroup.fromPath (mk ((bandTransversePath f 0).trans pRest)))
      (FundamentalGroup.fromPath (mk (handleSlideLoop pRest qRest
        (bandLongitudinalPath f 0) (bandLongitudinalPath f 1)))) :=
  relatorSlide_of_band (bandTransversePath f 0) pRest (bandTransversePath f 1) qRest
    (bandTransverseHomotopy f) (bandLongitudinalPath f 0) (bandLongitudinalPath f 1)
    (fun _ => rfl) (fun _ => rfl) rels u hRetained

end

end Uniruledness.AbelianCover
