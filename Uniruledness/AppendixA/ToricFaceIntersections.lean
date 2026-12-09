import Uniruledness.AppendixA.ToricOpens

/-!
# Intersections of arbitrary toric face charts

The intersection rule for maximal charts also applies to smaller faces.
It identifies the inverse-image opens used in triple overlaps.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u
variable (R : Type u) [CommRing R]

/-- A face map with both faces regarded as objects of the fan diagram. -/
noncomputable def fanFaceMap {s t : FanFace} (h : s ≤ t) : faceScheme R s.val ⟶ faceScheme R t.val :=
  (fanDiagram R).map (homOfLE h)

instance fanFaceMap_isOpenImmersion {s t : FanFace} (h : s ≤ t) : IsOpenImmersion (fanFaceMap R h) :=
  inferInstanceAs (IsOpenImmersion ((fanDiagram R).map (homOfLE h)))

/-- The largest face contained in both specified faces. -/
def fanFaceIntersection (s t : FanFace) : FanFace :=
  ⟨s.val ∩ t.val, by
    obtain ⟨i, hi⟩ := s.property
    exact ⟨i, Finset.inter_subset_left.trans hi⟩⟩

theorem fanFaceMap_comp_toricFaceInclusion {s t : FanFace} (h : s ≤ t) :
    fanFaceMap R h ≫ toricFaceInclusion R t = toricFaceInclusion R s :=
  colimit.w (fanDiagram R) (homOfLE h)

theorem fanFaceMap_comp {s t q : FanFace} (hst : s ≤ t) (htq : t ≤ q) :
    fanFaceMap R hst ≫ fanFaceMap R htq = fanFaceMap R (hst.trans htq) :=
  ((fanDiagram R).map_comp (homOfLE hst) (homOfLE htq)).symm

theorem toricFaceInclusion_eq_iff {s t : FanFace} (x : faceScheme R s.val) (y : faceScheme R t.val) :
    toricFaceInclusion R s x = toricFaceInclusion R t y ↔
      ∃ z : faceScheme R (s.val ∩ t.val),
        faceMap R Finset.inter_subset_left z = x ∧ faceMap R Finset.inter_subset_right z = y := by
  have hiff := Scheme.IsLocallyDirected.ι_eq_ι_iff (fanDiagram R) (i := s) (j := t) (xi := x) (xj := y)
  constructor
  · intro heq
    obtain ⟨q, f, g, z, hf, hg⟩ := hiff.mp heq
    have hq : q.val ⊆ s.val ∩ t.val := Finset.subset_inter (leOfHom f) (leOfHom g)
    exact ⟨faceMap R hq z, (faceMap_comp_apply R Finset.inter_subset_left hq z).trans hf,
      (faceMap_comp_apply R Finset.inter_subset_right hq z).trans hg⟩
  · rintro ⟨z, hz, hw⟩
    apply hiff.mpr
    exact ⟨fanFaceIntersection s t, homOfLE Finset.inter_subset_left, homOfLE Finset.inter_subset_right, z, hz, hw⟩

local instance (s : FanFace) : IsOpenImmersion (toricFaceInclusion R s) :=
  toricFaceInclusion_isOpenImmersion R s

theorem fanFaceMap_intersection_opensRange (s t : FanFace) :
    (fanFaceMap R (show fanFaceIntersection s t ≤ t from Finset.inter_subset_right)).opensRange =
      (toricFaceInclusion R t) ⁻¹ᵁ (toricFaceInclusion R s).opensRange := by
  apply TopologicalSpace.Opens.ext
  ext y
  change (∃ z : faceScheme R (s.val ∩ t.val), faceMap R Finset.inter_subset_right z = y) ↔
    ∃ x : faceScheme R s.val, toricFaceInclusion R s x = toricFaceInclusion R t y
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨faceMap R Finset.inter_subset_left z, (toricFaceInclusion_eq_iff R _ _).mpr ⟨z, rfl, rfl⟩⟩
  · rintro ⟨x, h⟩
    obtain ⟨z, _, hz⟩ := (toricFaceInclusion_eq_iff R x y).mp h
    exact ⟨z, hz⟩

theorem toricFaceInclusion_opensRange_intersection (s t : FanFace) :
    (toricFaceInclusion R (fanFaceIntersection s t)).opensRange =
      (toricFaceInclusion R s).opensRange ⊓ (toricFaceInclusion R t).opensRange := by
  let f := fanFaceMap R (show fanFaceIntersection s t ≤ t from Finset.inter_subset_right)
  have h : (toricFaceInclusion R (fanFaceIntersection s t)).opensRange =
      (f ≫ toricFaceInclusion R t).opensRange := by
    apply TopologicalSpace.Opens.ext
    exact congrArg (fun q : faceScheme R (fanFaceIntersection s t).val ⟶ toricScheme R => Set.range q)
      (fanFaceMap_comp_toricFaceInclusion R (show fanFaceIntersection s t ≤ t from Finset.inter_subset_right)).symm
  rw [h, Scheme.Hom.opensRange_comp, fanFaceMap_intersection_opensRange,
    Scheme.Hom.image_preimage_eq_opensRange_inf, inf_comm]

end Uniruledness.AppendixA
