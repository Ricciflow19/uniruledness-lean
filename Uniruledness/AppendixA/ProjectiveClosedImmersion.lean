import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-!
# Surjective graded maps give closed immersions of projective spectra
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Graded HomogeneousIdeal HomogeneousLocalization

universe u

section

variable {A B S T : Type u} [CommRing A] [CommRing B] [SetLike S A] [SetLike T B]
  [AddSubgroupClass S A] [AddSubgroupClass T B]
  {G : ℕ → S} {H : ℕ → T} [GradedRing G] [GradedRing H]
  (f : G →+*ᵍ H) (hf : Function.Surjective f)

include hf

private theorem homogeneousPreimage {n : ℕ} {b : B} (hb : b ∈ H n) :
    ∃ a : A, a ∈ G n ∧ f a = b := by
  obtain ⟨a, rfl⟩ := hf b
  refine ⟨DirectSum.decompose G a n, (DirectSum.decompose G a n).property, ?_⟩
  rw [f.map_directSumDecompose, DirectSum.decompose_of_mem_same H hb]

/-- A surjection of graded rings maps onto the target irrelevant ideal. -/
theorem gradedSurjection_irrelevant_le :
    HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map f := by
  rw [HomogeneousIdeal.irrelevant_le]
  intro n hn b hb
  obtain ⟨a, ha, rfl⟩ := homogeneousPreimage f hf hb
  exact Ideal.mem_map_of_mem f (HomogeneousIdeal.mem_irrelevant_of_mem G hn ha)

/-- The map on degree-zero homogeneous localizations remains surjective. -/
theorem gradedSurjection_away {s : A} {n : ℕ} (hs : s ∈ G n) :
    Function.Surjective (Away.map f s) := by
  intro b
  obtain ⟨k, b, hb, rfl⟩ := Away.mk_surjective H (map_mem f hs) b
  obtain ⟨a, ha, rfl⟩ := homogeneousPreimage f hf hb
  exact ⟨Away.mk G hs k a ha, Away.map_mk f s hs k a ha⟩

set_option backward.isDefEq.respectTransparency false in
private theorem projMap_restrict_isClosedImmersion {s : A} {n : ℕ}
    (hs : s ∈ G n) (hn : 0 < n) :
    IsClosedImmersion (Proj.map f (gradedSurjection_irrelevant_le f hf) ∣_ Proj.basicOpen G s) := by
  let M := Proj.map f (gradedSurjection_irrelevant_le f hf)
  let e := Proj.basicOpenIsoSpec H (f s) (map_mem f hs) hn
  let d := Proj.basicOpenIsoSpec G s hs hn
  let g := CommRingCat.ofHom (Away.map f s)
  let r := M.resLE (Proj.basicOpen G s) (Proj.basicOpen H (f s)) le_rfl
  have he : e.inv ≫ r = Spec.map g ≫ d.inv := by
    apply (cancel_mono (Proj.basicOpen G s).ι).mp
    rw [Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      Proj.basicOpenIsoSpec_inv_ι, Category.assoc, Proj.basicOpenIsoSpec_inv_ι]
    exact Proj.awayι_comp_map f (gradedSurjection_irrelevant_le f hf) hn s hs
  have hr : r = M ∣_ Proj.basicOpen G s :=
    Scheme.Hom.resLE_eq_morphismRestrict M
  change IsClosedImmersion (M ∣_ Proj.basicOpen G s)
  rw [← hr, ← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion e.inv r, he,
    MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion (Spec.map g) d.inv]
  exact IsClosedImmersion.spec_of_surjective g (gradedSurjection_away f hf hs)

set_option backward.isDefEq.respectTransparency false in
/-- The morphism of projective spectra induced by a surjective graded ring map
is a closed immersion. -/
theorem projMap_isClosedImmersion_of_surjective :
    IsClosedImmersion (Proj.map f (gradedSurjection_irrelevant_le f hf)) := by
  let ι := Σ n : PNat, G n
  let s : ι → A := fun i ↦ i.2
  have hspan : (HomogeneousIdeal.irrelevant G).toIdeal ≤ Ideal.span (Set.range s) := by
    rw [HomogeneousIdeal.toIdeal_irrelevant_le]
    intro n hn a ha
    exact Ideal.subset_span ⟨⟨⟨n, hn⟩, ⟨a, ha⟩⟩, rfl⟩
  apply (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := @IsClosedImmersion)
    (fun i ↦ Proj.basicOpen G (s i)) (Proj.iSup_basicOpen_eq_top G s hspan)).mpr
  intro i
  exact projMap_restrict_isClosedImmersion f hf i.2.property i.1.property

omit hf in
set_option backward.isDefEq.respectTransparency false in
/-- A bijective graded ring map induces an isomorphism of projective spectra. -/
noncomputable def projIsoOfGradedBijective (hb : Function.Bijective f) : Proj H ≅ Proj G := by
  let e := RingEquiv.ofBijective f.toRingHom hb
  let g : H →+*ᵍ G := {
    __ := e.symm.toRingHom
    map_mem := by
      intro n y hy
      obtain ⟨x, hx, rfl⟩ := homogeneousPreimage f hb.2 hy
      change e.symm (e x) ∈ G n
      simpa only [RingEquiv.symm_apply_apply] using hx }
  have hg : Function.Surjective g := e.symm.surjective
  let h₁ := gradedSurjection_irrelevant_le f hb.2
  let h₂ := gradedSurjection_irrelevant_le g hg
  have he₁ : f.comp g = GradedRingHom.id H :=
    GradedRingHom.ext (fun y => e.apply_symm_apply y)
  have he₂ : g.comp f = GradedRingHom.id G :=
    GradedRingHom.ext (fun x => e.symm_apply_apply x)
  refine {
    hom := Proj.map f h₁
    inv := Proj.map g h₂
    hom_inv_id := ?_
    inv_hom_id := ?_ }
  · rw [← Proj.map_comp g f]
    calc
      _ = Proj.map (GradedRingHom.id H) (by simp) := by congr 1
      _ = 𝟙 (Proj H) := Proj.map_id H
  · rw [← Proj.map_comp f g]
    calc
      _ = Proj.map (GradedRingHom.id G) (by simp) := by congr 1
      _ = 𝟙 (Proj G) := Proj.map_id G

omit hf

set_option backward.isDefEq.respectTransparency false in
private theorem gradedMap_comp_toSpecZero_on_chart (h : HomogeneousIdeal.irrelevant H ≤
    (HomogeneousIdeal.irrelevant G).map f) {s : A} {n : ℕ} (hs : s ∈ G n) (hn : 0 < n) :
    Proj.awayι H (f s) (map_mem f hs) hn ≫ Proj.map f h ≫ Proj.toSpecZero G =
      Proj.awayι H (f s) (map_mem f hs) hn ≫ Proj.toSpecZero H ≫
        Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) := by
  have he : (Away.map f s).comp (fromZeroRingHom G _) =
      (fromZeroRingHom H _).comp f.gradedZeroRingHom := by
    apply RingHom.ext
    intro a
    have ha : (a : A) ∈ G (0 • n) := by simp
    have hG : fromZeroRingHom G (Submonoid.powers s) a = Away.mk G hs 0 a ha := by
      apply HomogeneousLocalization.val_injective
      rw [Away.val_mk]
      exact congrArg (Localization.mk (a : A))
        (show (1 : Submonoid.powers s) = ⟨s ^ 0, ⟨0, rfl⟩⟩ from
          Subtype.ext (pow_zero s).symm)
    have hH : fromZeroRingHom H (Submonoid.powers (f s)) (f.gradedZeroRingHom a) =
        Away.mk H (map_mem f hs) 0 (f a) (map_mem f ha) := by
      apply HomogeneousLocalization.val_injective
      rw [Away.val_mk]
      exact congrArg (Localization.mk (f a))
        (show (1 : Submonoid.powers (f s)) = ⟨(f s) ^ 0, ⟨0, rfl⟩⟩ from
          Subtype.ext (pow_zero (f s)).symm)
    rw [RingHom.comp_apply, RingHom.comp_apply, hG, hH, Away.map_mk]
  rw [Proj.awayι_comp_map_assoc f h hn s hs, Proj.awayι_toSpecZero, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, he]

set_option backward.isDefEq.respectTransparency false in
/-- The map on projective spectra lies over the map on the degree-zero coefficient rings. -/
theorem projMap_comp_toSpecZero (h : HomogeneousIdeal.irrelevant H ≤
    (HomogeneousIdeal.irrelevant G).map f) :
    Proj.map f h ≫ Proj.toSpecZero G =
      Proj.toSpecZero H ≫ Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) := by
  apply (Proj.mapAffineOpenCover f h).openCover.hom_ext
  intro i
  simpa only [Scheme.AffineOpenCover.openCover_f, Proj.mapAffineOpenCover_f] using
    gradedMap_comp_toSpecZero_on_chart f h i.2.property i.1.property

end

end Uniruledness.AppendixA
