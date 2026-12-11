import Uniruledness.AbelianCover.SegreProjectiveGluing

/-!
# The projective Segre morphism is a closed immersion
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits Uniruledness.AppendixA

noncomputable section

universe u

variable {I J : Type u} [DecidableEq I] [DecidableEq J]
variable (K : Type u) [Field K]

private abbrev b (T : Type u) := polynomialProjectiveStructureMap T K
private abbrev P (i : I) (j : J) := MvPolynomial (SegreProductVariables i j) K

set_option backward.isDefEq.respectTransparency false in
private theorem segreAffineChartMap_coordinate (a : I) (b : J) (i : I) (j : J) :
    segreAffineChartMap K a b (projectiveCoordinateAffineValue K (a, b) (i, j)) =
      segreLeftCoordinate K a b i * segreRightCoordinate K a b j := by
  by_cases h : (i, j) = (a, b)
  · obtain ⟨hi, hj⟩ := Prod.mk.inj h
    subst i
    subst j
    simp [projectiveCoordinateAffineValue, segreLeftCoordinate, segreRightCoordinate]
  · rw [projectiveCoordinateAffineValue, dif_neg h, segreAffineChartMap_X]

set_option backward.isDefEq.respectTransparency false in
private theorem rename_affineValue_inl (a i : I) (b : J) :
    (MvPolynomial.rename Sum.inl :
      MvPolynomial (SegreLeftVariables a) K →ₐ[K] P K a b)
        (projectiveCoordinateAffineValue K a i) = segreLeftCoordinate K a b i := by
  by_cases h : i = a
  · subst i
    simp [projectiveCoordinateAffineValue, segreLeftCoordinate]
  · rw [projectiveCoordinateAffineValue, segreLeftCoordinate, dif_neg h, dif_neg h, MvPolynomial.rename_X]

set_option backward.isDefEq.respectTransparency false in
private theorem rename_affineValue_inr (a : I) (b j : J) :
    (MvPolynomial.rename Sum.inr :
      MvPolynomial (SegreRightVariables b) K →ₐ[K] P K a b)
        (projectiveCoordinateAffineValue K b j) = segreRightCoordinate K a b j := by
  by_cases h : j = b
  · subst j
    simp [projectiveCoordinateAffineValue, segreRightCoordinate]
  · rw [projectiveCoordinateAffineValue, segreRightCoordinate, dif_neg h, dif_neg h, MvPolynomial.rename_X]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse image of a target Segre coordinate open is the
corresponding affine product open, as checked on every source chart. -/
theorem segreProjectiveChart_preimage_comparison (a : I) (b' : J) (i : I) (j : J) :
    segreProjectiveChartMap K a b' ⁻¹ᵁ (projectiveCoordinateInclusion K (i, j)).opensRange =
      segreProductChartInclusion K a b' ⁻¹ᵁ (segreProductChartInclusion K i j).opensRange := by
  have hTarget :
      segreProjectiveChartMap K a b' ⁻¹ᵁ (projectiveCoordinateInclusion K (i, j)).opensRange =
        PrimeSpectrum.basicOpen (segreLeftCoordinate K a b' i * segreRightCoordinate K a b' j) := by
    rw [projectiveCoordinateInclusion_opensRange, segreProjectiveChartMap,
      Scheme.Hom.comp_preimage, projectiveCoordinateInclusion_preimage]
    change PrimeSpectrum.basicOpen
      (segreAffineChartMap K a b' (projectiveCoordinateAffineValue K (a, b') (i, j))) = _
    rw [segreAffineChartMap_coordinate]
  have hSource :
      segreProductChartInclusion K a b' ⁻¹ᵁ (segreProductChartInclusion K i j).opensRange =
        PrimeSpectrum.basicOpen (segreLeftCoordinate K a b' i) ⊓
          PrimeSpectrum.basicOpen (segreRightCoordinate K a b' j) := by
    rw [segreProductChartInclusion_opensRange, Scheme.Hom.preimage_inf,
      ← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage,
      segreProductChartInclusion_fst, segreProductChartInclusion_snd, Scheme.Hom.comp_preimage,
      Scheme.Hom.comp_preimage, projectiveCoordinateInclusion_opensRange,
      projectiveCoordinateInclusion_opensRange, projectiveCoordinateInclusion_preimage,
      projectiveCoordinateInclusion_preimage]
    change PrimeSpectrum.basicOpen ((MvPolynomial.rename Sum.inl) (projectiveCoordinateAffineValue K a i)) ⊓
      PrimeSpectrum.basicOpen ((MvPolynomial.rename Sum.inr) (projectiveCoordinateAffineValue K b' j)) = _
    rw [rename_affineValue_inl, rename_affineValue_inr]
  rw [hTarget, hSource, PrimeSpectrum.basicOpen_mul]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 15000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The gluing of the coordinatewise Segre maps is a closed immersion. -/
theorem segreProjective_isClosedImmersion
    (f : SegreSource K I J ⟶ polynomialProjectiveSpace (I × J) K)
    (hf : ∀ (i : I) (j : J), segreProductChartInclusion K i j ≫ f = segreProjectiveChartMap K i j) :
    IsClosedImmersion f := by
  let O := polynomialProjectiveOpenCover (I × J) K
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) O).mpr
  intro p
  change I × J at p
  let t := projectiveCoordinateInclusion K p
  let s := segreProductChartInclusion K p.1 p.2
  let q := Spec.map (CommRingCat.ofHom (segreAffineChartMap K p.1 p.2).toRingHom)
  letI : IsOpenImmersion t := inferInstanceAs (IsOpenImmersion (projectiveCoordinateInclusion K p))
  have hOpen : f ⁻¹ᵁ t.opensRange = s.opensRange := by
    ext x
    let D := segreProductOpenCover K I J
    obtain ⟨a, y, rfl⟩ := D.exists_eq x
    change y ∈ (D.f a) ⁻¹ᵁ (f ⁻¹ᵁ t.opensRange) ↔ y ∈ (D.f a) ⁻¹ᵁ s.opensRange
    have hA : D.f a ≫ f = segreProjectiveChartMap K a.1 a.2 := hf a.1 a.2
    rw [← Scheme.Hom.comp_preimage, hA]
    exact Iff.of_eq (congrArg (fun U => y ∈ U)
      (segreProjectiveChart_preimage_comparison K a.1 a.2 p.1 p.2))
  have hComm : s ≫ f = q ≫ t := hf p.1 p.2
  have h : IsPullback s q f t :=
    (IsOpenImmersion.isPullback q s t f hComm hOpen).flip
  letI : IsClosedImmersion q := segreAffineChart_isClosedImmersion K p.1 p.2
  change IsClosedImmersion (pullback.snd f t)
  have hQ : pullback.snd f t = h.isoPullback.inv ≫ q := by
    calc
      _ = h.isoPullback.inv ≫ h.isoPullback.hom ≫ pullback.snd f t :=
        (h.isoPullback.inv_hom_id_assoc _).symm
      _ = _ := congrArg (fun l => h.isoPullback.inv ≫ l) h.isoPullback_hom_snd
  rw [hQ]
  infer_instance

/-- The product of two nonempty finite-coordinate projective spaces
embeds as a closed subscheme of the projective space of pairwise products. -/
theorem exists_segreProjectiveClosedImmersion [Finite I] [Finite J] [Nonempty I] [Nonempty J] :
    ∃ f : SegreSource K I J ⟶ polynomialProjectiveSpace (I × J) K,
      IsClosedImmersion f ∧ f ≫ b K (I × J) = pullback.fst (b K I) (b K J) ≫ b K I := by
  obtain ⟨f, hBase, hf⟩ := segreProjective_exists K (Classical.choice ‹Nonempty I›) (Classical.choice ‹Nonempty J›)
  exact ⟨f, segreProjective_isClosedImmersion K f hf, hBase⟩

end

end Uniruledness.AbelianCover
