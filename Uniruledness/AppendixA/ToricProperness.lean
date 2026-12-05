import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.RingTheory.Valuation.ValuationRing
import Uniruledness.AppendixA.ToricSeparated
import Uniruledness.AppendixA.ToricSmooth
import Uniruledness.AppendixA.ToricVertexMonomials

/-!
# Properness of the Appendix A toric scheme

A vertex of maximal valuation gives a chart through which the
fraction-field point factors. The edge identities make each of its
three primitive coordinates integral over the valuation ring.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

variable (R : Type u) [CommRing R]

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A field-valued point of a maximal chart can be moved to a chart whose coordinates are integral. -/
theorem toricValuationCoordinateLift {O F : Type u}
    [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F]
    (i : MaximalChart) (φ : ChartRing R (chartFacets i) →+* F) :
    ∃ (j : MaximalChart) (ψ : ChartRing R (chartOverlap i j) →+* F),
      ψ.comp (restrictChartRing R
        (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)).toRingHom = φ ∧
      ∀ r : Fin 3, IsLocalization.IsInteger O
        (ψ (restrictChartRing R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j)
          (chartCoordinateMonomial R j r))) := by
  classical
  let v := ValuationRing.valuation O F
  let a (j : MaximalChart) := φ (vertexChangeMonomial R i j)
  let V := (Finset.univ : Finset MaximalChart).image (fun j => v (a j))
  have hV : V.Nonempty := ⟨v (a i), Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp (Finset.max'_mem V hV)
  have hmax (k : MaximalChart) : v (a k) ≤ v (a j) := by
    have hk : v (a k) ∈ V :=
      Finset.mem_image_of_mem (fun l : MaximalChart => v (a l)) (Finset.mem_univ k)
    rw [hj]
    exact Finset.le_max' V (v (a k)) hk
  have ha : a j ≠ 0 := by
    intro h
    have hi : a i = 1 := by simp [a]
    have hbad := hmax i
    rw [hi, h, map_one, map_zero] at hbad
    exact not_le_of_gt zero_lt_one hbad
  let t := chartOverlap i j
  let incl := restrictChartRing R (Finset.inter_subset_left : t ⊆ chartFacets i)
  let incl' := restrictChartRing R (Finset.inter_subset_right : t ⊆ chartFacets j)
  let d := faceMonomial R (Finset.Subset.rfl : chartFacets i ⊆ _) t
  letI := incl.toRingHom.toAlgebra
  letI : IsLocalization.Away d (ChartRing R t) :=
    faceIsLocalization R Finset.Subset.rfl (Finset.inter_subset_left : t ⊆ chartFacets i)
  have hd : φ d ≠ 0 := by
    intro hz
    obtain ⟨q, hq⟩ := faceMonomial_dvd_vertexChangeMonomial R i j
    apply ha
    change φ (vertexChangeMonomial R i j) = 0
    rw [hq]
    change φ (d * q) = 0
    rw [map_mul, hz, zero_mul]
  let ψ : ChartRing R t →+* F := IsLocalization.Away.lift d (isUnit_iff_ne_zero.mpr hd)
  have hψ : ψ.comp incl.toRingHom = φ := IsLocalization.Away.lift_comp d _
  refine ⟨j, ψ, hψ, ?_⟩
  intro r
  let c := ψ (incl' (chartCoordinateMonomial R j r))
  have ha' (k : MaximalChart) : ψ (incl (vertexChangeMonomial R i k)) = a k :=
    DFunLike.congr_fun hψ (vertexChangeMonomial R i k)
  have hprod : a j * c ^ chartEdgeLength j r = a (chartEdgeNeighbor j r) := by
    have h := congrArg ψ (vertexChangeMonomial_edge R i j r)
    rw [map_mul, map_pow, ha' j, ha' (chartEdgeNeighbor j r)] at h
    exact h
  have hval : v (a j) * v c ^ chartEdgeLength j r = v (a (chartEdgeNeighbor j r)) := by
    rw [← map_pow, ← map_mul, hprod]
  have hpos : 0 < v (a j) := v.pos_iff.mpr ha
  have hc : v c ^ chartEdgeLength j r ≤ 1 := by
    refine le_of_mul_le_mul_of_pos_left ?_ hpos
    rw [hval, mul_one]
    exact hmax (chartEdgeNeighbor j r)
  have hv : v c ≤ 1 :=
    (pow_le_one_iff_of_nonneg (show 0 ≤ v c from zero_le) (chartEdgeLength_pos j r).ne').mp hc
  change c ∈ (algebraMap O F).range
  rw [← ValuationRing.range_algebraMap_eq O F]
  exact (v.mem_integer_iff c).mpr hv

set_option backward.isDefEq.respectTransparency false in
/-- In the integral chart, all polynomial coordinates give a ring map over the valuation ring. -/
theorem toricValuationRingLift {O F : Type u}
    [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [Algebra O F] [IsFractionRing O F]
    (i : MaximalChart) (φ₀ : R →+* O) (φ : ChartRing R (chartFacets i) →+* F)
    (hφ : φ.comp (algebraMap R (ChartRing R (chartFacets i))) = (algebraMap O F).comp φ₀) :
    ∃ (j : MaximalChart) (ψ : ChartRing R (chartOverlap i j) →+* F)
      (χ : ChartRing R (chartFacets j) →+* O),
      ψ.comp (restrictChartRing R
        (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)).toRingHom = φ ∧
      ψ.comp (restrictChartRing R
        (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j)).toRingHom =
          (algebraMap O F).comp χ ∧
      χ.comp (algebraMap R (ChartRing R (chartFacets j))) = φ₀ := by
  obtain ⟨j, ψ, hψ, hInt⟩ := toricValuationCoordinateLift (O := O) (F := F) R i φ
  let t := chartOverlap i j
  let incl := restrictChartRing R (Finset.inter_subset_left : t ⊆ chartFacets i)
  let incl' := restrictChartRing R (Finset.inter_subset_right : t ⊆ chartFacets j)
  let b := maximalChartRingEquiv R j
  let m := algebraMap O F
  change ∀ r : Fin 3, ∃ x : O, m x = ψ (incl' (chartCoordinateMonomial R j r)) at hInt
  choose x hx using hInt
  let χ := (MvPolynomial.eval₂Hom φ₀ x).comp b.toRingHom
  have hBase (c : R) : ψ (algebraMap R (ChartRing R t) c) = m (φ₀ c) := by
    rw [← incl.commutes c]
    change (ψ.comp incl.toRingHom) (algebraMap R (ChartRing R (chartFacets i)) c) = _
    rw [hψ]
    exact DFunLike.congr_fun hφ c
  have he : (ψ.comp incl'.toRingHom).comp b.symm.toRingHom = m.comp (MvPolynomial.eval₂Hom φ₀ x) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      change ψ (incl' (b.symm (algebraMap R (MvPolynomial (Fin 3) R) c))) =
        m (MvPolynomial.eval₂Hom φ₀ x (MvPolynomial.C c))
      rw [b.symm.commutes, incl'.commutes, hBase, MvPolynomial.eval₂Hom_C]
    · intro r
      change ψ (incl' (b.symm (MvPolynomial.X r))) = m (MvPolynomial.eval₂Hom φ₀ x (MvPolynomial.X r))
      rw [← maximalChartRingEquiv_coordinateMonomial R j r]
      change ψ (incl' (b.symm (b (chartCoordinateMonomial R j r)))) =
        m (MvPolynomial.eval₂Hom φ₀ x (b (chartCoordinateMonomial R j r)))
      rw [b.symm_apply_apply]
      rw [maximalChartRingEquiv_coordinateMonomial R j r, MvPolynomial.eval₂Hom_X']
      exact (hx r).symm
  refine ⟨j, ψ, χ, hψ, ?_, ?_⟩
  · apply RingHom.ext
    intro p
    have hp := DFunLike.congr_fun he (b p)
    change ψ (incl' (b.symm (b p))) = m (MvPolynomial.eval₂Hom φ₀ x (b p)) at hp
    rw [b.symm_apply_apply] at hp
    exact hp
  · apply RingHom.ext
    intro c
    change MvPolynomial.eval₂Hom φ₀ x (b (algebraMap R (ChartRing R (chartFacets j)) c)) = φ₀ c
    rw [b.commutes]
    exact MvPolynomial.eval₂Hom_C _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- The ambient toric structure morphism satisfies the existence part of the valuative criterion. -/
theorem toricStructureMap_valuativeExistence : ValuativeCriterion.Existence (toricStructureMap R) := by
  rintro ⟨O, F, yη, y₀, h⟩
  obtain ⟨i, x, hx⟩ := maximalCharts_jointlySurjective R (yη (IsLocalRing.closedPoint F))
  let f := maximalChartInclusion R i
  let _ : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion R i
  have hrange : Set.range yη ⊆ Set.range f := by
    rintro _ ⟨p, rfl⟩
    rw [Subsingleton.elim p (IsLocalRing.closedPoint F)]
    exact ⟨x, hx⟩
  let p := IsOpenImmersion.lift f yη hrange
  have hp : p ≫ f = yη := IsOpenImmersion.lift_fac _ _ _
  let φ := (Spec.preimage p).hom
  let φ₀ := (Spec.preimage y₀).hom
  let m := algebraMap O F
  have hBase : CommRingCat.ofHom (algebraMap R (ChartRing R (chartFacets i))) ≫ Spec.preimage p =
      Spec.preimage y₀ ≫ CommRingCat.ofHom m := by
    apply Spec.map_injective
    simp only [Spec.map_comp, Spec.map_preimage]
    change p ≫ faceStructureMap R (chartFacets i) = Spec.map (CommRingCat.ofHom m) ≫ y₀
    rw [← maximalChartInclusion_comp_structureMap R i, ← Category.assoc, hp]
    exact h.w
  have hφ : φ.comp (algebraMap R (ChartRing R (chartFacets i))) = m.comp φ₀ :=
    congrArg (fun k : CommRingCat.of R ⟶ CommRingCat.of F => k.hom) hBase
  obtain ⟨j, ψ, χ, hψ, hχ, hχ₀⟩ := toricValuationRingLift R i φ₀ φ hφ
  let u : Spec (CommRingCat.of F) ⟶ faceScheme R (chartOverlap i j) :=
    Spec.map (CommRingCat.ofHom ψ)
  let k : Spec (CommRingCat.of O) ⟶ faceScheme R (chartFacets j) :=
    Spec.map (CommRingCat.ofHom χ)
  let left := faceMap R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)
  let right := faceMap R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j)
  have hu₁ : u ≫ left = p := by
    change Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map
      (CommRingCat.ofHom (restrictChartRing R (Finset.inter_subset_left : chartOverlap i j ⊆ _)).toRingHom) = p
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
    exact Spec.map_preimage p
  have hu₂ : u ≫ right = Spec.map (CommRingCat.ofHom m) ≫ k := by
    change Spec.map (CommRingCat.ofHom ψ) ≫ Spec.map
      (CommRingCat.ofHom (restrictChartRing R (Finset.inter_subset_right : chartOverlap i j ⊆ _)).toRingHom) =
        Spec.map (CommRingCat.ofHom m) ≫ Spec.map (CommRingCat.ofHom χ)
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, hχ]
  refine ⟨⟨k ≫ maximalChartInclusion R j, ?_, ?_⟩⟩
  · change Spec.map (CommRingCat.ofHom m) ≫ k ≫ maximalChartInclusion R j = yη
    rw [← Category.assoc (Spec.map (CommRingCat.ofHom m)) k, ← hu₂, Category.assoc,
      ← commonFace_comp_eq R i j, ← Category.assoc, hu₁]
    exact hp
  · rw [Category.assoc, maximalChartInclusion_comp_structureMap R j, faceStructureMap]
    change Spec.map (CommRingCat.ofHom χ) ≫
      Spec.map (CommRingCat.ofHom (algebraMap R (ChartRing R (chartFacets j)))) = y₀
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hχ₀]
    exact Spec.map_preimage y₀

/-- The Appendix A toric scheme is proper over the coefficient scheme. -/
theorem toricStructureMap_proper : IsProper (toricStructureMap R) := by
  let _ := toricStructureMap_quasiCompact R
  let _ := toricStructureMap_locallyOfFinitePresentation R
  exact
    { toIsSeparated := toricStructureMap_separated R
      toUniversallyClosed := UniversallyClosed.of_valuativeCriterion _
        (toricStructureMap_valuativeExistence R)
      toLocallyOfFiniteType := inferInstance }

end Uniruledness.AppendixA
