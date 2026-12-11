import Uniruledness.AbelianCover.AffineFermatCurveIntegral
import Uniruledness.AppendixA.ProjectiveHypersurface

/-!
# The smooth projective Fermat plane cubic
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

variable (K : Type) [Field K] [CharZero K]

/-- The homogeneous Fermat equation in three coordinates. -/
def fermatPlaneEquation : MvPolynomial (Fin 3) K := ∑ i, MvPolynomial.X i ^ 3

theorem fermatPlaneEquation_homogeneous : (fermatPlaneEquation K).IsHomogeneous 3 := by
  change fermatPlaneEquation K ∈ MvPolynomial.homogeneousSubmodule (Fin 3) K 3
  refine Submodule.sum_mem _ fun i _ => ?_
  change (MvPolynomial.X i ^ 3 : MvPolynomial (Fin 3) K).IsHomogeneous 3
  simpa only [map_one, one_mul] using MvPolynomial.isHomogeneous_C_mul_X_pow (1 : K) i 3

/-- The Fermat plane cubic as a projective scheme. -/
abbrev fermatPlaneCurve := projectiveHypersurface (fermatPlaneEquation_homogeneous K)

/-- Its map to the coefficient field. -/
abbrev fermatPlaneCurveMap := projectiveHypersurfaceStructureMap (fermatPlaneEquation_homogeneous K)

theorem fermatPlaneCurveMap_isProper : IsProper (fermatPlaneCurveMap K) :=
  projectiveHypersurfaceStructureMap_isProper _

private abbrev J (i : Fin 3) := {j : Fin 3 // j ≠ i}

private theorem fermatPlaneCoordinate_card (i : Fin 3) : Fintype.card (J i) = 2 := by
  rw [Fintype.card_subtype]
  have h : Finset.univ.filter (fun j : Fin 3 => j ≠ i) = Finset.univ.erase i := by ext j; simp
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _)]
  decide

set_option backward.isDefEq.respectTransparency false in
theorem fermatPlaneEquation_dehomogenize (i : Fin 3) :
    MvPolynomial.aeval (projectiveCoordinateAffineValue K i) (fermatPlaneEquation K) =
      affineFermatEquation K (J i) := by
  let t (j : Fin 3) := projectiveCoordinateAffineValue K i j ^ 3
  have hCoord : ∀ j : J i, t j = (MvPolynomial.X j : MvPolynomial (J i) K) ^ 3 := by
    intro j
    simp only [t, projectiveCoordinateAffineValue, dif_neg j.property]
  have hi : t i = 1 := by simp [t, projectiveCoordinateAffineValue]
  simp only [fermatPlaneEquation, map_sum, map_pow, MvPolynomial.aeval_X, affineFermatEquation]
  change (∑ j, t j) = 1 + _
  rw [← Finset.sum_erase_add Finset.univ t (Finset.mem_univ i), hi, add_comm]
  rw [Finset.sum_subtype (p := fun j => j ≠ i) _ (fun j => by simp) t]
  exact congrArg (1 + ·) (Finset.sum_congr rfl (fun j _ => hCoord j))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Fermat cubic is smooth of relative dimension one over the ground field. -/
theorem fermatPlaneCurveMap_smoothOfRelativeDimension : SmoothOfRelativeDimension 1 (fermatPlaneCurveMap K) := by
  let h := fermatPlaneEquation_homogeneous K
  let C := projectiveHypersurfaceOpenCover h
  apply (IsZariskiLocalAtSource.iff_of_openCover (P := @SmoothOfRelativeDimension 1) C).mpr
  intro i
  change Fin 3 at i
  change SmoothOfRelativeDimension 1 (projectiveHypersurfaceChart h i ≫ fermatPlaneCurveMap K)
  rw [projectiveHypersurfaceChart_comp_structureMap]
  let e : MvPolynomial (J i) K :=
    MvPolynomial.aeval (projectiveCoordinateAffineValue K i) (fermatPlaneEquation K)
  change SmoothOfRelativeDimension 1
    (Spec.map (CommRingCat.ofHom (algebraMap K (MvPolynomial (J i) K ⧸ Ideal.span {e}))))
  rw [show e = affineFermatEquation K (J i) from fermatPlaneEquation_dehomogenize K i]
  exact affineFermatRing_smoothOfRelativeDimension K (J i) (fermatPlaneCoordinate_card i)

def fermatPlaneAffineRingEquiv (i : Fin 3) :
    hypersurfaceAffineRing (F := fermatPlaneEquation K) i ≃ₐ[K] AffineFermatRing K (J i) :=
  Ideal.quotientEquivAlgOfEq K (congrArg (fun p : MvPolynomial (J i) K => Ideal.span {p})
    (fermatPlaneEquation_dehomogenize K i))

theorem fermatPlaneAffineRingEquiv_mk (i : Fin 3) (p : MvPolynomial (J i) K) :
    fermatPlaneAffineRingEquiv K i (Ideal.Quotient.mk _ p) = Ideal.Quotient.mk _ p :=
  Ideal.quotientEquivAlgOfEq_mk K _ p

private def fermatPlaneAffinePoint (i : Fin 3) (j : J i) :
    hypersurfaceAffineRing (F := fermatPlaneEquation K) i →ₐ[K] K :=
  (affineFermatPoint K (J i) j).comp (fermatPlaneAffineRingEquiv K i).toAlgHom

private theorem fermatPlaneAffinePoint_coordinate (i : Fin 3) (j : J i) :
    fermatPlaneAffinePoint K i j (Ideal.Quotient.mk _ (MvPolynomial.X j)) = -1 := by
  change affineFermatPoint K (J i) j
    (fermatPlaneAffineRingEquiv K i (Ideal.Quotient.mk _ (MvPolynomial.X j))) = _
  rw [fermatPlaneAffineRingEquiv, Ideal.quotientEquivAlgOfEq_mk]
  exact affineFermatPoint_coordinate K (J i) j

/-- Every Fermat chart is nonempty. -/
theorem fermatPlaneChart_nonempty (i : Fin 3) : Nonempty
    (Spec (CommRingCat.of (hypersurfaceAffineRing (F := fermatPlaneEquation K) i))) := by
  let j : J i := ⟨i + 1, by fin_cases i <;> decide⟩
  obtain ⟨s⟩ : Nonempty (Spec (CommRingCat.of K)) := inferInstance
  exact ⟨Spec.map (CommRingCat.ofHom (fermatPlaneAffinePoint K i j).toRingHom) s⟩

/-- Each affine coordinate is nonzero, as witnessed by a ground-field point. -/
theorem fermatPlaneChart_coordinate_ne_zero (i : Fin 3) (j : J i) :
    (Ideal.Quotient.mk _ (MvPolynomial.X j) : hypersurfaceAffineRing (F := fermatPlaneEquation K) i) ≠ 0 := by
  intro hz
  have h := fermatPlaneAffinePoint_coordinate K i j
  rw [hz, map_zero] at h
  exact neg_ne_zero.mpr one_ne_zero h.symm

/-- An explicit ground-field point on the smooth projective cubic. -/
def fermatPlaneCurvePoint : Spec (CommRingCat.of K) ⟶ fermatPlaneCurve K :=
  Spec.map (CommRingCat.ofHom (fermatPlaneAffinePoint K 0 ⟨1, by decide⟩).toRingHom) ≫
    projectiveHypersurfaceChart (fermatPlaneEquation_homogeneous K) 0

theorem fermatPlaneCurvePoint_comp_structureMap :
    fermatPlaneCurvePoint K ≫ fermatPlaneCurveMap K = 𝟙 _ := by
  let e := fermatPlaneAffinePoint K 0 ⟨1, by decide⟩
  unfold fermatPlaneCurvePoint
  rw [Category.assoc, projectiveHypersurfaceChart_comp_structureMap, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp]
  have h : e.toRingHom.comp (algebraMap K _) = RingHom.id K := RingHom.ext e.commutes
  rw [h, CommRingCat.ofHom_id, Spec.map_id]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Fermat plane cubic is integral: its affine charts are
integral and every pair of charts meets at a ground-field point. -/
theorem fermatPlaneCurve_isIntegral : IsIntegral (fermatPlaneCurve K) := by
  let h := fermatPlaneEquation_homogeneous K
  let C := projectiveHypersurfaceOpenCover h
  let U (i : C.I₀) := (projectiveHypersurfaceChart h i).opensRange
  let s : Spec (CommRingCat.of K) := Classical.choice (inferInstance : Nonempty (Spec (CommRingCat.of K)))
  have hCover : (Set.univ : Set (fermatPlaneCurve K)) ⊆ ⋃ i : C.I₀, (U i : Set (fermatPlaneCurve K)) := by
    intro y _
    obtain ⟨i, x, hx⟩ := C.exists_eq y
    exact Set.mem_iUnion.mpr ⟨i, x, hx⟩
  letI (i : C.I₀) : IsIntegral (C.X i) := by
    change Fin 3 at i
    let J' := J i
    letI : IsDomain (AffineFermatRing K J') := affineFermatRing_isDomain K (fermatPlaneCoordinate_card i)
    let e := (fermatPlaneAffineRingEquiv K i).toRingEquiv
    letI : IsDomain (hypersurfaceAffineRing (F := fermatPlaneEquation K) i) :=
      Function.Injective.isDomain e.toRingHom e.injective
    exact inferInstanceAs (IsIntegral (Spec (CommRingCat.of
      (hypersurfaceAffineRing (F := fermatPlaneEquation K) i))))
  have hPair : Pairwise (fun i j : C.I₀ => ¬ Disjoint (U i) (U j)) := by
    intro i j hij hD
    change Fin 3 at i j
    let k : J i := ⟨j, Ne.symm hij⟩
    let e := fermatPlaneAffinePoint K i k
    let p := Spec.map (CommRingCat.ofHom e.toRingHom) s
    let q := projectiveHypersurfaceChart h i p
    have hI : q ∈ U i := ⟨p, rfl⟩
    have hJ : q ∈ U j := by
      change p ∈ projectiveHypersurfaceChart h i ⁻¹ᵁ (projectiveHypersurfaceChart h j).opensRange
      rw [projectiveHypersurfaceChart_preimage, projectiveCoordinateAffineValue, dif_neg (Ne.symm hij)]
      change e (Ideal.Quotient.mk _ (MvPolynomial.X k)) ∉ (s : PrimeSpectrum K).asIdeal
      rw [fermatPlaneAffinePoint_coordinate K i k]
      intro hn
      exact (s : PrimeSpectrum K).isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hn isUnit_neg_one)
    have hq : q ∈ U i ⊓ U j := ⟨hI, hJ⟩
    simpa only [disjoint_iff.mp hD, Opens.mem_bot] using hq
  have hLoc (i : C.I₀) : IsPreirreducible (U i : Set (fermatPlaneCurve K)) := by
    let f := C.f i
    have hI := (IrreducibleSpace.isIrreducible_univ (C.X i)).image f f.continuous.continuousOn
    rw [Set.image_univ] at hI
    exact hI.2
  letI : PreirreducibleSpace (fermatPlaneCurve K) :=
    ⟨IsPreirreducible.of_subset_iUnion hPair hLoc isOpen_univ hCover⟩
  have hIrr : IrreducibleSpace (fermatPlaneCurve K) := ⟨⟨fermatPlaneCurvePoint K s⟩⟩
  exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
    ⟨hIrr, IsReduced.of_openCover _ C⟩

end

end Uniruledness.AbelianCover
