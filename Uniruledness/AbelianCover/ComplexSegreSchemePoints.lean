import Uniruledness.AbelianCover.SegreProjectiveEmbedding
import Uniruledness.AppendixA.ClosedProjectiveComplexPoints
import Uniruledness.AppendixA.ComplexSegreTopology

/-!
# Agreement of the complex and scheme Segre maps
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization

noncomputable section

variable {I J : Type} [DecidableEq I] [DecidableEq J] [Fintype I] [Fintype J]

private abbrev K := Spec (CommRingCat.of ℂ)
private abbrev P (I : Type) := ℙ ℂ (I → ℂ)
private abbrev p (I : Type) := polynomialProjectiveStructureMap I ℂ
private abbrev X := SegreSource ℂ I J

/-- The complex point of the projective scheme product determined by
the two ordinary projective points. -/
def complexProjectiveProductPoint (q : P I × P J) : K ⟶ X (I := I) (J := J) :=
  pullback.lift (complexProjectiveSchemePoint I q.1) (complexProjectiveSchemePoint J q.2)
    ((complexProjectiveSchemePoint_over_ground I q.1).trans
      (complexProjectiveSchemePoint_over_ground J q.2).symm)

private theorem exists_rep_coordinate_ne_zero {T : Type} (q : P T) : ∃ i, q.rep i ≠ 0 := by
  by_contra! h
  exact q.rep_ne_zero (funext h)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On complex points the scheme Segre map sends the two factors to
their ordinary projective tensor product. -/
theorem segreProjective_comp_complexProjectiveProductPoint
    (f : X (I := I) (J := J) ⟶ polynomialProjectiveSpace (I × J) ℂ)
    (hf : ∀ (i : I) (j : J), segreProductChartInclusion ℂ i j ≫ f = segreProjectiveChartMap ℂ i j)
    (q : P I × P J) :
    complexProjectiveProductPoint q ≫ f = complexProjectiveSchemePoint (I × J) (complexSegreMap q) := by
  let w := q.1.rep
  let v := q.2.rep
  obtain ⟨i, hi⟩ := exists_rep_coordinate_ne_zero q.1
  obtain ⟨j, hj⟩ := exists_rep_coordinate_ne_zero q.2
  let a := segreProductEvaluation ℂ i j w v
  let g := Spec.map (CommRingCat.ofHom a.toRingHom)
  have hLeft : complexProjectiveSchemePoint I q.1 = polynomialProjectivePoint ℂ w hi := by
    calc
      _ = complexProjectiveSchemePoint I (Projectivization.mk ℂ w q.1.rep_ne_zero) :=
        congrArg (complexProjectiveSchemePoint I) (Projectivization.mk_rep q.1).symm
      _ = _ := complexProjectiveSchemePoint_mk I w q.1.rep_ne_zero hi
  have hRight : complexProjectiveSchemePoint J q.2 = polynomialProjectivePoint ℂ v hj := by
    calc
      _ = complexProjectiveSchemePoint J (Projectivization.mk ℂ v q.2.rep_ne_zero) :=
        congrArg (complexProjectiveSchemePoint J) (Projectivization.mk_rep q.2).symm
      _ = _ := complexProjectiveSchemePoint_mk J v q.2.rep_ne_zero hj
  have hL : a.comp (MvPolynomial.rename Sum.inl) =
      MvPolynomial.aeval (fun k : SegreLeftVariables i => w k.val / w i) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [a, segreProductEvaluation]
  have hR : a.comp (MvPolynomial.rename Sum.inr) =
      MvPolynomial.aeval (fun k : SegreRightVariables j => v k.val / v j) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [a, segreProductEvaluation]
  have hPoint : g ≫ segreProductChartInclusion ℂ i j = complexProjectiveProductPoint q := by
    apply pullback.hom_ext
    · rw [Category.assoc, segreProductChartInclusion_fst, complexProjectiveProductPoint, pullback.lift_fst,
        hLeft, polynomialProjectivePoint_eq_coordinateInclusion ℂ w hi i hi]
      change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inl).toRingHom) ≫
        projectiveCoordinateInclusion ℂ i = _
      rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      change Spec.map (CommRingCat.ofHom (a.comp (MvPolynomial.rename Sum.inl)).toRingHom) ≫
        projectiveCoordinateInclusion ℂ i = _
      rw [hL]
    · rw [Category.assoc, segreProductChartInclusion_snd, complexProjectiveProductPoint, pullback.lift_snd,
        hRight, polynomialProjectivePoint_eq_coordinateInclusion ℂ v hj j hj]
      change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (MvPolynomial.rename Sum.inr).toRingHom) ≫
        projectiveCoordinateInclusion ℂ j = _
      rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
      change Spec.map (CommRingCat.ofHom (a.comp (MvPolynomial.rename Sum.inr)).toRingHom) ≫
        projectiveCoordinateInclusion ℂ j = _
      rw [hR]
  have hSegre : complexSegreMap q = Projectivization.mk ℂ (complexSegreCoordinates w v)
      (complexSegreCoordinates_ne_zero q.1.rep_ne_zero q.2.rep_ne_zero) := by
    exact rfl
  rw [← hPoint, Category.assoc, hf, hSegre,
    complexProjectiveSchemePoint_mk (I × J) _ _ (i := (i, j)) (mul_ne_zero hi hj)]
  exact segreProjectiveChartMap_evaluation ℂ i j w v hi hj i j hi hj

end

end Uniruledness.AbelianCover
