import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization
import Uniruledness.AppendixA.ToricDehomogenization

/-!
# The affine rings of the vertex opens

Localizing the homogeneous ring at a vertex and taking degree zero
recovers the corresponding maximal chart ring.
-/

namespace Uniruledness.AppendixA

open HomogeneousLocalization

universe u

variable (R : Type u) [CommRing R]

/-- Constants in the graded monoid algebra. -/
noncomputable def toricHomogeneousConstant : R →+* toricHomogeneousGrading R 0 where
  toFun r := ⟨algebraMap R (ToricHomogeneousRing R) r, by
    change AddMonoidAlgebra.single 0 r ∈ toricHomogeneousGrading R 0
    exact AddMonoidAlgebra.single_mem_gradeBy toricHomogeneousDegree 0 r⟩
  map_one' := Subtype.ext (map_one (algebraMap R (ToricHomogeneousRing R)))
  map_mul' x y := Subtype.ext (map_mul (algebraMap R (ToricHomogeneousRing R)) x y)
  map_zero' := Subtype.ext (map_zero (algebraMap R (ToricHomogeneousRing R)))
  map_add' x y := Subtype.ext (map_add (algebraMap R (ToricHomogeneousRing R)) x y)

/-- The degree-zero coefficient ring is the original coefficient ring. -/
noncomputable def toricHomogeneousGradeZeroEquiv : R ≃+* toricHomogeneousGrading R 0 :=
  RingEquiv.ofBijective (toricHomogeneousConstant R) ⟨by
    intro a b hab
    have h := congrArg (fun x : toricHomogeneousGrading R 0 =>
      ((x : ToricHomogeneousRing R).coeff 0)) hab
    change (AddMonoidAlgebra.single 0 a : ToricHomogeneousRing R).coeff 0 =
      (AddMonoidAlgebra.single 0 b : ToricHomogeneousRing R).coeff 0 at h
    simpa using h, by
    intro f
    refine ⟨(f : ToricHomogeneousRing R).coeff 0, Subtype.ext ?_⟩
    exact (toricHomogeneousGrading_zero_eq_single R f).symm⟩

abbrev ToricVertexAway (i : MaximalChart) :=
  Away (toricHomogeneousGrading R) (toricHomogeneousMonomial R (Sum.inl i))

private theorem toricDehomogenize_vertex_mul_one (i : MaximalChart) :
    toricDehomogenize R i (toricHomogeneousMonomial R (Sum.inl i)) * 1 = 1 := by simp

/-- Dehomogenization sends a fraction of equal degree to its chart coordinate. -/
noncomputable def toricDehomogenizeAway (i : MaximalChart) :
    ToricVertexAway R i →+* ChartRing R (chartFacets i) :=
  (Localization.awayLift (toricDehomogenize R i).toRingHom
    (toricHomogeneousMonomial R (Sum.inl i))
    (isUnit_iff_exists_inv.mpr ⟨1, toricDehomogenize_vertex_mul_one R i⟩)).comp
      (algebraMap (ToricVertexAway R i) (Localization.Away (toricHomogeneousMonomial R (Sum.inl i))))

theorem toricDehomogenizeAway_mk (i : MaximalChart) (n : ℕ) (a : ToricHomogeneousRing R)
    (ha : a ∈ toricHomogeneousGrading R (n • (1 : ℕ))) :
    toricDehomogenizeAway R i
      (Away.mk (toricHomogeneousGrading R)
        (toricHomogeneousMonomial_mem_gradeOne R (Sum.inl i)) n a ha) =
      toricDehomogenize R i a := by
  rw [toricDehomogenizeAway, RingHom.comp_apply,
    HomogeneousLocalization.algebraMap_apply, Away.val_mk]
  have h := Localization.awayLift_mk (toricDehomogenize R i).toRingHom
    (toricHomogeneousMonomial R (Sum.inl i)) a 1 (toricDehomogenize_vertex_mul_one R i) n
  rw [one_pow, mul_one] at h
  exact h

/-- The fractions with primitive edge numerator are the polynomial coordinates. -/
noncomputable def toricVertexAwayCoordinate (i : MaximalChart) (r : Fin 3) :
    ToricVertexAway R i :=
  Away.mk (toricHomogeneousGrading R)
    (toricHomogeneousMonomial_mem_gradeOne R (Sum.inl i)) 1
    (toricHomogeneousMonomial R (Sum.inr (i, r)))
    (by simpa using toricHomogeneousMonomial_mem_gradeOne R (Sum.inr (i, r)))

theorem toricDehomogenizeAway_coordinate (i : MaximalChart) (r : Fin 3) :
    toricDehomogenizeAway R i (toricVertexAwayCoordinate R i r) =
      chartCoordinateMonomial R i r := by
  rw [toricVertexAwayCoordinate, toricDehomogenizeAway_mk, toricDehomogenize_edge]

/-- Constant coefficients in the homogeneous localization of a vertex. -/
noncomputable def toricVertexAwayConstant (i : MaximalChart) :
    R →+* ToricVertexAway R i :=
  (HomogeneousLocalization.fromZeroRingHom _ _).comp (toricHomogeneousConstant R)

theorem toricDehomogenizeAway_constant (i : MaximalChart) (r : R) :
    toricDehomogenizeAway R i (toricVertexAwayConstant R i r) =
      algebraMap R (ChartRing R (chartFacets i)) r := by
  let a : ToricHomogeneousRing R := algebraMap R _ r
  have ha : a ∈ toricHomogeneousGrading R (0 • (1 : ℕ)) :=
    (toricHomogeneousConstant R r).property
  have h : toricVertexAwayConstant R i r = Away.mk (toricHomogeneousGrading R)
      (toricHomogeneousMonomial_mem_gradeOne R (Sum.inl i)) 0 a ha := by
    apply HomogeneousLocalization.val_injective
    rfl
  rw [h, toricDehomogenizeAway_mk]
  exact (toricDehomogenize R i).commutes r

theorem toricDehomogenizeAway_surjective (i : MaximalChart) :
    Function.Surjective (toricDehomogenizeAway R i) := by
  let b := maximalChartRingEquiv R i
  let ev := MvPolynomial.eval₂Hom (toricVertexAwayConstant R i) (toricVertexAwayCoordinate R i)
  have h : (toricDehomogenizeAway R i).comp ev = b.symm.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      change toricDehomogenizeAway R i
        (MvPolynomial.eval₂Hom (toricVertexAwayConstant R i) (toricVertexAwayCoordinate R i)
          (MvPolynomial.C r)) = b.symm (algebraMap R (MvPolynomial (Fin 3) R) r)
      rw [MvPolynomial.eval₂Hom_C, toricDehomogenizeAway_constant, b.symm.commutes]
    · intro r
      change toricDehomogenizeAway R i
        (MvPolynomial.eval₂Hom (toricVertexAwayConstant R i) (toricVertexAwayCoordinate R i)
          (MvPolynomial.X r)) = b.symm (MvPolynomial.X r)
      rw [MvPolynomial.eval₂Hom_X', toricDehomogenizeAway_coordinate]
      rw [← maximalChartRingEquiv_coordinateMonomial R i r]
      exact (b.symm_apply_apply _).symm
  intro y
  refine ⟨ev (b y), ?_⟩
  exact (DFunLike.congr_fun h (b y)).trans (b.symm_apply_apply y)

theorem toricDehomogenizeAway_injective (i : MaximalChart) :
    Function.Injective (toricDehomogenizeAway R i) := by
  let v := toricHomogeneousMonomial R (Sum.inl i)
  have hv := toricHomogeneousMonomial_mem_gradeOne R (Sum.inl i)
  intro a b h
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective (toricHomogeneousGrading R) hv a
  obtain ⟨m, b, hb, rfl⟩ := Away.mk_surjective (toricHomogeneousGrading R) hv b
  rw [toricDehomogenizeAway_mk, toricDehomogenizeAway_mk] at h
  have hCross : a * v ^ m = b * v ^ n := by
    apply toricDehomogenize_injOn_grade R i (n • (1 : ℕ) + m • (1 : ℕ))
    · exact SetLike.mul_mem_graded ha (SetLike.pow_mem_graded m hv)
    · rw [add_comm]
      exact SetLike.mul_mem_graded hb (SetLike.pow_mem_graded n hv)
    · change toricDehomogenize R i (a * v ^ m) = toricDehomogenize R i (b * v ^ n)
      simp [v, h]
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk, Localization.mk_eq_mk', IsLocalization.mk'_eq_iff_eq']
  exact congrArg (algebraMap (ToricHomogeneousRing R) (Localization.Away v)) hCross

/-- The ring of the standard open at a vertex is its toric affine chart ring. -/
noncomputable def toricVertexAwayRingEquiv (i : MaximalChart) :
    ToricVertexAway R i ≃+* ChartRing R (chartFacets i) :=
  RingEquiv.ofBijective (toricDehomogenizeAway R i)
    ⟨toricDehomogenizeAway_injective R i, toricDehomogenizeAway_surjective R i⟩

end Uniruledness.AppendixA
