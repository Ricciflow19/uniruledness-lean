import Mathlib.LinearAlgebra.Matrix.Basis
import Uniruledness.AbelianCover.ChartJacobianCoordinates
import Uniruledness.AbelianCover.PartialBasisCompletion

/-!
# Complete transverse branch functions to étale coordinates locally
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential

universe u

variable (k A : Type u) [Field k] [CommRing A] [Algebra k A] [Algebra.Smooth k A]
variable {F : Type*} [Field F]

set_option backward.isDefEq.respectTransparency false in
/-- Functions with independent differentials at a field-valued point can be
completed to a coordinate list with nonzero Jacobian there. The added functions
are chosen from the reference coordinate list. -/
theorem exists_transverseCoordinateList (f : A →+* F)
    (b : Module.Basis (Fin 3) A Ω[A⁄k]) (x s : Fin 3 → A) (hb : ∀ i, b i = D k A (x i))
    (B : Finset (Fin 3))
    (hInd : LinearIndependent F
      (fun i : (B : Set (Fin 3)) => fun j => f (b.repr (D k A (s i)) j))) :
    ∃ r : Fin 3 → A, (∀ i ∈ B, r i = s i) ∧ f (chartJacobian k A b r).det ≠ 0 := by
  classical
  let e := Pi.basisFun F (Fin 3)
  obtain ⟨q, hGiven, hOther⟩ := exists_basis_completion e (B : Set (Fin 3)) _ hInd
  choose t ht using fun i (hi : i ∉ B) => hOther i hi
  let r (i : Fin 3) : A := if hi : i ∈ B then s i else x (t i hi)
  have hr (i : Fin 3) (hi : i ∈ B) : r i = s i := dif_pos hi
  have hRef (i j : Fin 3) : e i j = f (b.repr (D k A (x i)) j) := by
    rw [← hb i, b.repr_self]
    by_cases h : i = j
    · subst j
      simp [e, Pi.basisFun_apply]
    · simp [e, Pi.basisFun_apply, Pi.single_eq_of_ne (Ne.symm h), Finsupp.single_eq_of_ne' h]
  have hEntry (i j : Fin 3) : q i j = f (b.repr (D k A (r i)) j) := by
    by_cases hi : i ∈ B
    · rw [hr i hi]
      exact congrFun (hGiven ⟨i, hi⟩) j
    · rw [show r i = x (t i hi) from dif_neg hi, ht i hi]
      exact hRef (t i hi) j
  have hMat : f.mapMatrix (chartJacobian k A b r) = e.toMatrix q := by
    apply Matrix.ext
    intro j i
    rw [Module.Basis.toMatrix_apply, Pi.basisFun_repr]
    exact (hEntry i j).symm
  have hDet : (e.toMatrix q).det ≠ 0 := by
    have hMul : (e.toMatrix q).det * (q.toMatrix e).det = 1 := by
      rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
    intro hz
    rw [hz, zero_mul] at hMul
    exact zero_ne_one hMul
  exact ⟨r, hr, by rwa [RingHom.map_det, hMat]⟩

/-- A prescribed principal open containing the field-valued point can be refined
so that the selected branch functions extend to étale coordinates. -/
theorem exists_transverseCoordinateOpen (f : A →+* F) (z : A) (hz : f z ≠ 0)
    (b : Module.Basis (Fin 3) A Ω[A⁄k]) (x s : Fin 3 → A) (hb : ∀ i, b i = D k A (x i))
    (B : Finset (Fin 3))
    (hInd : LinearIndependent F
      (fun i : (B : Set (Fin 3)) => fun j => f (b.repr (D k A (s i)) j))) :
    ∃ (r : Fin 3 → A) (d : A), (∀ i ∈ B, r i = s i) ∧ z ∣ d ∧ f d ≠ 0 ∧
      (let S := Localization.Away d
       Etale (cubeChartCoordinateMap k S (algebraMap A S ∘ r))) := by
  obtain ⟨r, hr, hDet⟩ := exists_transverseCoordinateList k A f b x s hb B hInd
  let m := (chartJacobian k A b r).det
  refine ⟨r, z * m, hr, dvd_mul_right z m, ?_, ?_⟩
  · rw [map_mul]
    exact mul_ne_zero hz hDet
  · exact chartJacobianOpen_etale k A b r (z * m) (dvd_mul_left m z)

end Uniruledness.AbelianCover
