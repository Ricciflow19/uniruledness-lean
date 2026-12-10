import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal
import Mathlib.RingTheory.GradedAlgebra.RingHom
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Grading a quotient by a homogeneous ideal
-/

namespace Uniruledness.AppendixA

open DirectSum
open scoped DirectSum

noncomputable section

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]
variable (G : ℕ → Submodule K R) [GradedRing G] (I : HomogeneousIdeal G)

private abbrev Q := R ⧸ I.toIdeal

private def quotientMap : R →ₐ[K] Q G I := Ideal.Quotient.mkₐ K I.toIdeal

/-- The degree-(n) part of a homogeneous quotient is the image of the
degree-(n) part of the original ring. -/
def homogeneousQuotientGrade (n : ℕ) : Submodule K (Q G I) :=
  (G n).map (quotientMap G I).toLinearMap

private def quotientComponent (n : ℕ) : G n →+ homogeneousQuotientGrade G I n where
  toFun x := ⟨quotientMap G I x, ⟨x, x.property, rfl⟩⟩
  map_zero' := Subtype.ext (map_zero _)
  map_add' x y := Subtype.ext (map_add (quotientMap G I) (x : R) (y : R))

private theorem quotientComponent_surjective (n : ℕ) :
    Function.Surjective (quotientComponent G I n) := by
  rintro ⟨x, hx⟩
  obtain ⟨y, hy, hxy⟩ := hx
  refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
  exact hxy

private theorem quotientGrade_isInternal : DirectSum.IsInternal (homogeneousQuotientGrade G I) := by
  let F := DirectSum.map (quotientComponent G I)
  let a := DirectSum.coeAddMonoidHom G
  let b := DirectSum.coeAddMonoidHom (homogeneousQuotientGrade G I)
  let q := (quotientMap G I).toRingHom
  have hF : Function.Surjective F :=
    (DirectSum.map_surjective (quotientComponent G I)).mpr (quotientComponent_surjective G I)
  have hComp : b.comp F = q.toAddMonoidHom.comp a := by
    apply DirectSum.addHom_ext
    intro i x
    simp [AddMonoidHom.comp_apply, F, b, a, q, DirectSum.coeAddMonoidHom_of, quotientComponent]
  have hEq (v : ⨁ i, G i) : b (F v) = q (a v) := DFunLike.congr_fun hComp v
  have ha : Function.Surjective a := (DirectSum.decompose G).symm.surjective
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  constructor
  · have hKernel (u : ⨁ i, homogeneousQuotientGrade G I i) (hu : b u = 0) : u = 0 := by
      obtain ⟨v, rfl⟩ := hF u
      have hv : a v ∈ I.toIdeal := Ideal.Quotient.eq_zero_iff_mem.mp ((hEq v).symm.trans hu)
      have hd : DirectSum.decompose G (a v) = v := (DirectSum.decompose G).apply_symm_apply v
      apply DFinsupp.ext
      intro i
      have hm := (Ideal.IsHomogeneous.mem_iff G I.isHomogeneous).mp hv i
      rw [hd] at hm
      change DirectSum.map (quotientComponent G I) v i = 0
      rw [DirectSum.map_apply]
      apply Subtype.ext
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hm
    intro u v huv
    apply sub_eq_zero.mp (hKernel (u - v) ?_)
    rw [map_sub b, huv, sub_self]
  · intro u
    obtain ⟨r, rfl⟩ := hq u
    obtain ⟨v, rfl⟩ := ha r
    exact ⟨F v, hEq v⟩

private instance quotientGrade_gradedMonoid : SetLike.GradedMonoid (homogeneousQuotientGrade G I) where
  one_mem := ⟨1, SetLike.one_mem_graded G, map_one (quotientMap G I)⟩
  mul_mem := by
    rintro i j _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    exact ⟨x * y, SetLike.mul_mem_graded hx hy, map_mul (quotientMap G I) x y⟩

instance homogeneousQuotientGrade_gradedRing : GradedRing (homogeneousQuotientGrade G I) where
  __ := quotientGrade_gradedMonoid G I
  __ := (quotientGrade_isInternal G I).chooseDecomposition

/-- The quotient homomorphism preserves the grading and is surjective. -/
def homogeneousQuotientGradedMap : G →+*ᵍ homogeneousQuotientGrade G I where
  __ := (quotientMap G I).toRingHom
  map_mem := fun hx => ⟨_, hx, rfl⟩

theorem homogeneousQuotientGradedMap_surjective :
    Function.Surjective (homogeneousQuotientGradedMap G I) :=
  Ideal.Quotient.mk_surjective

end

end Uniruledness.AppendixA
