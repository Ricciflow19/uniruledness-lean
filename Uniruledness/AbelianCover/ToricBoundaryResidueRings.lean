import Uniruledness.AppendixA.BoundaryDivisors

/-!
# The affine toric boundary ring as a weight-zero monoid algebra
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (R : Type*) [CommRing R]

/-- The regular characters constant in the normal direction to the ray. -/
def boundaryFaceMonoid (s : Finset (Fin 6)) (a : Fin 6) :
    AddSubmonoid (characterMonoid s) where
  carrier := {m | rayPairing a m = 0}
  zero_mem' := by simp
  add_mem' {m n} hm hn := by
    change rayPairing a ((m : Character) + (n : Character)) = 0
    rw [map_add, hm, hn, add_zero]

abbrev BoundaryFaceRing (s : Finset (Fin 6)) (a : Fin 6) :=
  AddMonoidAlgebra R (boundaryFaceMonoid s a)

private noncomputable def boundaryResidueMonomial {s : Finset (Fin 6)} (a : Fin 6)
    (m : characterMonoid s) : BoundaryFaceRing R s a :=
  if h : rayPairing a m = 0 then AddMonoidAlgebra.single ⟨m, h⟩ 1 else 0

set_option backward.isDefEq.respectTransparency false in
private noncomputable def boundaryResidueMonoidHom {s : Finset (Fin 6)} {a : Fin 6} (ha : a ∈ s) :
    Multiplicative (characterMonoid s) →* BoundaryFaceRing R s a where
  toFun m := boundaryResidueMonomial R a m.toAdd
  map_one' := by
    change boundaryResidueMonomial R a 0 = _
    simp [boundaryResidueMonomial, AddMonoidAlgebra.one_def] <;> rfl
  map_mul' m n := by
    change boundaryResidueMonomial R a (m.toAdd + n.toAdd) =
      boundaryResidueMonomial R a m.toAdd * boundaryResidueMonomial R a n.toAdd
    have hm : 0 ≤ rayPairing a m.toAdd := m.toAdd.property a ha
    have hn : 0 ≤ rayPairing a n.toAdd := n.toAdd.property a ha
    have hsum :
        rayPairing a (m.toAdd + n.toAdd : characterMonoid s) =
          rayPairing a m.toAdd + rayPairing a n.toAdd := map_add _ _ _
    by_cases h₁ : rayPairing a m.toAdd = 0 <;> by_cases h₂ : rayPairing a n.toAdd = 0
    · have h : rayPairing a (m.toAdd + n.toAdd : characterMonoid s) = 0 := by omega
      simp only [boundaryResidueMonomial, h, h₁, h₂, dif_pos, AddMonoidAlgebra.single_mul_single,
        mul_one] <;> rfl
    · have h : rayPairing a (m.toAdd + n.toAdd : characterMonoid s) ≠ 0 := by omega
      simp [boundaryResidueMonomial, h, h₁, h₂]
    · have h : rayPairing a (m.toAdd + n.toAdd : characterMonoid s) ≠ 0 := by omega
      simp [boundaryResidueMonomial, h, h₁, h₂]
    · have h : rayPairing a (m.toAdd + n.toAdd : characterMonoid s) ≠ 0 := by omega
      simp [boundaryResidueMonomial, h, h₁, h₂]

/-- Restriction to the boundary retains precisely the normal weight-zero
monomials. Nonnegative orders make this an algebra homomorphism. -/
noncomputable def boundaryResidueMap {s : Finset (Fin 6)} {a : Fin 6} (ha : a ∈ s) :
    ChartRing R s →ₐ[R] BoundaryFaceRing R s a :=
  AddMonoidAlgebra.lift R _ _ (boundaryResidueMonoidHom R ha)

@[simp]
theorem boundaryResidueMap_single {s : Finset (Fin 6)} {a : Fin 6} (ha : a ∈ s)
    (m : characterMonoid s) (r : R) :
    boundaryResidueMap R ha (AddMonoidAlgebra.single m r) =
      if h : rayPairing a m = 0 then AddMonoidAlgebra.single ⟨m, h⟩ r else 0 := by
  by_cases h : rayPairing a m = 0 <;>
    simp [boundaryResidueMap, boundaryResidueMonoidHom, boundaryResidueMonomial, h]

private noncomputable def boundaryResidueInclude (s : Finset (Fin 6)) (a : Fin 6) :
    BoundaryFaceRing R s a →ₐ[R] ChartRing R s :=
  AddMonoidAlgebra.mapDomainAlgHom R R (boundaryFaceMonoid s a).subtype

private theorem boundaryResidueInclude_single {s : Finset (Fin 6)} {a : Fin 6}
    (m : boundaryFaceMonoid s a) (r : R) :
    boundaryResidueInclude R s a (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single (m : characterMonoid s) r := by
  change AddMonoidAlgebra.mapDomain (boundaryFaceMonoid s a).subtype
    (AddMonoidAlgebra.single m r) = _
  rw [AddMonoidAlgebra.mapDomain_single]
  rfl

theorem boundaryResidueMap_surjective {s : Finset (Fin 6)} {a : Fin 6} (ha : a ∈ s) :
    Function.Surjective (boundaryResidueMap R ha) := by
  intro x
  refine ⟨boundaryResidueInclude R s a x, ?_⟩
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single m r =>
    rw [boundaryResidueInclude_single, boundaryResidueMap_single, dif_pos m.property]

set_option backward.isDefEq.respectTransparency false in
private theorem sub_boundaryResidue_mem {i : MaximalChart} {s : Finset (Fin 6)}
    (hs : s ⊆ chartFacets i) {a : Fin 6} (ha : a ∈ s) (x : ChartRing R s) :
    x - boundaryResidueInclude R s a (boundaryResidueMap R ha x) ∈
      Ideal.span {rayEquation R hs a} := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    rw [add_sub_add_comm]
    exact Ideal.add_mem _ hx hy
  | single m r =>
    rw [boundaryResidueMap_single]
    by_cases hm : rayPairing a m = 0
    · rw [dif_pos hm, boundaryResidueInclude_single, sub_self]
      exact Ideal.zero_mem _
    · rw [dif_neg hm, map_zero, sub_zero]
      let e := rayExponent hs a
      let d : characterMonoid s := ⟨(m : Character) - (e : Character), by
        intro b hb
        rw [map_sub, show rayPairing b e = (if b = a then 1 else 0) from rayExponent_pairing hs a hb]
        by_cases hba : b = a
        · subst b
          have hn : 0 ≤ rayPairing a m := m.property a ha
          simp only [if_true]
          omega
        · simp [hba, m.property b hb]⟩
      have hd : d + e = m := Subtype.ext (sub_add_cancel _ _)
      have hmul : AddMonoidAlgebra.single d r * rayEquation R hs a =
          AddMonoidAlgebra.single m r := by
        change AddMonoidAlgebra.single d r * AddMonoidAlgebra.single e 1 = _
        rw [AddMonoidAlgebra.single_mul_single, hd, mul_one]
      rw [← hmul]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_singleton _))

/-- The kernel of the weight-zero projection is the actual local boundary
ideal generated by the normal monomial. -/
theorem boundaryResidueMap_ker {i : MaximalChart} {s : Finset (Fin 6)}
    (hs : s ⊆ chartFacets i) {a : Fin 6} (ha : a ∈ s) :
    RingHom.ker (boundaryResidueMap R ha).toRingHom =
      Ideal.span {rayEquation R hs a} := by
  apply le_antisymm
  · intro x hx
    change boundaryResidueMap R ha x = 0 at hx
    simpa only [hx, map_zero, sub_zero] using sub_boundaryResidue_mem R hs ha x
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    change boundaryResidueMap R ha (rayEquation R hs a) = 0
    simp [rayEquation, rayExponent_pairing hs a ha]

end Uniruledness.AbelianCover
