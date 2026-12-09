import Uniruledness.AppendixA.ToricHomogeneousCoordinates

/-!
# Dehomogenizing the vertex coordinates

Subtracting the degree times a vertex turns every homogeneous
exponent into a regular character on the corresponding affine chart.
-/

namespace Uniruledness.AppendixA

universe u

theorem toricHomogeneousExponent_feasible (e : toricHomogeneousMonoid) (a : Fin 6) :
    0 ≤ rayPairing a e.val.2 + (e.val.1 : ℤ) * facetSupport a := by
  refine AddSubmonoid.closure_induction (s := Set.range toricHomogeneousGenerator)
    (motive := fun m _ => 0 ≤ rayPairing a m.2 + (m.1 : ℤ) * facetSupport a)
    ?_ ?_ ?_ e.property
  · rintro _ ⟨i, rfl⟩
    simpa [toricHomogeneousGenerator] using toricHomogeneousWeight_feasible i a
  · simp
  · intro m n _ _ hm hn
    change 0 ≤ rayPairing a (m.2 + n.2) + ((m.1 + n.1 : ℕ) : ℤ) * facetSupport a
    rw [map_add, Nat.cast_add, add_mul]
    omega

/-- Normalize a homogeneous exponent by the degree times the chosen vertex. -/
def toricDehomogenizeExponent (i : MaximalChart) :
    toricHomogeneousMonoid →+ characterMonoid (chartFacets i) where
  toFun e := ⟨e.val.2 - e.val.1 • vertexCharacter (chartVertex i), by
    intro a ha
    have hV : rayPairing a (vertexCharacter (chartVertex i)) + facetSupport a = 0 := by
      simpa [vertexCharacter, facetSlack, rayPairing, Ray.dot, ha] using chartVertex_slack i a
    rw [map_sub, map_nsmul, nsmul_eq_mul]
    have hCoefficient : rayPairing a (vertexCharacter (chartVertex i)) = -facetSupport a := by omega
    rw [hCoefficient, mul_neg, sub_neg_eq_add]
    exact toricHomogeneousExponent_feasible e a⟩
  map_zero' := by
    apply Subtype.ext
    change (0 : Character) - (0 : ℕ) • vertexCharacter (chartVertex i) = 0
    simp
  map_add' e f := by
    apply Subtype.ext
    let x := vertexCharacter (chartVertex i)
    change e.val.2 + f.val.2 - (e.val.1 + f.val.1) • x =
      (e.val.2 - e.val.1 • x) + (f.val.2 - f.val.1 • x)
    rw [add_nsmul]
    abel

/-- Restricting normalization to a homogeneous degree is injective on the exponents. -/
theorem toricDehomogenizeExponent_injective_of_eq_degree (i : MaximalChart)
    {e f : toricHomogeneousMonoid} (hDegree : e.val.1 = f.val.1)
    (h : toricDehomogenizeExponent i e = toricDehomogenizeExponent i f) : e = f := by
  have hChar := congrArg Subtype.val h
  change e.val.2 - e.val.1 • vertexCharacter (chartVertex i) =
    f.val.2 - f.val.1 • vertexCharacter (chartVertex i) at hChar
  rw [hDegree] at hChar
  have hCoordinates : e.val.2 = f.val.2 := by
    have hSum := congrArg (fun v : Character => v + f.val.1 • vertexCharacter (chartVertex i)) hChar
    simpa only [sub_add_cancel] using hSum
  exact Subtype.ext (Prod.ext hDegree hCoordinates)

variable (R : Type u) [CommRing R]

/-- The ring map that sets the chosen vertex monomial to one. -/
noncomputable def toricDehomogenize (i : MaximalChart) :
    ToricHomogeneousRing R →ₐ[R] ChartRing R (chartFacets i) :=
  AddMonoidAlgebra.mapDomainAlgHom R R (toricDehomogenizeExponent i)

@[simp]
theorem toricDehomogenize_vertex (i : MaximalChart) :
    toricDehomogenize R i (toricHomogeneousMonomial R (Sum.inl i)) = 1 := by
  rw [toricDehomogenize, toricHomogeneousMonomial]
  change AddMonoidAlgebra.mapDomain (toricDehomogenizeExponent i)
    (AddMonoidAlgebra.single (toricHomogeneousExponent (Sum.inl i)) 1) = 1
  rw [AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.one_def]
  apply congrArg (fun m : characterMonoid (chartFacets i) => AddMonoidAlgebra.single m (1 : R))
  apply Subtype.ext
  change vertexCharacter (chartVertex i) - (1 : ℕ) • vertexCharacter (chartVertex i) = 0
  simp

theorem toricDehomogenize_edge (i : MaximalChart) (r : Fin 3) :
    toricDehomogenize R i (toricHomogeneousMonomial R (Sum.inr (i, r))) =
      chartCoordinateMonomial R i r := by
  rw [toricDehomogenize, toricHomogeneousMonomial, chartCoordinateMonomial]
  change AddMonoidAlgebra.mapDomain (toricDehomogenizeExponent i)
    (AddMonoidAlgebra.single (toricHomogeneousExponent (Sum.inr (i, r))) 1) =
      AddMonoidAlgebra.single _ 1
  rw [AddMonoidAlgebra.mapDomain_single]
  apply congrArg (fun m : characterMonoid (chartFacets i) => AddMonoidAlgebra.single m (1 : R))
  apply Subtype.ext
  change (vertexCharacter (chartVertex i) + dualCharacter i r) -
    (1 : ℕ) • vertexCharacter (chartVertex i) = dualCharacter i r
  rw [one_nsmul]
  abel

/-- Dehomogenization is injective on each fixed homogeneous degree. -/
theorem toricDehomogenize_injOn_grade (i : MaximalChart) (n : ℕ) :
    Set.InjOn (toricDehomogenize R i)
      (toricHomogeneousGrading R n : Set (ToricHomogeneousRing R)) := by
  intro a ha b hb h
  let S : Set toricHomogeneousMonoid := {e | toricHomogeneousDegree e = n}
  let g := toricDehomogenizeExponent i
  have hA : (a.coeff.support : Set toricHomogeneousMonoid) ⊆ S := fun e he => ha e he
  have hB : (b.coeff.support : Set toricHomogeneousMonoid) ⊆ S := fun e he => hb e he
  have hinj : Set.InjOn g S := by
    intro e he f hf heq
    have hDegree : e.val.1 = f.val.1 := (show toricHomogeneousDegree e = n from he).trans
      (show toricHomogeneousDegree f = n from hf).symm
    exact toricDehomogenizeExponent_injective_of_eq_degree i hDegree heq
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro e
  by_cases he : e ∈ S
  · have hc := congrArg (fun x : ChartRing R (chartFacets i) => x.coeff (g e)) h
    change Finsupp.mapDomain g a.coeff (g e) = Finsupp.mapDomain g b.coeff (g e) at hc
    rw [Finsupp.mapDomain_apply' S a.coeff hA hinj he,
      Finsupp.mapDomain_apply' S b.coeff hB hinj he] at hc
    exact hc
  · have hzeroA : a.coeff e = 0 := by
      by_contra hne
      exact he (hA (Finsupp.mem_support_iff.mpr hne))
    have hzeroB : b.coeff e = 0 := by
      by_contra hne
      exact he (hB (Finsupp.mem_support_iff.mpr hne))
    exact hzeroA.trans hzeroB.symm

end Uniruledness.AppendixA
