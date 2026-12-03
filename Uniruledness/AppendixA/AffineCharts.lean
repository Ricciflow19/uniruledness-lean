import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.Tactic.Abel
import Uniruledness.AppendixA.CharacterMonoids

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

variable (R : Type u) [CommRing R]

/-- The monoid algebra of characters nonnegative on the rays in `s`. -/
abbrev ChartRing (s : Finset (Fin 6)) := AddMonoidAlgebra R (characterMonoid s)

private noncomputable def natFinsuppAddEquiv : (Fin 3 →₀ ℕ) ≃+ (Fin 3 → ℕ) where
  toEquiv := Finsupp.equivFunOnFinite
  map_add' _ _ := rfl

/-- The chart associated with a maximal cone is a polynomial algebra in three variables. -/
noncomputable def maximalChartRingEquiv (i : MaximalChart) :
    ChartRing R (chartFacets i) ≃ₐ[R] MvPolynomial (Fin 3) R :=
  AddMonoidAlgebra.domCongr R R ((chartNatCoordinates i).trans natFinsuppAddEquiv.symm)

theorem maximalChartRingEquiv_single (i : MaximalChart) (m : characterMonoid (chartFacets i)) (c : R) :
    maximalChartRingEquiv R i (AddMonoidAlgebra.single m c) =
      MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm (chartNatCoordinates i m)) c :=
  AddMonoidAlgebra.domCongr_single R R ((chartNatCoordinates i).trans natFinsuppAddEquiv.symm) m c

noncomputable def faceScheme (s : Finset (Fin 6)) : Scheme := Spec (CommRingCat.of (ChartRing R s))

noncomputable def maximalChartIso (i : MaximalChart) :
    faceScheme R (chartFacets i) ≅ Spec (CommRingCat.of (MvPolynomial (Fin 3) R)) :=
  Scheme.Spec.mapIso (maximalChartRingEquiv R i).toRingEquiv.toCommRingCatIso.symm.op

variable {s t q : Finset (Fin 6)}

noncomputable def restrictChartRing (h : t ⊆ s) : ChartRing R s →ₐ[R] ChartRing R t :=
  AddMonoidAlgebra.mapDomainAlgHom R R (restrictCharacter h)

@[simp] theorem restrictChartRing_single (h : t ⊆ s) (m : characterMonoid s) (c : R) :
    restrictChartRing R h (AddMonoidAlgebra.single m c) =
      AddMonoidAlgebra.single (restrictCharacter h m) c := by
  change AddMonoidAlgebra.mapDomain (restrictCharacter h) (AddMonoidAlgebra.single m c) = _
  simp

theorem restrictChartRing_injective (h : t ⊆ s) : Function.Injective (restrictChartRing R h) := by
  change Function.Injective (AddMonoidAlgebra.mapDomain (R := R) (restrictCharacter h))
  apply AddMonoidAlgebra.mapDomain_injective
  intro a b eq
  exact Subtype.ext (congrArg (fun x : characterMonoid t => (x : Character)) eq)

@[simp] theorem restrictChartRing_id :
    restrictChartRing R (Finset.Subset.rfl : s ⊆ s) = AlgHom.id R (ChartRing R s) := by
  have hid : restrictCharacter (Finset.Subset.rfl : s ⊆ s) = AddMonoidHom.id _ := by
    ext m
    rfl
  simp [restrictChartRing, hid]

theorem restrictChartRing_comp (h : t ⊆ s) (hq : q ⊆ t) :
    restrictChartRing R (hq.trans h) = (restrictChartRing R hq).comp (restrictChartRing R h) := by
  have hcomp : restrictCharacter (hq.trans h) =
      (restrictCharacter hq).comp (restrictCharacter h) := by
    ext m
    rfl
  simp [restrictChartRing, hcomp, AddMonoidAlgebra.mapDomainAlgHom_comp]

/-- The chart inclusion associated with passing from a cone to a face. -/
noncomputable def faceMap (h : t ⊆ s) : faceScheme R t ⟶ faceScheme R s :=
  Spec.map (CommRingCat.ofHom (restrictChartRing R h).toRingHom)

@[simp] theorem faceMap_id : faceMap R (Finset.Subset.rfl : s ⊆ s) = 𝟙 (faceScheme R s) := by
  simp [faceMap, faceScheme]

theorem faceMap_comp (h : t ⊆ s) (hq : q ⊆ t) :
    faceMap R (hq.trans h) = faceMap R hq ≫ faceMap R h := by
  rw [faceMap, restrictChartRing_comp]
  change Spec.map (CommRingCat.ofHom ((restrictChartRing R hq).toRingHom.comp
    (restrictChartRing R h).toRingHom)) = _
  simp only [CommRingCat.ofHom_comp, Spec.map_comp, faceMap]
  rfl

theorem faceMap_comp_apply (h : t ⊆ s) (hq : q ⊆ t) (z : faceScheme R q) :
    faceMap R h (faceMap R hq z) = faceMap R (hq.trans h) z :=
  (congrArg (fun f : faceScheme R q ⟶ faceScheme R s => f z) (faceMap_comp R h hq)).symm

variable {i : MaximalChart}

private def denominatorCharacter (hs : s ⊆ chartFacets i) (t : Finset (Fin 6)) :
    characterMonoid s := ⟨faceDenominator i t, faceDenominator_mem hs t⟩

/-- The monomial whose principal open cuts out the face chart. -/
noncomputable def faceMonomial (hs : s ⊆ chartFacets i) (t : Finset (Fin 6)) : ChartRing R s :=
  AddMonoidAlgebra.single (denominatorCharacter hs t) 1

/-- For a face inclusion, the enlarged chart ring is the localization at the face monomial. -/
theorem faceIsLocalization (hs : s ⊆ chartFacets i) (h : t ⊆ s) :
    letI := (restrictChartRing R h).toRingHom.toAlgebra
    IsLocalization.Away (faceMonomial R hs t) (ChartRing R t) := by
  let f := restrictChartRing R h
  let _ := f.toRingHom.toAlgebra
  let x := faceMonomial R hs t
  refine IsLocalization.Away.mk x ?_ ?_ ?_
  · change IsUnit (f x)
    let m : characterMonoid t := ⟨-faceDenominator i t, neg_faceDenominator_mem (h.trans hs)⟩
    let y : ChartRing R t := AddMonoidAlgebra.single m 1
    have hmul : f x * y = 1 := by
      have hm : restrictCharacter h (denominatorCharacter hs t) + m = 0 := by
        apply Subtype.ext
        change faceDenominator i t + -faceDenominator i t = 0
        exact add_neg_cancel _
      change restrictChartRing R h (AddMonoidAlgebra.single (denominatorCharacter hs t) 1) *
        AddMonoidAlgebra.single m 1 = 1
      simp [hm, AddMonoidAlgebra.one_def]
    exact ⟨⟨f x, y, hmul, by simpa [mul_comm] using hmul⟩, rfl⟩
  · intro z
    change ∃ (n : ℕ) (a : ChartRing R s), z * f x ^ n = f a
    induction z using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨0, 0, by simp⟩
    | add z w hz hw =>
        obtain ⟨n, a, ha⟩ := hz
        obtain ⟨m, b, hb⟩ := hw
        refine ⟨n + m, a * x ^ m + b * x ^ n, ?_⟩
        calc
          (z + w) * f x ^ (n + m) = (z * f x ^ n) * f x ^ m + (w * f x ^ m) * f x ^ n := by
            rw [pow_add]
            ring
          _ = f (a * x ^ m + b * x ^ n) := by rw [ha, hb, map_add, map_mul, map_mul, map_pow, map_pow]
    | single m c =>
        obtain ⟨n, hn⟩ := exists_add_faceDenominator_mem hs m.property
        let a : characterMonoid s := ⟨(m : Character) + n • faceDenominator i t, hn⟩
        have hm : m + n • restrictCharacter h (denominatorCharacter hs t) = restrictCharacter h a := by
          apply Subtype.ext
          rfl
        refine ⟨n, AddMonoidAlgebra.single a c, ?_⟩
        change AddMonoidAlgebra.single m c *
          restrictChartRing R h (AddMonoidAlgebra.single (denominatorCharacter hs t) 1) ^ n =
          restrictChartRing R h (AddMonoidAlgebra.single a c)
        simp [hm]
  · intro a b eq
    change f a = f b at eq
    have hab := restrictChartRing_injective R h eq
    exact ⟨0, by rw [hab]⟩

theorem faceMap_isOpenImmersion (hs : s ⊆ chartFacets i) (h : t ⊆ s) :
    IsOpenImmersion (faceMap R h) := by
  let _ := (restrictChartRing R h).toRingHom.toAlgebra
  let _ : IsLocalization.Away (faceMonomial R hs t) (ChartRing R t) := faceIsLocalization R hs h
  exact IsOpenImmersion.of_isLocalization (faceMonomial R hs t)

theorem faceMap_range (hs : s ⊆ chartFacets i) (h : t ⊆ s) :
    Set.range (faceMap R h : faceScheme R t → faceScheme R s) =
      (PrimeSpectrum.basicOpen (faceMonomial R hs t) : Set (PrimeSpectrum (ChartRing R s))) := by
  let _ := (restrictChartRing R h).toRingHom.toAlgebra
  let _ : IsLocalization.Away (faceMonomial R hs t) (ChartRing R t) := faceIsLocalization R hs h
  exact PrimeSpectrum.localization_away_comap_range (ChartRing R t) (faceMonomial R hs t)

private theorem intersectionDegrees (hs : s ⊆ chartFacets i) :
    faceDenominator i t + faceDenominator i q - faceDenominator i (t ∩ q) ∈ characterMonoid s ∧
    (2 : ℕ) • faceDenominator i (t ∩ q) - (faceDenominator i t + faceDenominator i q) ∈ characterMonoid s := by
  constructor <;> intro a ha <;>
    simp only [map_sub, map_add, map_nsmul, faceDenominator_pairing (hs ha), Finset.mem_inter] <;>
    by_cases ht : a ∈ t <;> by_cases hq : a ∈ q <;> norm_num [ht, hq]

/-- The face common to two subcharts gives the intersection of their principal opens. -/
theorem faceBasicOpen_inter (hs : s ⊆ chartFacets i) :
    PrimeSpectrum.basicOpen (faceMonomial R hs (t ∩ q)) =
      PrimeSpectrum.basicOpen (faceMonomial R hs t) ⊓ PrimeSpectrum.basicOpen (faceMonomial R hs q) := by
  let a := denominatorCharacter hs t
  let b := denominatorCharacter hs q
  let c := denominatorCharacter hs (t ∩ q)
  obtain ⟨hd, he⟩ := intersectionDegrees (t := t) (q := q) hs
  let d : characterMonoid s := ⟨faceDenominator i t + faceDenominator i q - faceDenominator i (t ∩ q), hd⟩
  let e : characterMonoid s := ⟨(2 : ℕ) • faceDenominator i (t ∩ q) - (faceDenominator i t + faceDenominator i q), he⟩
  have hcd : c + d = a + b := by
    apply Subtype.ext
    change faceDenominator i (t ∩ q) + (faceDenominator i t + faceDenominator i q -
      faceDenominator i (t ∩ q)) = faceDenominator i t + faceDenominator i q
    abel
  have habe : (a + b) + e = (2 : ℕ) • c := by
    apply Subtype.ext
    change (faceDenominator i t + faceDenominator i q) + ((2 : ℕ) • faceDenominator i (t ∩ q) -
      (faceDenominator i t + faceDenominator i q)) = (2 : ℕ) • faceDenominator i (t ∩ q)
    abel
  let x := faceMonomial R hs t
  let y := faceMonomial R hs q
  let z := faceMonomial R hs (t ∩ q)
  let D : ChartRing R s := AddMonoidAlgebra.single d 1
  let E : ChartRing R s := AddMonoidAlgebra.single e 1
  have hxy : z * D = x * y := by
    change AddMonoidAlgebra.single c (1 : R) * AddMonoidAlgebra.single d 1 =
      AddMonoidAlgebra.single a 1 * AddMonoidAlgebra.single b 1
    simp [hcd]
  have hz : (x * y) * E = z ^ 2 := by
    change (AddMonoidAlgebra.single a (1 : R) * AddMonoidAlgebra.single b 1) *
      AddMonoidAlgebra.single e 1 = AddMonoidAlgebra.single c 1 ^ 2
    simp only [AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_pow, mul_one, one_pow, habe]
  change PrimeSpectrum.basicOpen z = PrimeSpectrum.basicOpen x ⊓ PrimeSpectrum.basicOpen y
  rw [← PrimeSpectrum.basicOpen_mul x y]
  apply le_antisymm
  · calc
      PrimeSpectrum.basicOpen z = PrimeSpectrum.basicOpen (z ^ 2) :=
        (PrimeSpectrum.basicOpen_pow z 2 (by decide)).symm
      _ = PrimeSpectrum.basicOpen ((x * y) * E) := congrArg _ hz.symm
      _ ≤ PrimeSpectrum.basicOpen (x * y) := PrimeSpectrum.basicOpen_mul_le_left _ _
  · rw [← hxy]
    exact PrimeSpectrum.basicOpen_mul_le_left _ _

theorem faceMap_range_inter (hs : s ⊆ chartFacets i) (ht : t ⊆ s) (hq : q ⊆ s) :
    Set.range (faceMap R (Finset.inter_subset_left.trans ht) : faceScheme R (t ∩ q) → faceScheme R s) =
      Set.range (faceMap R ht : faceScheme R t → faceScheme R s) ∩
      Set.range (faceMap R hq : faceScheme R q → faceScheme R s) := by
  simp only [faceMap_range R hs, faceBasicOpen_inter R hs]
  rfl

end Uniruledness.AppendixA
