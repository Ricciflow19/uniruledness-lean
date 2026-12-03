import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.AlgebraicGeometry.OpenImmersion
import Mathlib.RingTheory.Localization.Away.Basic
import Uniruledness.AppendixA.CharacterMonoids

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory

universe u

variable (R : Type u) [CommRing R]

/-- The monoid algebra of characters nonnegative on the rays in `s`. -/
abbrev ChartRing (s : Finset (Fin 6)) := AddMonoidAlgebra R (characterMonoid s)

private def natFinsuppAddEquiv : (Fin 3 →₀ ℕ) ≃+ (Fin 3 → ℕ) where
  toEquiv := Finsupp.equivFunOnFinite
  map_add' _ _ := rfl

/-- The chart associated with a maximal cone is a polynomial algebra in three variables. -/
noncomputable def maximalChartRingEquiv (i : MaximalChart) :
    ChartRing R (chartFacets i) ≃ₐ[R] MvPolynomial (Fin 3) R :=
  AddMonoidAlgebra.domCongr R R ((chartNatCoordinates i).trans natFinsuppAddEquiv.symm)

def faceScheme (s : Finset (Fin 6)) : Scheme := Spec (CommRingCat.of (ChartRing R s))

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
  exact AddMonoidAlgebra.mapDomain_injective (fun _ _ eq => Subtype.ext (congrArg Subtype.val eq))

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
  rw [CommRingCat.ofHom_comp, Spec.map_comp]
  rfl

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
  letI := f.toRingHom.toAlgebra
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
          restrictChartRing R h (AddMonoidAlgebra.single (denominatorCharacter hs t) 1) ^ n = _
        simp [hm]
  · intro a b eq
    change f a = f b at eq
    have hab := restrictChartRing_injective R h eq
    exact ⟨0, by rw [hab]⟩

theorem faceMap_isOpenImmersion (hs : s ⊆ chartFacets i) (h : t ⊆ s) :
    IsOpenImmersion (faceMap R h) := by
  letI := (restrictChartRing R h).toRingHom.toAlgebra
  letI : IsLocalization.Away (faceMonomial R hs t) (ChartRing R t) := faceIsLocalization R hs h
  exact IsOpenImmersion.of_isLocalization (faceMonomial R hs t)

theorem faceMap_range (hs : s ⊆ chartFacets i) (h : t ⊆ s) :
    Set.range (faceMap R h : faceScheme R t → faceScheme R s) =
      (PrimeSpectrum.basicOpen (faceMonomial R hs t) : Set (PrimeSpectrum (ChartRing R s))) := by
  letI := (restrictChartRing R h).toRingHom.toAlgebra
  letI : IsLocalization.Away (faceMonomial R hs t) (ChartRing R t) := faceIsLocalization R hs h
  exact PrimeSpectrum.localization_away_comap_range (ChartRing R t) (faceMonomial R hs t)

end Uniruledness.AppendixA
