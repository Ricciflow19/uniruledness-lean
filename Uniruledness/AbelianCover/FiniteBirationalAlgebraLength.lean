import Uniruledness.AbelianCover.ScalarQuotientLengthStable
import Uniruledness.AbelianCover.TorsionModuleFiniteLength
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Local length invariance under finite birational extensions
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable (R S F : Type*) [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
  [CommRing S] [IsDomain S] [Field F] [Algebra R S] [Module.Finite R S]
  [Algebra R F] [Algebra S F] [IsScalarTower R S F] [IsFractionRing R F] [IsFractionRing S F]

private abbrev B := (Algebra.linearMap R S).range

include F

/-- Clearing denominators of a finite set of generators of a finite
birational extension gives a common nonzero scalar whose multiples
land in the original domain. -/
theorem finiteBirationalAlgebra_exists_commonDenominator :
    ∃ b : R, b ≠ 0 ∧ ∀ x : S, b • x ∈ B R S := by
  classical
  obtain ⟨n,g,hg⟩ := Module.Finite.exists_fin (R := R) (M := S)
  have hfrac (i : Fin n) := IsFractionRing.div_surjective R (algebraMap S F (g i))
  choose r d hd h using hfrac
  let b := ∏ i, d i
  have hb : b ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun i _ => mem_nonZeroDivisors_iff_ne_zero.mp (hd i))
  let e : S →ₗ[R] S := b • LinearMap.id
  have he : Submodule.span R (Set.range g) ≤ (B R S).comap e := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,hc⟩ := Finset.dvd_prod_of_mem d (Finset.mem_univ i)
    have hdc : algebraMap R F (d i) ≠ 0 :=
      fun h0 => mem_nonZeroDivisors_iff_ne_zero.mp (hd i)
        (IsFractionRing.injective R F (h0.trans (map_zero _).symm))
    change b • g i ∈ (Algebra.linearMap R S).range
    refine ⟨r i * c, ?_⟩
    apply IsFractionRing.injective S F
    change algebraMap S F (algebraMap R S (r i * c)) = algebraMap S F (b • g i)
    simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply R S F]
    rw [← h i, show b = d i * c from hc, map_mul]
    calc
      algebraMap R F (r i) * algebraMap R F c =
          (algebraMap R F (r i) / algebraMap R F (d i) * algebraMap R F (d i)) *
            algebraMap R F c := by rw [div_mul_cancel₀ _ hdc]
      _ = (algebraMap R F (d i) * algebraMap R F c) *
            (algebraMap R F (r i) / algebraMap R F (d i)) := by ring
  rw [hg] at he
  exact ⟨b,hb,fun x => he (Submodule.mem_top : x ∈ ⊤)⟩

/-- The cokernel of the inclusion of one-dimensional Noetherian
domains in a finite birational extension has finite length. -/
theorem finiteBirationalAlgebra_cokernel_length_ne_top :
    Module.length R (S ⧸ B R S) ≠ ⊤ := by
  obtain ⟨b,hb,hbS⟩ := finiteBirationalAlgebra_exists_commonDenominator R S F
  apply finiteModule_length_ne_top_of_annihilated b hb
  intro x
  obtain ⟨y,rfl⟩ := (B R S).mkQ_surjective x
  rw [Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (hbS y)

/-- In a finite birational extension, the length of the principal
quotient over the original ring equals the length of the extended
principal quotient, still measured over the original ring. -/
theorem finiteBirationalAlgebra_principal_quotient_length (a : R) (ha : a ≠ 0) :
    Ring.ord R a = Module.length R (S ⧸ Ideal.span {algebraMap R S a}) := by
  let i := Algebra.linearMap R S
  have hi : Function.Injective i := by
    intro x y hxy
    apply IsFractionRing.injective R F
    have hh := congrArg (algebraMap S F) hxy
    change algebraMap S F (algebraMap R S x) = algebraMap S F (algebraMap R S y) at hh
    simpa only [← IsScalarTower.algebraMap_apply R S F] using hh
  let E : R ≃ₗ[R] B R S := LinearEquiv.ofInjective i hi
  have hE : Submodule.map E.toLinearMap (Ideal.span {a} : Submodule R R) =
      (a • (LinearMap.id : B R S →ₗ[R] B R S)).range := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton'.mp hy
      exact ⟨E z, by change a • E z = E (z * a); rw [← E.map_smul]; congr 1; exact mul_comm _ _⟩
    · rintro ⟨y,rfl⟩
      obtain ⟨z,rfl⟩ := E.surjective y
      refine ⟨a * z,Ideal.mem_span_singleton.mpr (dvd_mul_right a z),?_⟩
      exact E.map_smul a z
  let G : (R ⧸ Ideal.span {a}) ≃ₗ[R] (B R S ⧸ (a • (LinearMap.id : B R S →ₗ[R] B R S)).range) :=
    Submodule.Quotient.equiv _ _ E hE
  have haS : algebraMap R S a ≠ 0 := fun h =>
    ha (hi (h.trans (map_zero _).symm))
  have hinj : Function.Injective (fun x : S => a • x) := by
    intro x y hxy
    exact mul_left_cancel₀ haS (by simpa only [Algebra.smul_def] using hxy)
  have hlen := scalarQuotient_length_eq_of_finiteCokernel a (B R S) hinj
    (finiteBirationalAlgebra_cokernel_length_ne_top R S F)
  have hspan : (a • (LinearMap.id : S →ₗ[R] S)).range =
      (Ideal.span {algebraMap R S a} : Submodule S S).restrictScalars R := by
    ext x
    change (∃ y : S, a • y = x) ↔ x ∈ Ideal.span {algebraMap R S a}
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨y,rfl⟩
      exact ⟨y,by rw [Algebra.smul_def, mul_comm]⟩
    · rintro ⟨y,rfl⟩
      exact ⟨y,by rw [Algebra.smul_def, mul_comm]⟩
  change Module.length R (R ⧸ Ideal.span {a}) = _
  rw [G.length_eq, hlen, hspan]
  rfl

end

end Uniruledness.AbelianCover
