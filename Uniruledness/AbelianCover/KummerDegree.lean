import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Uniruledness.AbelianCover.BranchData

/-!
# Degree of a triple Kummer extension

A proper image of the Galois action on the three roots would fix a nontrivial
monomial in the roots. Its cube would give a relation in the base field.
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

section CubePowers

variable {L : Type*} [Field L] {ζ : L}

private theorem cubePower_add (hζ : IsPrimitiveRoot ζ 3) (a b : ZMod 3) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [ZMod.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hζ.pow_eq_one

private theorem cubePower_pow (hζ : IsPrimitiveRoot ζ 3) (a b : ZMod 3) :
    (ζ ^ b.val) ^ a.val = ζ ^ (a * b).val := by
  rw [← pow_mul, mul_comm b.val, ZMod.val_mul]
  exact (pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hζ.pow_eq_one).symm

private theorem cubePower_injective (hζ : IsPrimitiveRoot ζ 3) :
    Function.Injective (fun a : ZMod 3 => ζ ^ a.val) := by
  intro a b hab
  have h := hζ.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) hab
  simpa only [ZMod.natCast_zmod_val] using congrArg (Nat.cast : ℕ → ZMod 3) h

end CubePowers

private theorem linearForm_coordinates (l : CoverCharacter →ₗ[ZMod 3] ZMod 3)
    (v : CoverCharacter) :
    l v = ∑ i : Fin 3, l (Pi.single i 1) * v i := by
  have hv : ∑ i : Fin 3, v i • (Pi.single i 1 : CoverCharacter) = v := by
    funext j
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [Pi.single_eq_of_ne (Ne.symm hij)]
    · simp
  calc
    l v = l (∑ i : Fin 3, v i • (Pi.single i 1 : CoverCharacter)) := congrArg l hv.symm
    _ = _ := by simp [map_sum, smul_eq_mul, mul_comm]

section Roots

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {ζ : K} (hζ : IsPrimitiveRoot ζ 3)
variable {f : Fin 3 → K} {t : Fin 3 → L}
variable (hf : ∀ i, f i ≠ 0) (ht : ∀ i, t i ^ 3 = algebraMap K L (f i))

include hf ht in
private theorem radical_ne_zero (i : Fin 3) : t i ≠ 0 := by
  intro h
  exact hf i ((algebraMap K L).injective (by simpa [h] using (ht i).symm))

include hζ hf ht in
private theorem radicalAction_exists (σ : Gal(L/K)) (i : Fin 3) :
    ∃ a : ZMod 3, σ (t i) = (algebraMap K L ζ) ^ a.val * t i := by
  have hζL := hζ.map_of_injective (algebraMap K L).injective
  have hCube : (σ (t i) / t i) ^ 3 = 1 := by
    rw [div_pow, ← map_pow, ht i, σ.commutes, div_self]
    exact (map_ne_zero (algebraMap K L)).mpr (hf i)
  obtain ⟨n, hn, he⟩ := hζL.eq_pow_of_pow_eq_one hCube
  refine ⟨n, ?_⟩
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn]
  exact (div_eq_iff (radical_ne_zero hf ht i)).mp he.symm

private noncomputable def radicalExponent (σ : Gal(L/K)) (i : Fin 3) : ZMod 3 :=
  (radicalAction_exists hζ hf ht σ i).choose

private theorem radicalExponent_spec (σ : Gal(L/K)) (i : Fin 3) :
    σ (t i) = (algebraMap K L ζ) ^ (radicalExponent hζ hf ht σ i).val * t i :=
  (radicalAction_exists hζ hf ht σ i).choose_spec

private noncomputable def radicalAction : Additive Gal(L/K) →+ CoverCharacter where
  toFun σ i := radicalExponent hζ hf ht σ.toMul i
  map_zero' := by
    funext i
    have hζL := hζ.map_of_injective (algebraMap K L).injective
    apply cubePower_injective hζL
    apply mul_right_cancel₀ (radical_ne_zero hf ht i)
    have h := radicalExponent_spec hζ hf ht 1 i
    simpa using h.symm
  map_add' σ τ := by
    funext i
    let a := radicalExponent hζ hf ht σ.toMul i
    let b := radicalExponent hζ hf ht τ.toMul i
    let c := radicalExponent hζ hf ht (σ.toMul * τ.toMul) i
    let u := algebraMap K L ζ
    have hu : IsPrimitiveRoot u 3 := hζ.map_of_injective (algebraMap K L).injective
    change c = a + b
    apply cubePower_injective hu
    apply mul_right_cancel₀ (radical_ne_zero hf ht i)
    calc
      u ^ c.val * t i = σ.toMul (τ.toMul (t i)) :=
        (radicalExponent_spec hζ hf ht (σ.toMul * τ.toMul) i).symm
      _ = σ.toMul (u ^ b.val * t i) :=
        congrArg σ.toMul (radicalExponent_spec hζ hf ht τ.toMul i)
      _ = u ^ b.val * (u ^ a.val * t i) := by
        rw [map_mul, map_pow, show σ.toMul u = u from σ.toMul.commutes ζ,
          radicalExponent_spec hζ hf ht σ.toMul i]
      _ = u ^ (a + b).val * t i := by rw [cubePower_add hu]; ring

private theorem radicalAction_injective
    (hgen : IntermediateField.adjoin K (Set.range t) = ⊤) :
    Function.Injective (radicalAction hζ hf ht) := by
  intro σ τ h
  change σ.toMul = τ.toMul
  ext y
  have hy : y ∈ IntermediateField.adjoin K (Set.range t) := by rw [hgen]; trivial
  refine IntermediateField.adjoin_induction K (motive := fun z _ => σ.toMul z = τ.toMul z)
    ?_ ?_ ?_ ?_ ?_ hy
  · rintro _ ⟨i, rfl⟩
    have hi := congrFun h i
    change radicalExponent hζ hf ht σ.toMul i = radicalExponent hζ hf ht τ.toMul i at hi
    rw [radicalExponent_spec hζ hf ht σ.toMul i, radicalExponent_spec hζ hf ht τ.toMul i, hi]
  · intro b
    rw [σ.toMul.commutes, τ.toMul.commutes]
  · intro u v _ _ hu hv
    simp only [map_add, hu, hv]
  · intro u _ hu
    simp only [map_inv₀, hu]
  · intro u v _ _ hu hv
    simp only [map_mul, hu, hv]

include hζ hf ht in
private theorem radicalAction_monomial (σ : Gal(L/K)) (a : CoverCharacter) :
    σ (∏ i : Fin 3, t i ^ (a i).val) =
      (algebraMap K L ζ) ^ (∑ i : Fin 3, a i * radicalAction hζ hf ht (.ofMul σ) i).val *
        ∏ i : Fin 3, t i ^ (a i).val := by
  let s := radicalAction hζ hf ht (.ofMul σ)
  let u := algebraMap K L ζ
  have hu : IsPrimitiveRoot u 3 := hζ.map_of_injective (algebraMap K L).injective
  have hσ (i : Fin 3) : σ (t i) = u ^ (s i).val * t i :=
    radicalExponent_spec hζ hf ht σ i
  have hProd : (∏ i : Fin 3, u ^ (a i * s i).val) = u ^ (∑ i : Fin 3, a i * s i).val := by
    rw [Fin.prod_univ_three, Fin.sum_univ_three, cubePower_add hu, cubePower_add hu]
  change σ (∏ i : Fin 3, t i ^ (a i).val) =
    u ^ (∑ i : Fin 3, a i * s i).val * ∏ i : Fin 3, t i ^ (a i).val
  simp only [map_prod, map_pow, hσ, mul_pow, cubePower_pow hu]
  rw [Finset.prod_mul_distrib, hProd]

private theorem radicalAction_surjective [FiniteDimensional K L] [IsGalois K L]
    (hIndependent : ∀ (a : CoverCharacter) (b : K), b ^ 3 = ∏ i, f i ^ (a i).val → a = 0) :
    Function.Surjective (radicalAction hζ hf ht) := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨by decide⟩
  let ψ := radicalAction hζ hf ht
  let U : Submodule (ZMod 3) CoverCharacter :=
    { ψ.range with
      smul_mem' := fun c v hv => by
        rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
        exact ψ.range.nsmul_mem hv _ }
  by_contra h
  have hU : U < ⊤ := lt_top_iff_ne_top.mpr (fun he => h fun v => by
    have hv : v ∈ U := he.symm ▸ Submodule.mem_top
    exact hv)
  obtain ⟨l, hl, hKer⟩ := Submodule.exists_le_ker_of_lt_top (K := ZMod 3) (V := CoverCharacter) U hU
  let a : CoverCharacter := fun i => l (Pi.single i 1)
  have ha : a ≠ 0 := by
    intro ha
    apply hl
    apply LinearMap.ext
    intro v
    change l v = 0
    rw [linearForm_coordinates]
    change (∑ i : Fin 3, a i * v i) = 0
    simp [ha]
  let y : L := ∏ i : Fin 3, t i ^ (a i).val
  have hFix (σ : Gal(L/K)) : σ y = y := by
    let s := ψ (Additive.ofMul σ)
    have hs : l s = 0 := hKer (show s ∈ U from ⟨Additive.ofMul σ, rfl⟩)
    have hDot : ∑ i : Fin 3, a i * s i = 0 := (linearForm_coordinates l s).symm.trans hs
    calc
      σ y = (algebraMap K L ζ) ^ (∑ i : Fin 3, a i * s i).val * y :=
        radicalAction_monomial hζ hf ht σ a
      _ = y := by rw [hDot, ZMod.val_zero, pow_zero, one_mul]
  obtain ⟨b, hb⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := K) y).mpr hFix
  apply ha
  apply hIndependent a b
  apply (algebraMap K L).injective
  rw [map_pow, hb, map_prod]
  change (∏ i : Fin 3, t i ^ (a i).val) ^ 3 = ∏ i : Fin 3, algebraMap K L (f i ^ (a i).val)
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro i _
  rw [← pow_mul, Nat.mul_comm (a i).val 3, pow_mul, ht i, map_pow]

include hζ hf ht in
/-- The exponents of the three radicals identify the Galois group with
the additive group of triples of residues modulo three. -/
noncomputable def kummerRadicalGaloisEquiv [FiniteDimensional K L] [IsGalois K L]
    (hgen : IntermediateField.adjoin K (Set.range t) = ⊤)
    (hIndependent : ∀ (a : CoverCharacter) (b : K), b ^ 3 = ∏ i, f i ^ (a i).val → a = 0) :
    Additive Gal(L/K) ≃+ CoverCharacter :=
  AddEquiv.ofBijective (radicalAction hζ hf ht)
    ⟨radicalAction_injective hζ hf ht hgen, radicalAction_surjective hζ hf ht hIndependent⟩

include hζ hf ht in
/-- A monomial of the cubic radicals is an eigenvector. Its eigenvalue
is the pairing of the character and the three Galois coordinates. -/
theorem kummerRadicalGaloisEquiv_monomial [FiniteDimensional K L] [IsGalois K L]
    (hgen : IntermediateField.adjoin K (Set.range t) = ⊤)
    (hIndependent : ∀ (a : CoverCharacter) (b : K), b ^ 3 = ∏ i, f i ^ (a i).val → a = 0)
    (σ : Gal(L/K)) (a : CoverCharacter) :
    σ (∏ i : Fin 3, t i ^ (a i).val) =
      (algebraMap K L ζ) ^
        (∑ i : Fin 3, a i * kummerRadicalGaloisEquiv hζ hf ht hgen hIndependent (.ofMul σ) i).val *
        ∏ i : Fin 3, t i ^ (a i).val :=
  radicalAction_monomial hζ hf ht σ a

include hζ hf ht in
/-- Three independent cube classes generate a degree-27 extension by their cubic radicals. -/
theorem finrank_eq_twentySeven_of_cubeRoots [FiniteDimensional K L] [IsGalois K L]
    (hgen : IntermediateField.adjoin K (Set.range t) = ⊤)
    (hIndependent : ∀ (a : CoverCharacter) (b : K), b ^ 3 = ∏ i, f i ^ (a i).val → a = 0) :
    Module.finrank K L = 27 := by
  let e := kummerRadicalGaloisEquiv hζ hf ht hgen hIndependent
  rw [← IsGalois.card_aut_eq_finrank]
  exact (Nat.card_congr e.toEquiv).trans (by rw [Nat.card_eq_fintype_card, coverCharacter_card])

end Roots

end Uniruledness.AbelianCover
