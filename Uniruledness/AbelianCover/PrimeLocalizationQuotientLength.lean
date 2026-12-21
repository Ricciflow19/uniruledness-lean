import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Instances

/-!
# Localizing a quotient at a prime and its local length
-/

namespace Uniruledness.AbelianCover

noncomputable section

variable {B : Type*} [CommRing B] (I : Ideal B) (q : Ideal (B ⧸ I)) [q.IsPrime]

private abbrev p := q.comap (Ideal.Quotient.mk I)

local instance comapPrime : (p I q).IsPrime := Ideal.IsPrime.comap (Ideal.Quotient.mk I)

private abbrev L := Localization.AtPrime (p I q)
private abbrev Q := L I q ⧸ I.map (algebraMap B (L I q))

private theorem primeCompl_map_eq :
    Algebra.algebraMapSubmonoid (B ⧸ I) (p I q).primeCompl = q.primeCompl := by
  ext z
  change z ∈ (p I q).primeCompl.map (Ideal.Quotient.mk I).toMonoidHom ↔ z ∈ q.primeCompl
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hz
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨x,hz,rfl⟩

/-- Localizing a ring quotient at a prime agrees with first localizing
at its preimage prime and then taking the extended ideal quotient. -/
def primeLocalizationQuotientEquiv :
    Localization.AtPrime q ≃ₐ[B ⧸ I] Q I q := by
  letI : IsLocalization q.primeCompl (Q I q) :=
    primeCompl_map_eq I q ▸
      IsLocalization.instQuotientIdealAlgebraMapSubmonoidMapRingHomAlgebraMap (p I q).primeCompl (L I q) I
  exact IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (Q I q)

/-- The local length of the localized quotient may equally be computed
as module length over the localization of the original ring. -/
theorem primeLocalizationQuotient_length :
    Module.length (Localization.AtPrime q) (Localization.AtPrime q) =
      Module.length (L I q) (Q I q) := by
  let A := Localization.AtPrime q
  let C := Q I q
  let e : A ≃+* C := (primeLocalizationQuotientEquiv I q).toRingEquiv
  letI : Algebra A C := e.toRingHom.toAlgebra
  let F : A ≃ₗ[A] C :=
    { e.toAddEquiv with
      map_smul' := fun r x => by
        change e (r * x) = e r * e x
        exact e.map_mul r x }
  have h₁ : Module.length A A = Module.length A C := F.length_eq
  have h₂ : Module.length A C = Module.length C C :=
    Module.length_eq_of_surjective (R := C) (S := A) (M := C) e.surjective
  have h₃ : Module.length (L I q) C = Module.length C C :=
    Module.length_eq_of_surjective (R := C) (S := L I q) (M := C) Ideal.Quotient.mk_surjective
  exact h₁.trans (h₂.trans h₃.symm)

variable (K : Type*) [Field K] [Algebra K B]

set_option maxHeartbeats 5000000 in
/-- Localization before and after quotienting has the same residue
field, with its algebra structure over the ground field. -/
def primeLocalizationQuotient_residueFieldEquiv :
    IsLocalRing.ResidueField (L I q) ≃ₐ[K] IsLocalRing.ResidueField (Localization.AtPrime q) := by
  let A := Localization.AtPrime q
  let J := I.map (algebraMap B (L I q))
  letI : IsScalarTower K (B ⧸ I) (Q I q) := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  let e : Q I q ≃ₐ[K] A := (primeLocalizationQuotientEquiv I q).symm.restrictScalars K
  let f : L I q →ₐ[K] A := e.toAlgHom.comp (Ideal.Quotient.mkₐ K J)
  have hf : Function.Surjective f := e.surjective.comp Ideal.Quotient.mk_surjective
  letI : IsLocalHom f := ⟨(IsLocalHom.of_surjective f.toRingHom hf).map_nonunit⟩
  let g := IsLocalRing.ResidueField.mapAlgHom f
  have hg : Function.Surjective g := by
    intro z
    obtain ⟨y,rfl⟩ := IsLocalRing.residue_surjective (R := A) z
    obtain ⟨x,rfl⟩ := hf y
    exact ⟨IsLocalRing.residue (L I q) x,IsLocalRing.ResidueField.mapAlgHom_residue f x⟩
  exact AlgEquiv.ofBijective g ⟨g.toRingHom.injective,hg⟩

end

end Uniruledness.AbelianCover
