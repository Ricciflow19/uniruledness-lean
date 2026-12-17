import Mathlib.RingTheory.Kaehler.Basic

/-!
# Functorial restriction of Kähler differentials along algebra maps
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

variable {K A B C : Type*} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra K A] [Algebra K B] [Algebra K C]

/-- The induced map of differentials is linear over the common coefficient
ring. Its auxiliary algebra structures are determined by the given map. -/
noncomputable def cotangentOfAlgHom (f : A →ₐ[K] B) : Ω[A⁄K] →ₗ[K] Ω[B⁄K] := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun k => (f.commutes k).symm)
  exact (KaehlerDifferential.map K K A B).restrictScalars K

@[simp]
theorem cotangentOfAlgHom_D (f : A →ₐ[K] B) (a : A) :
    cotangentOfAlgHom f (D K A a) = D K B (f a) := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun k => (f.commutes k).symm)
  exact KaehlerDifferential.map_D K K A B a

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of differentials transports multiplication of a form by a
section through the same algebra map. -/
theorem cotangentOfAlgHom_smul (f : A →ₐ[K] B) (a : A) (x : Ω[A⁄K]) :
    cotangentOfAlgHom f (a • x) = f a • cotangentOfAlgHom f x := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun k => (f.commutes k).symm)
  let F := KaehlerDifferential.map K K A B
  change F (a • x) = (algebraMap A B a) • F x
  rw [IsScalarTower.algebraMap_smul B]
  exact F.map_smul a x

section

variable [Algebra A B] [IsScalarTower K A B]

set_option backward.isDefEq.respectTransparency false in
theorem cotangentOfAlgebraMap_apply (x : Ω[A⁄K]) :
    cotangentOfAlgHom (IsScalarTower.toAlgHom K A B) x = KaehlerDifferential.map K K A B x := by
  let a := IsScalarTower.toAlgHom K A B
  let E : Ω[A⁄K] →ₗ[A] Ω[B⁄K] :=
    { toFun := cotangentOfAlgHom a
      map_add' := map_add (cotangentOfAlgHom a)
      map_smul' := fun r y => by
        rw [RingHom.id_apply, cotangentOfAlgHom_smul]
        exact IsScalarTower.algebraMap_smul B r ((cotangentOfAlgHom a) y) }
  have he : E = KaehlerDifferential.map K K A B := by
    apply Derivation.liftKaehlerDifferential_unique
    apply DFunLike.ext
    intro y
    change E (D K A y) = KaehlerDifferential.map K K A B (D K A y)
    rw [show E (D K A y) = cotangentOfAlgHom a (D K A y) from rfl, cotangentOfAlgHom_D, map_D]
    rfl
  exact DFunLike.congr_fun he x

end

set_option backward.isDefEq.respectTransparency false in
theorem cotangentOfAlgHom_comp (f : A →ₐ[K] B) (g : B →ₐ[K] C) :
    cotangentOfAlgHom (g.comp f) = (cotangentOfAlgHom g).comp (cotangentOfAlgHom f) := by
  letI : Algebra A B := f.toRingHom.toAlgebra
  letI : Algebra B C := g.toRingHom.toAlgebra
  letI : Algebra A C := (g.comp f).toRingHom.toAlgebra
  letI : IsScalarTower K A B := IsScalarTower.of_algebraMap_eq (fun k => (f.commutes k).symm)
  letI : IsScalarTower K B C := IsScalarTower.of_algebraMap_eq (fun k => (g.commutes k).symm)
  letI : IsScalarTower K A C := IsScalarTower.of_algebraMap_eq (fun k => ((g.comp f).commutes k).symm)
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  let p := KaehlerDifferential.map K K A C
  let q := ((KaehlerDifferential.map K K B C).restrictScalars A).comp
    (KaehlerDifferential.map K K A B)
  have h : p = q := by
    apply Derivation.liftKaehlerDifferential_unique
    apply DFunLike.ext
    intro a
    change KaehlerDifferential.map K K A C (D K A a) =
      KaehlerDifferential.map K K B C (KaehlerDifferential.map K K A B (D K A a))
    rw [KaehlerDifferential.map_D, KaehlerDifferential.map_D, KaehlerDifferential.map_D] <;> rfl
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun h x

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem cotangentOfAlgHom_id : cotangentOfAlgHom (AlgHom.id K A) = LinearMap.id := by
  letI : Algebra A A := (AlgHom.id K A).toRingHom.toAlgebra
  letI : IsScalarTower K A A := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h : KaehlerDifferential.map K K A A = LinearMap.id := by
    apply Derivation.liftKaehlerDifferential_unique
    apply DFunLike.ext
    intro a
    change KaehlerDifferential.map K K A A (D K A a) = D K A a
    rw [KaehlerDifferential.map_D] <;> rfl
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun h x

end Uniruledness.AbelianCover
