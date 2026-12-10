import Mathlib.LinearAlgebra.TensorProduct.Map
import Uniruledness.AbelianCover.CotangentAlgebraMaps
import Uniruledness.AbelianCover.ExteriorPowerSemilinear

/-!
# The canonical cube under maps of coefficient algebras
-/

namespace Uniruledness.AbelianCover

open scoped TensorProduct

noncomputable section

variable {K A B C : Type*} [CommRing K] [CommRing A] [CommRing B] [CommRing C]
variable [Algebra K A] [Algebra K B] [Algebra K C]

/-- Relative differentials of an algebra map, bundled as a map
semilinear over the two coefficient algebras. -/
def cotangentOfAlgHomSemilinear (f : A →ₐ[K] B) :
    Ω[A⁄K] →ₛₗ[f.toRingHom] Ω[B⁄K] where
  toFun := cotangentOfAlgHom f
  map_add' := (cotangentOfAlgHom f).map_add
  map_smul' := cotangentOfAlgHom_smul f

@[simp]
theorem cotangentOfAlgHomSemilinear_id :
    cotangentOfAlgHomSemilinear (AlgHom.id K A) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun (cotangentOfAlgHom_id (K := K) (A := A)) x

theorem cotangentOfAlgHomSemilinear_comp (f : A →ₐ[K] B) (g : B →ₐ[K] C) :
    letI : RingHomCompTriple f.toRingHom g.toRingHom (g.comp f).toRingHom := ⟨rfl⟩
    cotangentOfAlgHomSemilinear (g.comp f) =
      (cotangentOfAlgHomSemilinear g).comp (cotangentOfAlgHomSemilinear f) := by
  letI : RingHomCompTriple f.toRingHom g.toRingHom (g.comp f).toRingHom := ⟨rfl⟩
  apply LinearMap.ext
  intro x
  exact DFunLike.congr_fun (cotangentOfAlgHom_comp f g) x

/-- The tensor cube of the top relative wedge. -/
abbrev RelativeCanonicalCube (K A : Type*) [CommRing K] [CommRing A] [Algebra K A] (n : ℕ) :=
  (⋀[A]^n Ω[A⁄K]) ⊗[A] ((⋀[A]^n Ω[A⁄K]) ⊗[A] (⋀[A]^n Ω[A⁄K]))

/-- An algebra map induces a map of the canonical cubes by taking the
top exterior power and then the tensor cube of its differential map. -/
def canonicalCubeOfAlgHom (n : ℕ) (f : A →ₐ[K] B) :
    RelativeCanonicalCube K A n →ₛₗ[f.toRingHom] RelativeCanonicalCube K B n :=
  let p := exteriorPowerSemilinearMap n (cotangentOfAlgHomSemilinear f)
  TensorProduct.map p (TensorProduct.map p p)

theorem canonicalCubeOfAlgHom_wedges (n : ℕ) (f : A →ₐ[K] B)
    (x y z : Fin n → Ω[A⁄K]) :
    canonicalCubeOfAlgHom n f
        (exteriorPower.ιMulti A n x ⊗ₜ[A] (exteriorPower.ιMulti A n y ⊗ₜ[A] exteriorPower.ιMulti A n z)) =
      exteriorPower.ιMulti B n (cotangentOfAlgHom f ∘ x) ⊗ₜ[B]
        (exteriorPower.ιMulti B n (cotangentOfAlgHom f ∘ y) ⊗ₜ[B]
          exteriorPower.ιMulti B n (cotangentOfAlgHom f ∘ z)) := by
  simp only [canonicalCubeOfAlgHom, TensorProduct.map_tmul, exteriorPowerSemilinearMap_wedge] <;> rfl

@[simp]
theorem canonicalCubeOfAlgHom_id (n : ℕ) :
    canonicalCubeOfAlgHom n (AlgHom.id K A) = (LinearMap.id : RelativeCanonicalCube K A n →ₗ[A] _) := by
  let p := exteriorPowerSemilinearMap n (LinearMap.id : Ω[A⁄K] →ₗ[A] Ω[A⁄K])
  have hp : p = LinearMap.id := exteriorPowerSemilinearMap_id (R := A) (M := Ω[A⁄K]) n
  calc
    _ = TensorProduct.map p (TensorProduct.map p p) := by
      rw [canonicalCubeOfAlgHom, cotangentOfAlgHomSemilinear_id] <;> rfl
    _ = _ := by simp only [hp, TensorProduct.map_id]

theorem canonicalCubeOfAlgHom_comp (n : ℕ) (f : A →ₐ[K] B) (g : B →ₐ[K] C) :
    letI : RingHomCompTriple f.toRingHom g.toRingHom (g.comp f).toRingHom := ⟨rfl⟩
    canonicalCubeOfAlgHom n (g.comp f) = (canonicalCubeOfAlgHom n g).comp (canonicalCubeOfAlgHom n f) := by
  letI : RingHomCompTriple f.toRingHom g.toRingHom (g.comp f).toRingHom := ⟨rfl⟩
  simp only [canonicalCubeOfAlgHom, cotangentOfAlgHomSemilinear_comp, exteriorPowerSemilinearMap_comp,
    TensorProduct.map_comp]

end

end Uniruledness.AbelianCover
