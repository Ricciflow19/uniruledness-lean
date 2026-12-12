import Uniruledness.AbelianCover.ExteriorPowerSemilinear
import Uniruledness.AbelianCover.FractionCanonicalLattice
import Uniruledness.AbelianCover.RelativeCanonicalCubeAlgebraMaps
import Uniruledness.AbelianCover.TopExteriorPowerCubeBasis

/-!
# The canonical cube map to the common fraction field
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential Module
open scoped TensorProduct

universe u

noncomputable section

variable (K A L : Type u) [CommRing K] [CommRing A] [IsDomain A] [Field L]
variable [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]

private abbrev topWedge (S : Type u) [CommRing S] [Algebra K S] (n : ℕ) := ⋀[S]^n Ω[S⁄K]
private abbrev topCube (S : Type u) [CommRing S] [Algebra K S] (n : ℕ) :=
  topWedge K S n ⊗[S] (topWedge K S n ⊗[S] topWedge K S n)

private def fractionCotangentSemilinearMap : Ω[A⁄K] →ₛₗ[algebraMap A L] Ω[L⁄K] :=
  { toFun := KaehlerDifferential.map K K A L
    map_add' := (KaehlerDifferential.map K K A L).map_add
    map_smul' := fun r x =>
      ((KaehlerDifferential.map K K A L).map_smul r x).trans
        (IsScalarTower.algebraMap_smul L r (KaehlerDifferential.map K K A L x)).symm }

/-- Map the tensor cube of the top wedge into the fraction field,
viewed as a module over the affine coordinate ring. -/
def fractionCanonicalCubeMap (n : ℕ) :
    letI : Module A (topCube K L n) := Module.compHom _ (algebraMap A L)
    topCube K A n →ₗ[A] topCube K L n := by
  letI : Module A (topCube K L n) := Module.compHom _ (algebraMap A L)
  let p := exteriorPowerSemilinearMap n (fractionCotangentSemilinearMap K A L)
  let q := TensorProduct.map p (TensorProduct.map p p)
  exact { toFun := q, map_add' := q.map_add, map_smul' := fun r x => q.map_smulₛₗ r x }

set_option backward.isDefEq.respectTransparency false in
/-- The fraction-field map of canonical cubes is the functorial map
induced by the coordinate algebra inclusion. -/
theorem fractionCanonicalCubeMap_apply_algebraMap (n : ℕ) (x : topCube K A n) :
    fractionCanonicalCubeMap K A L n x =
      canonicalCubeOfAlgHom n (IsScalarTower.toAlgHom K A L) x := by
  let p := fractionCotangentSemilinearMap K A L
  let q := cotangentOfAlgHomSemilinear (IsScalarTower.toAlgHom K A L)
  have h : p = q := by
    apply LinearMap.ext
    intro y
    exact (cotangentOfAlgebraMap_apply (A := A) (B := L) y).symm
  change TensorProduct.map (exteriorPowerSemilinearMap n p)
      (TensorProduct.map (exteriorPowerSemilinearMap n p) (exteriorPowerSemilinearMap n p)) x =
    TensorProduct.map (exteriorPowerSemilinearMap n q)
      (TensorProduct.map (exteriorPowerSemilinearMap n q) (exteriorPowerSemilinearMap n q)) x
  rw [h]

theorem fractionCanonicalCubeMap_basis_one {n : ℕ} (b : Basis (Fin n) A Ω[A⁄K]) :
    fractionCanonicalCubeMap K A L n (topExteriorPowerCubeEquiv b 1) =
      topExteriorPowerCubeEquiv (fractionCotangentBasis K A L b) 1 := by
  rw [topExteriorPowerCubeEquiv_apply_one, topExteriorPowerCubeEquiv_apply_one]
  let p := exteriorPowerSemilinearMap n (fractionCotangentSemilinearMap K A L)
  let x := exteriorPower.ιMulti A n b
  change TensorProduct.map p (TensorProduct.map p p) (x ⊗ₜ[A] (x ⊗ₜ[A] x)) = _
  simp only [TensorProduct.map_tmul]
  have h : p x = exteriorPower.ιMulti L n (fractionCotangentBasis K A L b) := by
    rw [exteriorPowerSemilinearMap_wedge]
    apply congrArg (exteriorPower.ιMulti L n)
    funext i
    exact (fractionCotangentBasis_apply K A L b i).symm
  rw [h]

set_option maxHeartbeats 4300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The regular canonical cube maps injectively to the common field.
Its image is the affine span of the cube of the rational basis wedge. -/
theorem fractionCanonicalCubeMap_injective_range {n : ℕ} (b : Basis (Fin n) A Ω[A⁄K]) :
    letI : Module A (topCube K L n) := Module.compHom _ (algebraMap A L)
    let p := fractionCanonicalCubeMap K A L n
    Function.Injective p ∧
      p.range = Submodule.span A {topExteriorPowerCubeEquiv (fractionCotangentBasis K A L b) 1} := by
  letI : Module A (topCube K L n) := Module.compHom _ (algebraMap A L)
  let p := fractionCanonicalCubeMap K A L n
  let e := topExteriorPowerCubeEquiv b
  let E := topExteriorPowerCubeEquiv (fractionCotangentBasis K A L b)
  have hp (a : A) : p (e a) = a • E 1 := by
    have h : e a = a • e 1 := by rw [← e.map_smul, smul_eq_mul, mul_one]
    rw [h, map_smul, fractionCanonicalCubeMap_basis_one K A L b]
  constructor
  · intro x y h
    obtain ⟨a, rfl⟩ := e.surjective x
    obtain ⟨b₀, rfl⟩ := e.surjective y
    rw [hp, hp] at h
    apply congrArg e
    apply IsFractionRing.injective A L
    apply E.injective
    calc
      E (algebraMap A L a) = (algebraMap A L a) • E 1 := by rw [← E.map_smul, smul_eq_mul, mul_one]
      _ = (algebraMap A L b₀) • E 1 := h
      _ = E (algebraMap A L b₀) := by rw [← E.map_smul, smul_eq_mul, mul_one]
  · ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨a, rfl⟩ := e.surjective y
      exact Submodule.mem_span_singleton.mpr ⟨a, (hp a).symm⟩
    · intro hx
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
      exact ⟨e a, (hp a).trans ha⟩

end

end Uniruledness.AbelianCover
