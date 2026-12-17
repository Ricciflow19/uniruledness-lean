import Mathlib.AlgebraicGeometry.AffineScheme
import Uniruledness.AbelianCover.CanonicalCubeLocalizationFrame
import Uniruledness.AbelianCover.SchemeCanonicalCubePresheafFrame
import Uniruledness.AbelianCover.SchemeCanonicalCubeRestriction

/-!
# Trivialization of the actual canonical cube on an affine scheme
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

private abbrev A (U : X.Opens) := (schemeSectionsOver K f).obj (op U)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 13500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem affineCanonicalCubeFrame_on_basicOpen [IsAffine X] {n : ℕ}
    (b : Basis (Fin n) (A K f ⊤) Ω[A K f ⊤⁄K])
    (s : (schemeCanonicalCubePresheaf K f n).obj (op (⊤ : X.Opens)))
    (hs : Function.Bijective (fun a : Γ(X, ⊤) => a • s))
    (r : Γ(X, ⊤)) : Function.Bijective (fun a : Γ(X, X.basicOpen r) => a •
      (schemeCanonicalCubePresheaf K f n).map (homOfLE (le_top : X.basicOpen r ≤ ⊤)).op s) := by
  let P := schemeCanonicalCubePresheaf K f n
  let R := A K f ⊤
  let e := topExteriorPowerCubeEquiv b
  let s₀ : P.obj (op (⊤ : X.Opens)) := e 1
  obtain ⟨a, ha⟩ := e.surjective s
  obtain ⟨c, hc⟩ := hs.surjective s₀
  let c' : R := c
  have hUnit : c' * a = 1 := by
    apply e.injective
    change e (c' • a) = e 1
    rw [e.map_smul, ha]
    exact hc
  let u : Rˣ := ⟨a, c', (mul_comm a c').trans hUnit, hUnit⟩
  have hTop : s = (u : R) • s₀ := by
    change s = a • e 1
    rw [← e.map_smul, smul_eq_mul, mul_one, ha]
  let T := X.basicOpen r
  let B := A K f T
  let j : op (⊤ : X.Opens) ⟶ op T := (homOfLE le_top).op
  let q : R →ₐ[K] B := ((schemeSectionsOver K f).map j).hom
  letI : Algebra R B := q.toRingHom.toAlgebra
  letI : IsScalarTower K R B := IsScalarTower.of_algebraMap_eq (fun a => (q.commutes a).symm)
  let t : R := r
  letI : IsLocalization (Submonoid.powers t) B := (isAffineOpen_top X).isLocalization_basicOpen r
  let E := topExteriorPowerCubeEquiv (localizationCotangentBasis K R B (Submonoid.powers t) b)
  have hq : q = IsScalarTower.toAlgHom K R B := AlgHom.ext fun _ => rfl
  have hS₀ : canonicalCubeOfAlgHom n q s₀ = E 1 :=
    (congrArg (fun l : R →ₐ[K] B => canonicalCubeOfAlgHom n l s₀) hq).trans
      (canonicalCubeOfAlgHom_localization_frame K R B (Submonoid.powers t) b)
  let v := u.map q.toRingHom.toMonoidHom
  have hS : (P.map j).hom s = (v : B) • E 1 := by
    rw [schemeCanonicalCubePresheaf_map_apply]
    change canonicalCubeOfAlgHom n q s = _
    rw [hTop, map_smulₛₗ, hS₀] <;> rfl
  have hE (d : B) : d • (v : B) • E 1 = E (d * (v : B)) := by
    rw [← mul_smul, ← E.map_smul, smul_eq_mul, mul_one]
  have hMul : Function.Bijective (fun d : B => d * (v : B)) := by
    constructor
    · intro x y h
      have h' := congrArg (fun d : B => d * (↑(v⁻¹) : B)) h
      change (x * (v : B)) * (↑(v⁻¹) : B) = (y * (v : B)) * (↑(v⁻¹) : B) at h'
      simpa [mul_assoc] using h'
    · intro x
      exact ⟨x * (↑(v⁻¹) : B), by change (x * (↑(v⁻¹) : B)) * (v : B) = x; simp [mul_assoc]⟩
  let r' (d : B) : P.obj (op T) := E (d * (v : B))
  have hBij : Function.Bijective r' := E.bijective.comp hMul
  have hr (d : Γ(X, T)) : d • ((P.map j).hom s : P.obj (op T)) = r' d := by
    rw [hS]
    exact hE d
  constructor
  · intro x y hxy
    exact hBij.injective ((hr x).symm.trans (hxy.trans (hr y)))
  · intro y
    obtain ⟨x, hx⟩ := hBij.surjective y
    exact ⟨x, (hr x).trans hx⟩

/-- A generator of the affine canonical cube determines a
trivialization of the actual sheafified line with that generator. -/
def affineCanonicalCubeTrivializationOfFrame [IsAffine X] {n : ℕ}
    (b : Basis (Fin n) (A K f ⊤) Ω[A K f ⊤⁄K])
    (s : (schemeCanonicalCubePresheaf K f n).obj (op (⊤ : X.Opens)))
    (hs : Function.Bijective (fun a : Γ(X, ⊤) => a • s)) : structureModule X ≅ schemeCanonicalCube K f n :=
  schemeCanonicalCube_trivializationOfPresheafFrame K f n (isBasis_basicOpen X) s (by
    rintro U ⟨r, rfl⟩
    exact affineCanonicalCubeFrame_on_basicOpen K f b s hs r)

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine comparison takes the unit section to the sheafification
of the chosen affine generator. -/
theorem affineCanonicalCubeTrivializationOfFrame_apply_one [IsAffine X] {n : ℕ}
    (b : Basis (Fin n) (A K f ⊤) Ω[A K f ⊤⁄K])
    (s : (schemeCanonicalCubePresheaf K f n).obj (op (⊤ : X.Opens)))
    (hs : Function.Bijective (fun a : Γ(X, ⊤) => a • s)) :
    (affineCanonicalCubeTrivializationOfFrame K f b s hs).hom.app ⊤ (1 : Γ(X, ⊤)) =
      ((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).unit.app
        (schemeCanonicalCubePresheaf K f n)).app (op (⊤ : X.Opens)) s := by
  unfold affineCanonicalCubeTrivializationOfFrame
  rw [schemeCanonicalCube_trivializationOfPresheafFrame_apply]
  let P := schemeCanonicalCubePresheaf K f n
  let V := op (⊤ : X.Opens)
  let j : V ⟶ V := (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op
  let z : P.obj V := (P.map j).hom s
  have hId : j = 𝟙 V := Subsingleton.elim _ _
  have hz : z = s :=
    (congrArg (fun k : V ⟶ V => ((P.map k).hom s : P.obj V)) hId).trans
      (ConcreteCategory.congr_hom (P.map_id V) s)
  have h : (1 : Γ(X, ⊤)) • z = s := (one_smul (Γ(X, ⊤)) z).trans hz
  let η := (PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)).unit
  change (η.app P).app V ((1 : Γ(X, ⊤)) • z) = (η.app P).app V s
  exact congrArg (fun y : P.obj V => (η.app P).app V y) h

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A basis of affine Kähler differentials trivializes the actual
sheafified canonical cube through its wedge generator. -/
def affineCanonicalCubeTrivialization [IsAffine X] {n : ℕ}
    (b : Basis (Fin n) (A K f ⊤) Ω[A K f ⊤⁄K]) : structureModule X ≅ schemeCanonicalCube K f n := by
  let E := topExteriorPowerCubeEquiv b
  refine affineCanonicalCubeTrivializationOfFrame K f b (E 1) ?_
  let s : (schemeCanonicalCubePresheaf K f n).obj (op (⊤ : X.Opens)) := E 1
  have hE (a : Γ(X, ⊤)) : a • s = E a := by
    simpa only [smul_eq_mul, mul_one] using
      (E.map_smul (show A K f ⊤ from a) (1 : A K f ⊤)).symm
  change Function.Bijective (fun a : Γ(X, ⊤) => a • s)
  rw [show (fun a : Γ(X, ⊤) => a • s) = fun a => E a from funext hE]
  exact E.bijective

end

end Uniruledness.AbelianCover
