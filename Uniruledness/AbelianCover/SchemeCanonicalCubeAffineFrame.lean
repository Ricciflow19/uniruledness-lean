import Uniruledness.AbelianCover.AffineCanonicalCubeTrivialization
import Uniruledness.AbelianCover.CotangentBasisAlgebraEquiv
import Uniruledness.AbelianCover.CotangentCechLineFrames
import Uniruledness.AbelianCover.SchemeCanonicalCubeOpenRestriction

/-!
# The actual section of a canonical cube frame on an affine open
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory KaehlerDifferential Module Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

private abbrev A (U : X.Opens) := (schemeSectionsOver K f).obj (op U)
private abbrev P (n : ℕ) := schemeCanonicalCubePresheaf K f n

/-- View a canonical presheaf section as a section of the actual cube. -/
def schemeCanonicalCubeSection (n : ℕ) (U : X.Opens) :
    (P K f n).obj (op U) →ₗ[Γ(X, U)] Γ(schemeCanonicalCube K f n, U) :=
  (((PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
    (𝟙 X.ringCatSheaf.obj)).unit.app (P K f n)).app (op U)).hom

set_option backward.isDefEq.respectTransparency false in
theorem schemeCanonicalCubeSection_map (n : ℕ) {U V : X.Opensᵒᵖ} (j : U ⟶ V)
    (s : (P K f n).obj U) :
    (schemeCanonicalCube K f n).presheaf.map j (schemeCanonicalCubeSection K f n U.unop s) =
      schemeCanonicalCubeSection K f n V.unop ((P K f n).map j s) := by
  let η := (PresheafOfModules.sheafificationAdjunction (R := X.ringCatSheaf)
    (𝟙 X.ringCatSheaf.obj)).unit.app (P K f n)
  exact (PresheafOfModules.naturality_apply η j s).symm

set_option backward.isDefEq.respectTransparency false in
/-- Restrict a sheafified canonical cube section by applying the
ordinary canonical cube map on the underlying algebras. -/
theorem schemeCanonicalCubeSection_restrict (n : ℕ) {U V : X.Opens} (h : V ≤ U)
    (s : RelativeCanonicalCube K (A K f U) n) :
    moduleSectionRestriction (schemeCanonicalCube K f n) h (schemeCanonicalCubeSection K f n U s) =
      schemeCanonicalCubeSection K f n V (canonicalCubeOfAlgHom n ((schemeSectionsOver K f).map (homOfLE h).op).hom s) := by
  change (schemeCanonicalCube K f n).presheaf.map (homOfLE h).op (schemeCanonicalCubeSection K f n U s) = _
  rw [schemeCanonicalCubeSection_map, schemeCanonicalCubePresheaf_map_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem transportFrameGenerator (n : ℕ) {U V : X.Opens} (h : V = U)
    (s : RelativeCanonicalCube K (A K f U) n) (hs : Function.Bijective (fun a : A K f U => a • s)) :
    Function.Bijective (fun a : A K f V =>
      (fun t : RelativeCanonicalCube K (A K f V) n => a • t) ((P K f n).map (eqToHom h).op s)) := by
  subst V
  have hId : (eqToHom (rfl : U = U)).op = 𝟙 (op U) := Subsingleton.elim _ _
  have hS : ((P K f n).map (eqToHom (rfl : U = U)).op s : RelativeCanonicalCube K (A K f U) n) = s :=
    ((P K f n).congr_map_apply hId s).trans (ConcreteCategory.congr_hom ((P K f n).map_id (op U)) s)
  simpa only [hS] using hs

set_option maxRecDepth 2048 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A generator on an affine open with a cotangent basis remains a
section frame after passage to the actual canonical cube sheaf. -/
theorem schemeCanonicalCubeSection_isFrame_of_affine {n : ℕ} (U : X.Opens) (hU : IsAffineOpen U)
    (b : Basis (Fin n) (A K f U) Ω[A K f U⁄K])
    (s : RelativeCanonicalCube K (A K f U) n) (hs : Function.Bijective (fun a : A K f U => a • s)) :
    ∃ E : SchemeLineFrame (schemeCanonicalCube K f n) U,
      E.sectionValue = schemeCanonicalCubeSection K f n U s := by
  letI : IsAffine U.toScheme := hU
  let M := schemeCanonicalCube K f n
  let j := U.ι
  let W := j ''ᵁ (⊤ : U.toScheme.Opens)
  let hW : W = U := U.ι_image_top
  let r : op U ⟶ op W := (eqToHom hW).op
  let t : RelativeCanonicalCube K (A K f W) n := (P K f n).map r s
  have ht : Function.Bijective (fun a : A K f W => a • t) := transportFrameGenerator K f n hW s hs
  let bW : Basis (Fin n) (A K f W) Ω[A K f W⁄K] := hW.symm ▸ b
  let e := schemeSectionOpenImmersionAlgEquiv K f j (⊤ : U.toScheme.Opens)
  let d := cotangentBasisOfAlgEquiv e bW
  let C := canonicalCubeOfAlgEquiv n e
  let y := C t
  let E := schemeCanonicalCubePresheafOpenRestrictionIso K f j n
  have hY : Function.Bijective (fun a : A K (j ≫ f) ⊤ => a • y) := by
    let φ (a : A K (j ≫ f) ⊤) := C (e.symm a • t)
    have hφ : Function.Bijective φ := C.bijective.comp (ht.comp e.symm.bijective)
    have h : φ = fun a : A K (j ≫ f) ⊤ => a • y := funext fun a => C.map_smul a t
    exact h ▸ hφ
  let T := affineCanonicalCubeTrivializationOfFrame K (j ≫ f) d y hY
  let G := schemeCanonicalCubeOpenRestrictionIso K f j n
  let B := G ≪≫ T.symm
  have hy : E.inv.app (op (⊤ : U.toScheme.Opens)) y = t := by
    let V := op (⊤ : U.toScheme.Opens)
    change E.inv.app V (E.hom.app V t) = t
    rw [← ModuleCat.comp_apply, ← PresheafOfModules.comp_app, Iso.hom_inv_id]
    rfl
  have hG : B.inv.app ⊤ (1 : Γ(U.toScheme, ⊤)) = schemeCanonicalCubeSection K f n W t := by
    change G.inv.app ⊤ (T.hom.app ⊤ (1 : Γ(U.toScheme, ⊤))) = _
    rw [affineCanonicalCubeTrivializationOfFrame_apply_one,
      schemeCanonicalCubeOpenRestrictionIso_inv_unit_app, hy]
    rfl
  refine ⟨schemeLineFrameOfTrivialization M U B, ?_⟩
  rw [schemeLineFrameOfTrivialization_sectionValue, hG, schemeCanonicalCubeSection_map]
  let k : op W ⟶ op U := (eqToHom hW.symm).op
  have hId : r ≫ k = 𝟙 (op U) := Subsingleton.elim _ _
  have hS : ((P K f n).map k ((P K f n).map r s) : RelativeCanonicalCube K (A K f U) n) = s :=
    ((P K f n).map_comp_apply r k s).symm.trans
      (((P K f n).congr_map_apply hId s).trans (ConcreteCategory.congr_hom ((P K f n).map_id (op U)) s))
  exact congrArg (schemeCanonicalCubeSection K f n U) hS

end

end Uniruledness.AbelianCover
