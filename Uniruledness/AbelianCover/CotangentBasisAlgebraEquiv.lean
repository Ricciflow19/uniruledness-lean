import Mathlib.LinearAlgebra.Basis.Basic
import Uniruledness.AbelianCover.CotangentAlgebraEquivalences

/-!
# Cotangent bases under affine coordinate changes
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential Module

noncomputable section

variable {K A B : Type*} [CommRing K] [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
variable (e : A ≃ₐ[K] B)

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent isomorphism over the section ring, with scalars
transported along the specified affine algebra isomorphism. -/
def cotangentModuleEquivOfAlgEquiv :
    letI : Module A Ω[B⁄K] := Module.compHom Ω[B⁄K] e.toRingHom
    Ω[A⁄K] ≃ₗ[A] Ω[B⁄K] := by
  letI : Module A Ω[B⁄K] := Module.compHom Ω[B⁄K] e.toRingHom
  let E := cotangentOfAlgEquiv e
  exact
    { E.toEquiv with
      map_add' := E.map_add
      map_smul' := fun a x => cotangentOfAlgEquiv_smul e a x }

/-- Transport a basis of regular cotangent sections to the new affine
coordinate ring. -/
def cotangentBasisOfAlgEquiv {I : Type*} (b : Basis I A Ω[A⁄K]) : Basis I B Ω[B⁄K] := by
  letI : Module A Ω[B⁄K] := Module.compHom Ω[B⁄K] e.toRingHom
  exact (b.map (cotangentModuleEquivOfAlgEquiv e)).mapCoeffs e.toRingEquiv (fun _ _ => rfl)

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem cotangentBasisOfAlgEquiv_apply {I : Type*} (b : Basis I A Ω[A⁄K]) (i : I) :
    cotangentBasisOfAlgEquiv e b i = cotangentOfAlgEquiv e (b i) := by
  letI : Module A Ω[B⁄K] := Module.compHom Ω[B⁄K] e.toRingHom
  let E := cotangentModuleEquivOfAlgEquiv e
  let c := b.map E
  calc
    cotangentBasisOfAlgEquiv e b i = c i := c.mapCoeffs_apply e.toRingEquiv (fun _ _ => rfl) i
    _ = E (b i) := Basis.map_apply b E i
    _ = cotangentOfAlgEquiv e (b i) := rfl

end

end Uniruledness.AbelianCover
