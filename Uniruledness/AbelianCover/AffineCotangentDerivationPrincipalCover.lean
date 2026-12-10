import Uniruledness.AbelianCover.SchemeCotangentSheafUniversal
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Derivations on an affine spectrum are determined on principal opens
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModulesOfCommRing

universe u

noncomputable section

variable (K : Type u) [CommRing K] (A : CommRingCat.{u}) [Algebra K A]

abbrev affineStructureMorph :=
  Spec.map (CommRingCat.ofHom (algebraMap K A))

/-- Principal opens contained in a given affine open cover it. -/
theorem affinePrincipalOpens_cover (U : (Spec A).Opens) :
    (⨆ r : {r : A // PrimeSpectrum.basicOpen r ≤ U}, PrimeSpectrum.basicOpen r.val) = U := by
  apply le_antisymm
  · exact iSup_le fun r => r.property
  · intro x hx
    obtain ⟨_, ⟨r, rfl⟩, hr, hru⟩ :=
      (PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp U.isOpen) x hx
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨r, hru⟩, hr⟩

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Sheaf-valued derivations agreeing on the principal opens agree on
every open of the affine spectrum. -/
theorem schemeAffineCotangentDerivation_eq_of_basicOpen (M : (Spec A).Modules)
    (d e : SchemeCotangentSheafDerivation K (affineStructureMorph K A) M)
    (h : ∀ (r : A) (x : Γ(Spec A, PrimeSpectrum.basicOpen r)), d.d x = e.d x) :
    d = e := by
  ext1
  funext W
  apply AddMonoidHom.ext
  intro x
  let U := W.unop
  let J := {r : A // PrimeSpectrum.basicOpen r ≤ U}
  let V (r : J) : (Spec A).Opens := PrimeSpectrum.basicOpen r.val
  let j (r : J) : V r ⟶ U := homOfLE r.property
  let F : TopCat.Sheaf AddCommGrpCat (TopCat.of (Spec A)) := ⟨M.presheaf, M.isSheaf⟩
  have hU : U ≤ iSup V := (affinePrincipalOpens_cover A U).ge
  change (d.d x : Γ(M, U)) = e.d x
  apply F.eq_of_locally_eq' V U j hU
  intro r
  have hd := d.d_map (j r).op x
  have he := e.d_map (j r).op x
  change (d.d ((Spec A).presheaf.map (j r).op x) : Γ(M, V r)) = M.presheaf.map (j r).op (d.d x) at hd
  change (e.d ((Spec A).presheaf.map (j r).op x) : Γ(M, V r)) = M.presheaf.map (j r).op (e.d x) at he
  exact hd.symm.trans ((h r.val _).trans he)

end

end Uniruledness.AbelianCover
