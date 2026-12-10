import Uniruledness.AbelianCover.AffineCotangentSheafComparison
import Uniruledness.AbelianCover.SchemeCotangentSheafOpenImmersion

/-!
# The cotangent sheaf has the expected presentation on every affine chart
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable (A : CommRingCat.{u}) (j : Spec A ⟶ X) [IsOpenImmersion j]

/-- Ground algebra of an affine chart read from its composite structural map. -/
abbrev schemeCotangentChartAlgebra : Algebra K A :=
  (Spec.preimage (j ≫ f)).hom.toAlgebra

set_option maxHeartbeats 5100000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine chart of a scheme over a coefficient ring, its
cotangent sheaf is the tilde of the coordinate-ring differentials. -/
def schemeRelativeCotangentAffineChartIso :
    letI := schemeCotangentChartAlgebra K f A j
    (schemeRelativeCotangentSheaf K f).restrict j ≅ affineCotangentSheaf K A := by
  letI := schemeCotangentChartAlgebra K f A j
  have h : affineStructureMorph K A = j ≫ f := Spec.map_preimage _
  exact schemeRelativeCotangentSheafRestrictIso K f j ≪≫
    eqToIso (congrArg (schemeRelativeCotangentSheaf K) h.symm) ≪≫
    schemeAffineCotangentSheafIso K A

set_option maxHeartbeats 4100000 in
set_option backward.isDefEq.respectTransparency false in
theorem schemeRelativeCotangentAffineChart_isQuasicoherent :
    ((schemeRelativeCotangentSheaf K f).restrict j).IsQuasicoherent := by
  letI := schemeCotangentChartAlgebra K f A j
  exact (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).prop_of_iso
    (schemeRelativeCotangentAffineChartIso K f A j).symm inferInstance

end

end Uniruledness.AbelianCover
