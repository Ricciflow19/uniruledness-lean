import Uniruledness.AbelianCover.CubeBoundaryCollapse
import Uniruledness.AbelianCover.RelativePiTwoObstruction
import Uniruledness.AbelianCover.NormalizationExceptionalWallSphere

/-! The paper's exceptional sphere as an element of the second
homotopy group of the actual normalization. -/

namespace Uniruledness.AbelianCover

open scoped OnePoint Topology Topology.Homotopy

noncomputable section

/-- The exceptional sphere parametrization, with infinity as its
basepoint, defines this element of the normalization's second
homotopy group. -/
def normalizationExceptionalWallPiTwo :
    HomotopyGroup (Fin 2) normalizationComplexPoints (normalizationExceptionalWallSphere ∞) :=
  ⟦genLoop_of_compactifiedComplexPlane normalizationExceptionalWallSphere⟧

/-- If a mod-two normal obstruction on an ambient second homotopy
group evaluates oddly on the image of the exceptional sphere, every
class modulo the normalization has an obstruction-zero representative. -/
theorem normalization_relativePiTwo_zeroObstruction_representatives
    {Y : Type*} [TopologicalSpace Y] {y : Y}
    (f : C(normalizationComplexPoints, Y)) (hf : f (normalizationExceptionalWallSphere ∞) = y)
    (obstruction : Additive (HomotopyGroup (Fin 2) Y y) →+ ZMod 2) :
    let i := (homotopyGroupInducedMap (N := Fin 2) f hf).toAdditive
    obstruction (i (Additive.ofMul normalizationExceptionalWallPiTwo)) = 1 →
      Function.Surjective ((QuotientAddGroup.mk' i.range).comp obstruction.ker.subtype) := by
  intro i hOdd
  exact relativeQuotient_has_zero_modTwo_representatives i obstruction
    ⟨Additive.ofMul normalizationExceptionalWallPiTwo, hOdd⟩

end

end Uniruledness.AbelianCover
