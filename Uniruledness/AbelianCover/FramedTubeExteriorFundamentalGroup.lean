import Uniruledness.AbelianCover.FramedTubeRadialPushOff
import Uniruledness.AbelianCover.FundamentalGroupProductModels
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-! The retained exterior of a framed tube of codimension at least
three has the fundamental group of the original manifold. -/

namespace Uniruledness.AbelianCover

open Function Metric Set
open scoped ContinuousMap Manifold

noncomputable section

private theorem fundamentalGroup_map_bijective_of_homotopyEquiv
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (D : X ≃ₕ Y) (x : X) : Bijective (FundamentalGroup.map D.toFun x) := by
  let F := FundamentalGroupoidFunctor.equivOfHomotopyEquiv D
  have hF := F.fullyFaithfulFunctor.map_bijective (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk x)
  constructor
  · intro a b hab
    exact congrArg FundamentalGroup.fromArrow (hF.injective (congrArg FundamentalGroup.toArrow hab))
  · intro b
    obtain ⟨a, ha⟩ := hF.surjective b.toArrow
    exact ⟨FundamentalGroup.fromArrow a, congrArg FundamentalGroup.fromArrow ha⟩


universe u

variable {E V F H W : Type u}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace W]
  [ChartedSpace H W] [T2Space W] [ConnectedSpace W] [LocallyPathConnectedSpace W]
  {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)]

private abbrev Sphere (E : Type u) [NormedAddCommGroup E] := sphere (0 : E) 1

set_option maxHeartbeats 8100000 in
/-- Inclusion of the retained exterior of an interior tube induces an
isomorphism on fundamental groups. -/
theorem framedTube_radialExterior_fundamentalGroup_bijective
    {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)]
    (I : ModelWithCorners ℝ F H)
    (tube : OpenPartialHomeomorph (Sphere E × V) W)
    (hn : 1 < n) (q₀ : Sphere V)
    {a c b r : ℝ} (ha : 0 < a) (hac : a < c) (hcb : c < b) (hbr : b < r)
    (hTube : tube.source = univ ×ˢ ball (0 : V) r)
    (ρ : W → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = tube '' (univ ×ˢ ball (0 : V) b))
    (o : {x : W | a < ρ x}) :
    Bijective (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C({x : W | a < ρ x}, W)) o) := by
  let U := {x : W | a < ρ x}
  let D := {x : W | 0 < ρ x}
  let K := (framedTubeCore tube)ᶜ
  have hb := ha.trans (hac.trans hcb)
  have hr := hb.trans hbr
  have hK := framedTubeCore_complement_eq_radialPositive tube hb ρ hRadius hBelow
  let P : U ≃ₕ D := framedTube_radialExterior_homotopyEquiv tube ha hac hcb hbr hTube ρ hρ hRadius hBelow
  let Q : D ≃ₜ K := Homeomorph.setCongr hK.symm
  let j : C(K, W) := ⟨Subtype.val, continuous_subtype_val⟩
  have hIncl :
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U, W)) = j.comp ((Q : C(D, K)).comp P.toFun) := by
    ext x
    rfl
  rw [hIncl, fundamentalGroup_map_comp', fundamentalGroup_map_comp']
  exact (framedTubeCore_complement_fundamentalGroup_bijective (m := m) I tube hr hTube hn q₀ (Q (P o))).comp
    ((fundamentalGroupHomeomorphEquiv Q (P o)).bijective.comp
      (fundamentalGroup_map_bijective_of_homotopyEquiv P o))

end

end Uniruledness.AbelianCover
