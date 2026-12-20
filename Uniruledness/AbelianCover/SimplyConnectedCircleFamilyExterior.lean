import Uniruledness.AbelianCover.FramedCircleFamilyExteriorFundamentalGroup
import Uniruledness.AbelianCover.FramedCircleFamilyExteriorHomotopyGroups

/-! A finite family of disjoint framed circle tubes in a simply
connected manifold has a simply connected common exterior, and
the second homotopy classes are retained in codimension at least four. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M ι : Type} [Finite ι] [TopologicalSpace M] [T2Space M]
  [SimplyConnectedSpace M] [LocallyPathConnectedSpace M] {n : ℕ} [ChartedSpace (Euc (n + 2)) M]

/-- For a simply connected source, the common exterior of the
disjoint circle surgery tubes is simply connected. -/
theorem framedCircleFamilyExterior_simplyConnected
    (hn : 2 ≤ n) (q₀ : sphere (0 : Euc (n + 1)) 1)
    (A : ι → FramedInteriorCircleTube (J n) M (n + 1))
    (hDisj : Pairwise (fun i j => Disjoint (A i).tube.target (A j).tube.target))
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hRad : ∀ i, b < (A i).radius)
    (ρ : ι → M → ℝ) (hρ : ∀ i, Continuous (ρ i))
    (hRadius : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hBelow : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hOff : ∀ i, EqOn (ρ i) (fun _ => b) (A i).tube.targetᶜ) :
    SimplyConnectedSpace (circleFamilySurgeryExterior a hρ) := by
  let U := circleFamilySurgeryExterior a hρ
  obtain ⟨hPath, hBij⟩ := framedCircleFamilyExterior_fundamentalGroup_bijective hn q₀ A hDisj
    ha hab hRad ρ hρ hRadius hBelow hOff
  refine simply_connected_iff_loops_nullhomotopic.mpr ⟨hPath, fun o p => ?_⟩
  let j : C(U, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have he := (hBij o).injective (Subsingleton.elim
    (FundamentalGroup.map j o (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)))
    (FundamentalGroup.map j o 1))
  exact Path.Homotopic.Quotient.eq.mp (congrArg FundamentalGroup.toPath he)

end

end Uniruledness.AbelianCover
