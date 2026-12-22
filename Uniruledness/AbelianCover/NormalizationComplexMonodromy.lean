import Mathlib.Topology.Homotopy.Lifting
import Uniruledness.AbelianCover.NormalizationComplexFiberCard
import Uniruledness.AbelianCover.NormalizationComplexUnramifiedConnected

/-!
# The monodromy action on the ordinary complex covering
-/

namespace Uniruledness.AbelianCover

open Set Topology

noncomputable section

abbrev ToricUnramifiedComplexPoints := ↥toricComplexBranchComplement

abbrev NormalizationUnramifiedComplexPoints :=
  ↥(normalizationComplexProjection ⁻¹' toricComplexBranchComplement)

/-- The normalization projection restricted to the branch complement. -/
def normalizationUnramifiedComplexProjection :
    NormalizationUnramifiedComplexPoints → ToricUnramifiedComplexPoints :=
  toricComplexBranchComplement.restrictPreimage normalizationComplexProjection

theorem normalizationUnramifiedComplexProjection_isCoveringMap :
    IsCoveringMap normalizationUnramifiedComplexProjection :=
  normalizationComplexProjection_isCoveringMapOn_branchComplement.isCoveringMap_restrictPreimage

set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
theorem normalizationUnramifiedComplexProjection_fiber_card (y : ToricUnramifiedComplexPoints) :
    Nat.card (normalizationUnramifiedComplexProjection ⁻¹' {y}) = 27 := by
  let g (q : {q : normalizationComplexPoints // normalizationComplexProjection q = y.val}) :
      NormalizationUnramifiedComplexPoints :=
    ⟨q.val, show normalizationComplexProjection q.val ∈ toricComplexBranchComplement from
      q.property.symm ▸ y.property⟩
  have hg (q : {q : normalizationComplexPoints // normalizationComplexProjection q = y.val}) :
      normalizationUnramifiedComplexProjection (g q) = y := Subtype.ext q.property
  let e : (normalizationUnramifiedComplexProjection ⁻¹' {y}) ≃
      {q : normalizationComplexPoints // normalizationComplexProjection q = y.val} :=
    { toFun := fun q => ⟨q.val.val, congrArg (fun v : ToricUnramifiedComplexPoints => v.val)
        (show normalizationUnramifiedComplexProjection q.val = y from q.property)⟩
      invFun := fun q => ⟨g q, hg q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans (normalizationComplexProjection_fiber_card_eq_twentySeven y.val y.property)

private theorem uncast_pathQuotient {X : Type*} [TopologicalSpace X] {a b a' b' : X}
    (P : Path.Homotopic.Quotient a b) (ha : a' = a) (hb : b' = b) :
    (P.cast ha hb).cast ha.symm hb.symm = P := by
  subst a' b'
  simp only [Path.Homotopic.Quotient.cast_rfl_rfl]

/-- Every two points in an ordinary fiber are connected by the lift of
some loop in the branch complement. -/
theorem normalizationUnramifiedComplexProjection_monodromy_transitive (y : ToricUnramifiedComplexPoints)
    (x₀ x₁ : normalizationUnramifiedComplexProjection ⁻¹' {y}) :
    ∃ γ : Path.Homotopic.Quotient y y,
      normalizationUnramifiedComplexProjection_isCoveringMap.monodromy γ x₀ = x₁ := by
  letI : PathConnectedSpace NormalizationUnramifiedComplexPoints :=
    isPathConnected_iff_pathConnectedSpace.mp normalizationComplexUnramified_isPathConnected
  let f := normalizationUnramifiedComplexProjection
  let cov := normalizationUnramifiedComplexProjection_isCoveringMap
  obtain ⟨δ⟩ := PathConnectedSpace.joined x₀.val x₁.val
  let Δ : Path.Homotopic.Quotient x₀.val x₁.val := .mk δ
  let Γ := Δ.map ⟨f, cov.continuous⟩
  let γ : Path.Homotopic.Quotient y y := Γ.cast x₀.property.symm x₁.property.symm
  refine ⟨γ, cov.monodromy_eq_of_map_eq Δ ?_⟩
  change Γ = (Γ.cast x₀.property.symm x₁.property.symm).cast x₀.property x₁.property
  exact (uncast_pathQuotient Γ x₀.property.symm x₁.property.symm).symm

end

end Uniruledness.AbelianCover
