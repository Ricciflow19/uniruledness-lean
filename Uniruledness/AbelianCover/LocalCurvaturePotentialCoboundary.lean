import Uniruledness.AbelianCover.LocalCurvaturePotentialDerivedClass

/-!
# Holomorphic coboundaries for vanishing curvature classes
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite TopologicalSpace

noncomputable section

variable {M I J : Type} [TopologicalSpace M] {n : ℕ}
  {c : I → OpenPartialHomeomorph M (Fin n → ℂ)}
  {U : J → Opens M}
  {η ζ : I → (Fin n → ℂ) → (Fin n → ℂ) [⋀^Fin 2]→L[ℝ] ℝ}
  [DecidableEq J] [Fintype J]

private abbrev Site := Opens.grothendieckTopology (TopCat.of M)
private abbrev Sheaves := TopCat.Sheaf (ModuleCat ℂ) (TopCat.of M)

variable [HasSheafify (Site (M := M)) (ModuleCat ℂ)] [HasExt.{0} (Sheaves (M := M))]
variable [EnoughInjectives (Sheaves (M := M))]
variable (hT : ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
  DifferentiableAt ℂ ((c i).symm.trans (c j)) x)

set_option maxHeartbeats 6200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A vanishing complex linear combination of curvature classes gives
holomorphic corrections to the same combination of local differentials. -/
theorem exists_holomorphicCurvatureCoboundary
    (hU : iSup U = ⊤) (p : LocalCurvaturePotentials c U η) (q : LocalCurvaturePotentials c U ζ)
    (r : ℂ) (hZero : localCurvaturePotentialDerivedClass hT hU p +
      r • localCurvaturePotentialDerivedClass hT hU q = 0) :
    ∃ b : ∀ j, holomorphicCotangentSections c (U j), ∀ j l i (x : Fin n → ℂ)
      (hx : x ∈ cotangentChartDomain c (U j ⊓ U l) i),
      potentialComplexCovector (fun y => p.potential l ((c i).symm y) - p.potential j ((c i).symm y)) x +
        r • potentialComplexCovector (fun y => q.potential l ((c i).symm y) - q.potential j ((c i).symm y)) x =
      (b l).val i ⟨x, hx.1, hx.2.2⟩ - (b j).val i ⟨x, hx.1, hx.2.1⟩ := by
  let F : TopCat.Sheaf (ModuleCat ℂ) (TopCat.of M) := holomorphicCotangentSheaf c
  let j := topologicalModuleCechHOneToDerived (K := ℂ) (T := TopCat.of M) U F hU
  let v := localCurvaturePotentialCechCycle hT p
  let w := localCurvaturePotentialCechCycle hT q
  let d := cechOneBoundaries (modulePresheafCechDifferentialZero F.obj U)
    (modulePresheafCechDifferentialOne F.obj U) (modulePresheafCech_square F.obj U)
  let k := d.range.mkQ
  change j.val (k v) + r • j.val (k w) = 0 at hZero
  have hCech : k (v + r • w) = 0 := by
    apply j.property
    rw [map_zero, map_add, map_smul, map_add, map_smul]
    exact hZero
  obtain ⟨b, hb⟩ := topologicalModuleCechCycle_exists_boundary U F.obj (v + r • w) hCech
  refine ⟨b, ?_⟩
  intro j l i x hx
  let A := topologicalModuleCechCycleToOverlaps U F.obj
  have hSect : (A v j l : holomorphicCotangentSections c (U j ⊓ U l)) + r • A w j l =
      holomorphicCotangentRestrict c inf_le_right (b l) - holomorphicCotangentRestrict c inf_le_left (b j) := by
    have h := hb j l
    change A (v + r • w) j l = _ at h
    rw [map_add, map_smul] at h
    exact h
  have hVal := congrArg (fun a : holomorphicCotangentSections c (U j ⊓ U l) => a.val i ⟨x, hx⟩) hSect
  change (A v j l : holomorphicCotangentSections c (U j ⊓ U l)).val i ⟨x, hx⟩ +
      r • (A w j l : holomorphicCotangentSections c (U j ⊓ U l)).val i ⟨x, hx⟩ = _ at hVal
  have hp := localCurvaturePotentialCechCycle_overlap_apply hT p j l i ⟨x, hx⟩
  have hq := localCurvaturePotentialCechCycle_overlap_apply hT q j l i ⟨x, hx⟩
  exact (congrArg₂ (fun u v => u + r • v) hp hq).symm.trans hVal

end

end Uniruledness.AbelianCover
