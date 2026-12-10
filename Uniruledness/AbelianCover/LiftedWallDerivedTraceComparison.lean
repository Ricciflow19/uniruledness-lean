import Uniruledness.AbelianCover.AffineCoverCotangentDerivedPullbackIndependence
import Uniruledness.AbelianCover.LiftedWallRefinedCotangentTrace
import Uniruledness.AbelianCover.WallChernTraceAnyAffineCover

/-!
# Comparing the derived wall pairings with the normalization chart traces
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

noncomputable section

local instance liftedWallDerivedTraceHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable (K : Type u) [Field K] {Z : Scheme.{u}} (p : Z ⟶ toricScheme K) [IsAffineHom p]
variable (w : WallIndex) (c : wallCurve K w ⟶ Z) [IsAffineHom c]
variable (hc : c ≫ p = wallCurveInclusion K w)

private abbrev f := p ≫ toricStructureMap K
private abbrev g := c ≫ f K p
private abbrev U := fun i : MaximalChart => p ⁻¹ᵁ toricCechChartOpen K i
private abbrev V := fun i : MaximalChart => c ⁻¹ᵁ U K p i

private theorem preimageCover_iSup {X Y : Scheme.{u}} (r : Y ⟶ X) {I : Type}
    (W : I → X.Opens) (hW : iSup W = ⊤) : (⨆ i, r ⁻¹ᵁ W i) = ⊤ := by
  apply top_unique
  intro y _
  have hy : r y ∈ iSup W := by rw [hW]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩

private theorem preimageCover_intersection_affine {X Y : Scheme.{u}} (r : Y ⟶ X) [IsAffineHom r]
    {I : Type} [DecidableEq I] (W : I → X.Opens)
    (hW : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf W))
    (T : Finset I) (hT : T.Nonempty) : IsAffineOpen (T.inf (fun i => r ⁻¹ᵁ W i)) := by
  rw [← schemePreimage_cechInf r W T]
  exact (hW T hT).preimage r

private theorem liftedWallDerivedTrace_compare_standard
    (q : wallCurve K w ⟶ Spec (CommRingCat.of K)) (hq : q = wallStructureMap K w)
    (hA : ∀ T : Finset (Fin 2), T.Nonempty → IsAffineOpen (T.inf (wallAffineCechOpen K w)))
    (x : ModulePresheafCechHOne (schemeCotangentPresheaf K q) (wallAffineCechOpen K w)) :
    wallDerivedCotangentTraceOfGround K w q hq
      (affineCoverCotangentCechDerivedHOneEquiv K q (wallAffineCechOpen K w) hA
        (wallAffineCechOpen_iSup K w) x) = wallAffineCotangentCechTraceOfGround K w q hq x := by
  subst q
  exact wallDerivedCotangentTrace_compare K w x

set_option maxRecDepth 2048 in
set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The derived trace on a lifted wall agrees with direct evaluation
of any cohomology class in the normalization's eight chart opens. -/
theorem liftedWallDerivedCotangentTrace_compare
    (hA : ∀ T : Finset MaximalChart, T.Nonempty → IsAffineOpen (T.inf (U K p)))
    (hU : iSup (U K p) = ⊤)
    (x : ModulePresheafCechHOne (schemeCotangentPresheaf K (f K p)) (U K p)) :
    wallDerivedCotangentTraceOfGround K w (g K p w c) (liftedWall_ground_eq K w p c hc)
      (affineCoverCotangentDerivedHOnePullback K (f K p) c (U K p) hA hU
        (affineCoverCotangentCechDerivedHOneEquiv K (f K p) (U K p) hA hU x)) =
      liftedWallCotangentCechTrace K p w c hc x := by
  letI := schemeModuleGroundLinear K (f K p)
  letI := schemeModuleGroundLinear K (g K p w c)
  letI : IsSeparated (wallStructureMap K w) := wallStructureMap_separated K w
  let hV := preimageCover_iSup c (U K p) hU
  let hB := preimageCover_intersection_affine c (U K p) hA
  let W := wallAffineCechOpen K w
  let hW := wallAffineCechOpen_iSup K w
  let hC := isAffineOpen_finsetInf_of_separated (wallStructureMap K w) W (wallAffineCechOpen_isAffine K w)
  let hg := liftedWall_ground_eq K w p c hc
  let h := wallAffineCechOpen_le_liftPreimage K p w c hc
  let D := affineCoverCotangentCechDerivedHOneEquiv K (f K p) (U K p) hA hU
  let E := affineCoverCotangentCechDerivedHOneEquiv K (g K p w c) (V K p w c) hB hV
  let F := affineCoverCotangentCechDerivedHOneEquiv K (g K p w c) W hC hW
  let L := schemeCotangentCechHOnePullback (K := K) (p := c) (U := U K p) (f := f K p)
  let R := modulePresheafCechRefinementHOne (schemeCotangentPresheaf K (g K p w c))
    (V K p w c) W (wallChart w) h
  let t := wallDerivedCotangentTraceOfGround K w (g K p w c) hg
  change t (E (L (D.symm (D x)))) = _
  rw [D.symm_apply_apply]
  calc
    t (E (L x)) = t (F (R (L x))) := congrArg t
      (affineCoverCotangentCechDerivedHOneEquiv_refinement K (g K p w c) (V K p w c)
        W (wallChart w) h hB hC hV hW (L x)).symm
    _ = wallAffineCotangentCechTraceOfGround K w (g K p w c) hg (R (L x)) :=
      liftedWallDerivedTrace_compare_standard K w (g K p w c) hg hC (R (L x))
    _ = _ := liftedWallCotangentCechTrace_eq_refinedPullback K w p c hc x

end

end Uniruledness.AbelianCover
