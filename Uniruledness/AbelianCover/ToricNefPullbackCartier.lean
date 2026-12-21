import Uniruledness.AbelianCover.FramedGlobalSectionCartier
import Uniruledness.AppendixA.ToricPullbackGeneratedSections
import Uniruledness.AbelianCover.ToricNefBasisSectionWeights

/-!
# Effective Cartier representatives of the pullbacks of nef toric lines
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] {Y : Scheme.{u}} [IsIntegral Y]
  (g : Y ⟶ toricScheme K)

local instance maximalToricChartImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i

private abbrev baseOpen (i : MaximalChart) := (maximalChartInclusion K i).opensRange

/-- Retain the nonempty pullbacks of the maximal toric vertex charts. -/
abbrev ToricNonemptyPullbackChart :=
  {i : MaximalChart // Nonempty ↥(g ⁻¹ᵁ baseOpen K i)}

/-- The actual inverse-image opens of the retained toric charts. -/
def toricNonemptyPullbackOpen (i : ToricNonemptyPullbackChart K g) : Y.Opens :=
  g ⁻¹ᵁ baseOpen K i.val

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
theorem toricNonemptyPullbackOpen_cover : iSup (toricNonemptyPullbackOpen K g) = ⊤ := by
  apply top_unique
  intro y _
  have h : g y ∈ iSup (fun i : MaximalChart => baseOpen K i) := by
    change g y ∈ iSup (fun i => ((maximalChartCover K).f i).opensRange)
    rw [(maximalChartCover K).iSup_opensRange]
    trivial
  obtain ⟨i,hi⟩ := Opens.mem_iSup.mp h
  have hy : y ∈ g ⁻¹ᵁ baseOpen K i := hi
  exact Opens.mem_iSup.mpr ⟨⟨i,⟨⟨y,hy⟩⟩⟩,hy⟩

variable (b : ToricLineBundle K)
private abbrev N := (Scheme.Modules.pullback g).obj b.toModule

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every pulled-back nef toric line has an inherited geometric frame
given by a global section on each nonempty inverse-image vertex chart. -/
def toricPullbackLineFrame
    (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)
    (i : ToricNonemptyPullbackChart K g) :
    SchemeLineFrame (N K g b) (toricNonemptyPullbackOpen K g i) := by
  letI := b.quasicoherent
  let j := ((maximalChartCover K).pullback₁ g).f i.val
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion (((maximalChartCover K).pullback₁ g).f i.val))
  have hM : HasGlobalSectionFrames K b.toModule :=
    (hasGlobalSectionFrames_iff_nonnegative K b.toModule b.localFrames).mpr hb
  let s := (hasGlobalSectionFrames_pullbackChart K g hM i.val).choose
  have hs := (hasGlobalSectionFrames_pullbackChart K g hM i.val).choose_spec
  letI : IsIso ((Scheme.Modules.restrictFunctor j).map (globalSectionHom (N K g b) s)) := hs
  let α := (Scheme.Modules.restrictUnitIso j).inv ≫ (Scheme.Modules.restrictFunctor j).map
    (globalSectionHom (N K g b) s)
  haveI : IsIso α := inferInstance
  let e := (asIso α).symm
  have hRange : j.opensRange = toricNonemptyPullbackOpen K g i := by
    let f := maximalChartInclusion K i.val
    letI : IsOpenImmersion f := maximalChartInclusion_isOpenImmersion K i.val
    change (pullback.fst g f).opensRange = g ⁻¹ᵁ f.opensRange
    exact Scheme.Hom.opensRange_pullbackFst f g
  rw [← hRange]
  exact schemeLineFrameOfOpenImmersionTrivialization (N K g b) j e

variable (hb : 0 ≤ b.coordinates.x ∧ 0 ≤ b.coordinates.y ∧ 0 ≤ b.coordinates.z)

include hb in
set_option maxHeartbeats 7500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The actual Cartier equations of a nonzero global section of the
pulled-back line module on an integral scheme. -/
def toricPullbackSectionCartier (s : Γ(N K g b,⊤)) (hs : s ≠ 0) :
    RationalCartierEquations Y (ToricNonemptyPullbackChart K g) := by
  exact @framedGlobalSectionCartier Y _ _ _ (toricNonemptyPullbackOpen K g) (toricPullbackLineFrame K g b hb)
    (toricNonemptyPullbackOpen_cover K g) (fun i => i.property) s hs

variable [IsNoetherian Y]

theorem toricPullbackSectionCartier_effective (s : Γ(N K g b,⊤)) (hs : s ≠ 0) :
    (toricPullbackSectionCartier K g b hb s hs).IsEffective := by
  exact @framedGlobalSectionCartier_effective Y _ _ _ (toricNonemptyPullbackOpen K g) (toricPullbackLineFrame K g b hb)
    (toricNonemptyPullbackOpen_cover K g) (fun i => i.property) _ s hs

/-- The Weil class of these actual pulled-back section divisors is
independent of the nonzero section used to represent it. -/
theorem toricPullbackSectionCartier_toWeilClass_eq
    (s t : Γ(N K g b,⊤)) (hs : s ≠ 0) (ht : t ≠ 0) :
    (toricPullbackSectionCartier K g b hb s hs).toWeilClass =
      (toricPullbackSectionCartier K g b hb t ht).toWeilClass := by
  exact @framedGlobalSectionCartier_toWeilClass_eq Y _ _ _ (toricNonemptyPullbackOpen K g) (toricPullbackLineFrame K g b hb)
    (toricNonemptyPullbackOpen_cover K g) (fun i => i.property) _ _ s t hs ht

/-- Every pullback of an actual toric line of nonnegative Cartier
coordinates to an integral Noetherian scheme has an effective
Cartier section divisor. Its cycle has nonnegative degree over the field. -/
theorem toricNefPullback_exists_effectiveCartier
    (f : Y ⟶ Spec (CommRingCat.of K)) :
    ∃ (s : Γ(N K g b,⊤)) (hs : s ≠ 0), (toricPullbackSectionCartier K g b hb s hs).IsEffective ∧
      0 ≤ AlgebraicCycle.degree f (toricPullbackSectionCartier K g b hb s hs).toCycle := by
  obtain ⟨s,hs⟩ := ToricLineBundle.hasNonzeroSection_pullback K b g hb
  have h := toricPullbackSectionCartier_effective K g b hb s hs
  exact ⟨s,hs,h,(toricPullbackSectionCartier K g b hb s hs).degree_nonneg f h⟩

section CoordinateBasis

/-- The geometric Cartier line bundle corresponding to each of the
three nef divisor representatives used in the curvature calculation. -/
def toricNefBasisAlgebraicLine (k : Fin 3) : ToricLineBundle K :=
  let c := divisorUnitCocycle K (toricNefBasisDivisor k)
  ⟨cocycleGluedModule K c, inferInstance, cocycleGluedModule_hasLocalFrames K c⟩

theorem toricNefBasisAlgebraicLine_coordinates (k : Fin 3) :
    (toricNefBasisAlgebraicLine K k).coordinates = classCoordinates (toricNefBasisDivisor k) :=
  (cocycleGluedModule_lineBundleCoordinates K _).trans (ToricUnitCocycle.coordinates_divisor _)

theorem toricNefBasisAlgebraicLine_nonnegative (k : Fin 3) :
    0 ≤ (toricNefBasisAlgebraicLine K k).coordinates.x ∧
      0 ≤ (toricNefBasisAlgebraicLine K k).coordinates.y ∧
      0 ≤ (toricNefBasisAlgebraicLine K k).coordinates.z := by
  rw [toricNefBasisAlgebraicLine_coordinates,toricNefBasisDivisor,classCoordinates_lift]
  fin_cases k <;> decide

/-- For each of P, Q and H and every morphism from an integral
Noetherian scheme, the actual pulled-back line carries a nonzero section
with effective Cartier divisor and nonnegative cycle degree. -/
theorem toricNefBasisAlgebraicLine_pullback_effective (f : Y ⟶ Spec (CommRingCat.of K)) (k : Fin 3) :
    ∃ (s : Γ(N K g (toricNefBasisAlgebraicLine K k),⊤)) (hs : s ≠ 0),
      let D := toricPullbackSectionCartier K g (toricNefBasisAlgebraicLine K k)
        (toricNefBasisAlgebraicLine_nonnegative K k) s hs
      D.IsEffective ∧ 0 ≤ AlgebraicCycle.degree f D.toCycle :=
  toricNefPullback_exists_effectiveCartier K g (toricNefBasisAlgebraicLine K k)
    (toricNefBasisAlgebraicLine_nonnegative K k) f

end CoordinateBasis

end

end Uniruledness.AbelianCover
