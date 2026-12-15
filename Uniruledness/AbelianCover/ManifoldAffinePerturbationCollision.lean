import Uniruledness.AbelianCover.AffinePerturbationCollision
import Uniruledness.AbelianCover.RegularZeroSetDimension
import Uniruledness.AbelianCover.SmoothRetractionSubmersion

/-! In target dimension greater than twice the source dimension, the
parameters causing distinct points to coincide have thin image. -/

namespace Uniruledness.AbelianCover

open Filter Function Module Set Topology
open scoped ContDiff Manifold Topology

noncomputable section

variable {V E D F X M : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup D] [InnerProductSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace D X] [IsManifold 𝓘(ℝ, D) ∞ X]
  [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M]

local notation "Par" => (V × ℝ) →L[ℝ] E

/-- Parameters giving a collision whose two arguments to the target
map belong to its smooth domain. -/
def affineCollisionParameters (U : Set E) (h : X → E) (s : X → V) (r : E → M) : Set Par :=
  Prod.fst '' {z : Par × (X × X) | z.2.1 ≠ z.2.2 ∧
    affinePerturbedValue h s z.1 z.2.1 ∈ U ∧ affinePerturbedValue h s z.1 z.2.2 ∈ U ∧
    r (affinePerturbedValue h s z.1 z.2.1) = r (affinePerturbedValue h s z.1 z.2.2)}

set_option maxHeartbeats 5900000 in
/-- In local charts, all collisions satisfy a regular equation with
two auxiliary source variables. -/
theorem dimH_affineCollisionParameters_le
    [SecondCountableTopology X] {U : Set E} (hU : IsOpen U)
    {h : X → E} {s : X → V} {r : E → M}
    (hh : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ h)
    (hs : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, V) ∞ s) (hInj : Injective s)
    (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ r U)
    (hSub : ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r y)) :
    dimH (affineCollisionParameters U h s r) ≤ (finrank ℝ (Par × (D × D)) - finrank ℝ F : ℕ) := by
  let B : Set (Par × (X × X)) := {z | z.2.1 ≠ z.2.2 ∧
    affinePerturbedValue h s z.1 z.2.1 ∈ U ∧ affinePerturbedValue h s z.1 z.2.2 ∈ U ∧
    r (affinePerturbedValue h s z.1 z.2.1) = r (affinePerturbedValue h s z.1 z.2.2)}
  change dimH (Prod.fst '' B) ≤ _
  refine dimH_badParameters_le_of_locally_regular_zeros (P := Par) (A := X × X)
    (S := B) (X := D × D) (F := F) ?_
  rintro ⟨A, x, y⟩ ⟨hxy, hxU, hyU, hEq⟩
  let cx := chartAt D x
  let cy := chartAt D y
  let X₀ := cx x
  let Y₀ := cy y
  have hxS : x ∈ cx.source := mem_chart_source D x
  have hyS : y ∈ cy.source := mem_chart_source D y
  have hxT : X₀ ∈ cx.target := cx.map_source hxS
  have hyT : Y₀ ∈ cy.target := cy.map_source hyS
  have sx : cx.symm X₀ = x := cx.left_inv hxS
  have sy : cy.symm Y₀ = y := cy.left_inv hyS
  have hcx : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, D) ∞ cx.symm X₀ :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, D)) (n := ∞) (x := x) _ hxT).contMDiffAt (cx.open_target.mem_nhds hxT)
  have hcy : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, D) ∞ cy.symm Y₀ :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, D)) (n := ∞) (x := y) _ hyT).contMDiffAt (cy.open_target.mem_nhds hyT)
  let p := r (affinePerturbedValue h s A x)
  let c := extChartAt 𝓘(ℝ, F) p
  let g := c ∘ r
  have hxC : r (affinePerturbedValue h s A x) ∈ c.source := mem_extChartAt_source p
  have hyC : r (affinePerturbedValue h s A y) ∈ c.source := hEq ▸ hxC
  have hrAt {q : E} (hq : q ∈ U) := (hr q hq).contMDiffAt (hU.mem_nhds hq)
  have hgAt {q : E} (hq : q ∈ U) (hqC : r q ∈ c.source) : ContDiffAt ℝ ∞ g q := by
    have hc : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ c (r q) :=
      contMDiffAt_extChartAt' (by simpa [c] using hqC)
    exact (hc.comp q (hrAt hq)).contDiffAt
  have hSep : (s ∘ cx.symm) X₀ ≠ (s ∘ cy.symm) Y₀ := by
    simpa only [comp_apply, sx, sy] using (hInj.ne hxy)
  have hpx : affinePerturbedValue (h ∘ cx.symm) (s ∘ cx.symm) A X₀ = affinePerturbedValue h s A x := by
    simp only [affinePerturbedValue, comp_apply, sx]
  have hpy : affinePerturbedValue (h ∘ cy.symm) (s ∘ cy.symm) A Y₀ = affinePerturbedValue h s A y := by
    simp only [affinePerturbedValue, comp_apply, sy]
  have hOnto : Surjective (fderiv ℝ g (affinePerturbedValue h s A x)) :=
    fderiv_extChartAt_comp_surjective (hrAt hxU) hxC (hSub _ hxU)
  obtain ⟨L, hL, hRank⟩ := affinePerturbation_collision_regular
    (((hh _).comp X₀ hcx).contDiffAt) (((hh _).comp Y₀ hcy).contDiffAt)
    (((hs _).comp X₀ hcx).contDiffAt) (((hs _).comp Y₀ hcy).contDiffAt)
    hSep (hpx.symm ▸ hgAt hxU hxC) (hpy.symm ▸ hgAt hyU hyC) (hpx.symm ▸ hOnto)
  refine ⟨fun q : X × X => (cx q.1, cy q.2), _, L,
    ((cx.continuousAt hxS).comp continuousAt_fst).prodMk ((cy.continuousAt hyS).comp continuousAt_snd),
    hL, hRank, ?_, ?_⟩
  · change g (affinePerturbedValue (h ∘ cx.symm) (s ∘ cx.symm) A X₀) -
      g (affinePerturbedValue (h ∘ cy.symm) (s ∘ cy.symm) A Y₀) = 0
    rw [hpx, hpy, show g (affinePerturbedValue h s A x) = g (affinePerturbedValue h s A y) from congrArg c hEq, sub_self]
  · have hEx : ∀ᶠ z : Par × (X × X) in 𝓝 (A, x, y), z.2.1 ∈ cx.source :=
      (continuous_snd.fst.continuousAt (x := (A, x, y))).eventually (cx.open_source.eventually_mem hxS)
    have hEy : ∀ᶠ z : Par × (X × X) in 𝓝 (A, x, y), z.2.2 ∈ cy.source :=
      (continuous_snd.snd.continuousAt (x := (A, x, y))).eventually (cy.open_source.eventually_mem hyS)
    filter_upwards [hEx, hEy] with z hzx hzy hz
    change c (r (affinePerturbedValue (h ∘ cx.symm) (s ∘ cx.symm) z.1 (cx z.2.1))) -
      c (r (affinePerturbedValue (h ∘ cy.symm) (s ∘ cy.symm) z.1 (cy z.2.2))) = 0
    simp only [affinePerturbedValue, comp_apply, cx.left_inv hzx, cy.left_inv hzy]
    exact sub_eq_zero.mpr (congrArg c hz.2.2.2)

end

end Uniruledness.AbelianCover
