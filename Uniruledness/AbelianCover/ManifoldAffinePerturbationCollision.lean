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


section LinearFeature

variable {W D' Y : Type*}
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup D'] [InnerProductSpace ℝ D'] [FiniteDimensional ℝ D']
  [TopologicalSpace Y] [ChartedSpace D' Y] [IsManifold 𝓘(ℝ, D') ∞ Y]

local notation "P'" => W →L[ℝ] E

/-- Parameters at which the two maps collide at a specified
pair of source points. -/
def linearFeatureCollisionParameters (U : Set E)
    (h₁ : X → E) (s₁ : X → W) (h₂ : Y → E) (s₂ : Y → W)
    (r : E → M) (S : Set (X × Y)) : Set P' :=
  Prod.fst '' {z : P' × (X × Y) | z.2 ∈ S ∧
    linearFeaturePerturbedValue h₁ s₁ z.1 z.2.1 ∈ U ∧
    linearFeaturePerturbedValue h₂ s₂ z.1 z.2.2 ∈ U ∧
    r (linearFeaturePerturbedValue h₁ s₁ z.1 z.2.1) = r (linearFeaturePerturbedValue h₂ s₂ z.1 z.2.2)}

set_option maxHeartbeats 6500000 in
/-- A collision between two manifolds costs the target
dimension when the first evaluation can vary independently.
Only the pairs of interest need satisfy that condition. -/
theorem dimH_linearFeatureCollisionParameters_le
    [SecondCountableTopology X] [SecondCountableTopology Y] {U : Set E} (hU : IsOpen U)
    {h₁ : X → E} {s₁ : X → W} {h₂ : Y → E} {s₂ : Y → W}
    {r : E → M} {S : Set (X × Y)}
    (hh₁ : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, E) ∞ h₁)
    (hs₁ : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, W) ∞ s₁)
    (hh₂ : ContMDiff 𝓘(ℝ, D') 𝓘(ℝ, E) ∞ h₂)
    (hs₂ : ContMDiff 𝓘(ℝ, D') 𝓘(ℝ, W) ∞ s₂)
    (hSep : ∀ x y, (x, y) ∈ S → ∀ w : E, ∃ A : P', A (s₁ x) = w ∧ A (s₂ y) = 0)
    (hr : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ r U)
    (hSub : ∀ y ∈ U, Surjective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r y)) :
    dimH (linearFeatureCollisionParameters U h₁ s₁ h₂ s₂ r S) ≤
      (finrank ℝ (P' × (D × D')) - finrank ℝ F : ℕ) := by
  let B : Set (P' × (X × Y)) := {z | z.2 ∈ S ∧
    linearFeaturePerturbedValue h₁ s₁ z.1 z.2.1 ∈ U ∧
    linearFeaturePerturbedValue h₂ s₂ z.1 z.2.2 ∈ U ∧
    r (linearFeaturePerturbedValue h₁ s₁ z.1 z.2.1) = r (linearFeaturePerturbedValue h₂ s₂ z.1 z.2.2)}
  change dimH (Prod.fst '' B) ≤ _
  refine dimH_badParameters_le_of_locally_regular_zeros (P := P') (A := X × Y)
    (S := B) (X := D × D') (F := F) ?_
  rintro ⟨A, x, y⟩ ⟨hxy, hxU, hyU, hEq⟩
  let cx := chartAt D x
  let cy := chartAt D' y
  let X₀ := cx x
  let Y₀ := cy y
  have hxS : x ∈ cx.source := mem_chart_source D x
  have hyS : y ∈ cy.source := mem_chart_source D' y
  have hxT : X₀ ∈ cx.target := cx.map_source hxS
  have hyT : Y₀ ∈ cy.target := cy.map_source hyS
  have sx : cx.symm X₀ = x := cx.left_inv hxS
  have sy : cy.symm Y₀ = y := cy.left_inv hyS
  have hcx : ContMDiffAt 𝓘(ℝ, D) 𝓘(ℝ, D) ∞ cx.symm X₀ :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, D)) (n := ∞) (x := x) _ hxT).contMDiffAt (cx.open_target.mem_nhds hxT)
  have hcy : ContMDiffAt 𝓘(ℝ, D') 𝓘(ℝ, D') ∞ cy.symm Y₀ :=
    (contMDiffOn_chart_symm (I := 𝓘(ℝ, D')) (n := ∞) (x := y) _ hyT).contMDiffAt (cy.open_target.mem_nhds hyT)
  let p := r (linearFeaturePerturbedValue h₁ s₁ A x)
  let c := extChartAt 𝓘(ℝ, F) p
  let g := c ∘ r
  have hxC : r (linearFeaturePerturbedValue h₁ s₁ A x) ∈ c.source := mem_extChartAt_source p
  have hyC : r (linearFeaturePerturbedValue h₂ s₂ A y) ∈ c.source := hEq ▸ hxC
  have hrAt {q : E} (hq : q ∈ U) := (hr q hq).contMDiffAt (hU.mem_nhds hq)
  have hgAt {q : E} (hq : q ∈ U) (hqC : r q ∈ c.source) : ContDiffAt ℝ ∞ g q := by
    have hc : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ c (r q) :=
      contMDiffAt_extChartAt' (by simpa [c] using hqC)
    exact (hc.comp q (hrAt hq)).contDiffAt
  have hS' (w : E) : ∃ B : P', B ((s₁ ∘ cx.symm) X₀) = w ∧ B ((s₂ ∘ cy.symm) Y₀) = 0 := by
    simpa only [comp_apply, sx, sy] using hSep x y hxy w
  have hpx : linearFeaturePerturbedValue (h₁ ∘ cx.symm) (s₁ ∘ cx.symm) A X₀ = linearFeaturePerturbedValue h₁ s₁ A x := by
    simp only [linearFeaturePerturbedValue, comp_apply, sx]
  have hpy : linearFeaturePerturbedValue (h₂ ∘ cy.symm) (s₂ ∘ cy.symm) A Y₀ = linearFeaturePerturbedValue h₂ s₂ A y := by
    simp only [linearFeaturePerturbedValue, comp_apply, sy]
  have hOnto : Surjective (fderiv ℝ g (linearFeaturePerturbedValue h₁ s₁ A x)) :=
    fderiv_extChartAt_comp_surjective (hrAt hxU) hxC (hSub _ hxU)
  obtain ⟨L, hL, hRank⟩ := linearFeaturePerturbation_collision_regular
    (((hh₁ _).comp X₀ hcx).contDiffAt) (((hh₂ _).comp Y₀ hcy).contDiffAt)
    (((hs₁ _).comp X₀ hcx).contDiffAt) (((hs₂ _).comp Y₀ hcy).contDiffAt)
    hS' (hpx.symm ▸ hgAt hxU hxC) (hpy.symm ▸ hgAt hyU hyC) (hpx.symm ▸ hOnto)
  refine ⟨fun q : X × Y => (cx q.1, cy q.2), _, L,
    ((cx.continuousAt hxS).comp continuousAt_fst).prodMk ((cy.continuousAt hyS).comp continuousAt_snd),
    hL, hRank, ?_, ?_⟩
  · change g (linearFeaturePerturbedValue (h₁ ∘ cx.symm) (s₁ ∘ cx.symm) A X₀) -
      g (linearFeaturePerturbedValue (h₂ ∘ cy.symm) (s₂ ∘ cy.symm) A Y₀) = 0
    rw [hpx, hpy, show g (linearFeaturePerturbedValue h₁ s₁ A x) = g (linearFeaturePerturbedValue h₂ s₂ A y) from congrArg c hEq, sub_self]
  · have hEx : ∀ᶠ z : P' × (X × Y) in 𝓝 (A, x, y), z.2.1 ∈ cx.source :=
      (continuous_snd.fst.continuousAt (x := (A, x, y))).eventually (cx.open_source.eventually_mem hxS)
    have hEy : ∀ᶠ z : P' × (X × Y) in 𝓝 (A, x, y), z.2.2 ∈ cy.source :=
      (continuous_snd.snd.continuousAt (x := (A, x, y))).eventually (cy.open_source.eventually_mem hyS)
    filter_upwards [hEx, hEy] with z hzx hzy hz
    change c (r (linearFeaturePerturbedValue (h₁ ∘ cx.symm) (s₁ ∘ cx.symm) z.1 (cx z.2.1))) -
      c (r (linearFeaturePerturbedValue (h₂ ∘ cy.symm) (s₂ ∘ cy.symm) z.1 (cy z.2.2))) = 0
    simp only [linearFeaturePerturbedValue, comp_apply, cx.left_inv hzx, cy.left_inv hzy]
    exact sub_eq_zero.mpr (congrArg c hz.2.2.2)


end LinearFeature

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
  let s' (x : X) := (s x, (1 : ℝ))
  let S : Set (X × X) := {z | z.1 ≠ z.2}
  have hs' : ContMDiff 𝓘(ℝ, D) 𝓘(ℝ, V × ℝ) ∞ s' := hs.prodMk_space contMDiff_const
  exact dimH_linearFeatureCollisionParameters_le (S := S) hU hh hs' hh hs'
    (fun x y hxy w => exists_affinePerturbation_two_values (hInj.ne hxy) w (0 : E)) hr hSub

end

end Uniruledness.AbelianCover
