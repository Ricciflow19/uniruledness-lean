import Uniruledness.AbelianCover.DolbeaultEntirePotential
import Uniruledness.AbelianCover.SmoothCechOnePrimitive

/-!
# Holomorphic degree-one Čech vanishing on complex affine space
-/

namespace Uniruledness.AbelianCover

open Filter Set
open scoped ComplexConjugate ContDiff Topology

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ

private theorem antiDifferential_congr_of_eventuallyEq {n : ℕ} {f g : V n → ℂ} {x : V n}
    (h : f =ᶠ[𝓝 x] g) (v : V n) :
    antiHolomorphicFunctionDifferential f v x = antiHolomorphicFunctionDifferential g v x := by
  unfold antiHolomorphicFunctionDifferential
  rw [h.fderiv_eq]

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every holomorphic degree-one cocycle on an open cover of a complex
coordinate space has a holomorphic primitive on that cover. -/
theorem exists_holomorphicCechOnePrimitive_affineSpace {n : ℕ} {ι : Type*} (U : ι → Set (V n))
    (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ x : V n, ∃ i, x ∈ U i)
    (b : ι → ι → V n → ℂ) (hb : ∀ i j, DifferentiableOn ℂ (b i j) (U i ∩ U j))
    (hCocycle : ∀ i j k x, x ∈ U i → x ∈ U j → x ∈ U k →
      b i k x = b i j x + b j k x) :
    ∃ h : ι → V n → ℂ, (∀ i, DifferentiableOn ℂ (h i) (U i)) ∧
      ∀ i j x, x ∈ U i → x ∈ U j → b i j x = h j x - h i x := by
  classical
  obtain ⟨w, hw, hEq⟩ := exists_smoothCechOnePrimitive U hOpen hCover b hb hCocycle
  choose i hi using hCover
  let α (x : V n) := antiComplexLinearPart (fderiv ℝ (w (i x)) x)
  have hLocal (j : ι) (v : V n) :
      EqOn (fun x => α x v) (antiHolomorphicFunctionDifferential (w j) v) (U j) := by
    intro x hx
    let k := i x
    have hk : x ∈ U k := hi x
    have hD := ((hb j k) x ⟨hx, hk⟩).differentiableAt (((hOpen j).inter (hOpen k)).mem_nhds ⟨hx, hk⟩)
    have hn : b j k =ᶠ[𝓝 x] (fun y => w k y - w j y) := by
      filter_upwards [((hOpen j).inter (hOpen k)).eventually_mem ⟨hx, hk⟩] with y hy
      exact hEq j k y hy.1 hy.2
    have h0 := antiHolomorphicFunctionDifferential_eq_zero_of_differentiableAt hD v
    have h1 := antiDifferential_congr_of_eventuallyEq hn v
    rw [h0, antiHolomorphicFunctionDifferential_sub
      (((hw k).contDiffAt ((hOpen k).mem_nhds hk)).differentiableAt (by simp))
      (((hw j).contDiffAt ((hOpen j).mem_nhds hx)).differentiableAt (by simp))] at h1
    exact sub_eq_zero.mp h1.symm
  let a : SmoothDolbeaultOneData (univ : Set (V n)) := {
    coeff := α
    smooth := by
      intro v x _
      let j := i x
      have hx : x ∈ U j := hi x
      have hd : ContDiffOn ℝ ∞ (fderiv ℝ (w j)) (U j) :=
        (hw j).fderiv_of_isOpen (hOpen j) (by simp)
      have hD : ContDiffOn ℝ ∞ (antiHolomorphicFunctionDifferential (w j) v) (U j) :=
        (hd.clm_apply contDiffOn_const).add ((hd.clm_apply contDiffOn_const).const_smul Complex.I)
      have he : (fun y => α y v) =ᶠ[𝓝 x] antiHolomorphicFunctionDifferential (w j) v :=
        ((hOpen j).eventually_mem hx).mono (hLocal j v)
      exact ((hD.contDiffAt ((hOpen j).mem_nhds hx)).congr_of_eventuallyEq he).contDiffWithinAt
    closed := by
      intro x _ u v
      let j := i x
      have hx : x ∈ U j := hi x
      have hD := ((hw j).contDiffAt ((hOpen j).mem_nhds hx)).of_le
        (show (2 : ℕ∞ω) ≤ ∞ by simp)
      have he (d : V n) : (fun y => α y d) =ᶠ[𝓝 x] antiHolomorphicFunctionDifferential (w j) d :=
        ((hOpen j).eventually_mem hx).mono (hLocal j d)
      change antiHolomorphicFunctionDifferential (fun y => α y v) u x =
        antiHolomorphicFunctionDifferential (fun y => α y u) v x
      rw [antiDifferential_congr_of_eventuallyEq (he v) u, antiDifferential_congr_of_eventuallyEq (he u) v]
      exact antiHolomorphicFunctionDifferential_comm hD u v
  }
  obtain ⟨g, hg, hgSol⟩ := exists_dolbeaultPotential_entire a
  refine ⟨fun j x => w j x - g x, ?_, fun j k x hj hk => ?_⟩
  · intro j x hx
    have hwR := ((hw j).contDiffAt ((hOpen j).mem_nhds hx)).differentiableAt (by simp)
    have hgR : DifferentiableAt ℝ g x := hg.contDiffAt.differentiableAt (by simp)
    apply DifferentiableAt.differentiableWithinAt
    apply differentiableAt_complex_of_antiHolomorphicFunctionDifferential_eq_zero (hwR.sub hgR)
    intro v
    change antiHolomorphicFunctionDifferential (fun y => w j y - g y) v x = 0
    rw [antiHolomorphicFunctionDifferential_sub hwR hgR, hgSol]
    exact sub_eq_zero.mpr ((hLocal j v hx).symm)
  · change b j k x = (w k x - g x) - (w j x - g x)
    rw [hEq j k x hj hk]
    abel

end

end Uniruledness.AbelianCover
