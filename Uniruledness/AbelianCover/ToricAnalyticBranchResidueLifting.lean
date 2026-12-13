import Uniruledness.AbelianCover.ToricAnalyticBranchResidueCech
import Uniruledness.AbelianCover.ToricBranchHolomorphicExtension

/-!
# Čech vanishing for locally holomorphic analytic branch data
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev twist (k : ℤ) := liftCoordinates ⟨0, 0, -k⟩
private abbrev overlap (i : MaximalChart) (J : Finset MaximalChart) :=
  puncturedCoordinates (toricCechPuncturedCoordinates i J)

/-- The portion of one branch lying in the specified toric intersection,
expressed in the coordinates of vertex `i`. -/
def toricAnalyticBranchOnIntersection (b : Fin 4) (i : MaximalChart)
    (J : Finset MaximalChart) : Set V :=
  overlap i J ∩ {x | toricAnalyticBranchCoefficient b i x = 0}

/-- A function on the branch is locally given by holomorphic ambient germs. -/
def toricAnalyticBranchLocallyHolomorphic (b : Fin 4) (i : MaximalChart)
    (J : Finset MaximalChart) (r : V → ℂ) : Prop :=
  ∀ x ∈ overlap i J, ∃ (U : Set V) (f : V → ℂ), IsOpen U ∧ x ∈ U ∧ U ⊆ overlap i J ∧
    DifferentiableOn ℂ f U ∧ EqOn f r (U ∩ {y | toricAnalyticBranchCoefficient b i y = 0})

theorem toricAnalyticBranchLocallyHolomorphic.exists_extension {b : Fin 4} {i : MaximalChart}
    {J : Finset MaximalChart} {r : V → ℂ} (h : toricAnalyticBranchLocallyHolomorphic b i J r) :
    ∃ f : V → ℂ, DifferentiableOn ℂ f (overlap i J) ∧ EqOn f r (toricAnalyticBranchOnIntersection b i J) :=
  hBranchPolynomialSection_extend_holomorphic_on_intersection i J b r h

private theorem branchCoordinates_mem (b : Fin 4) (i j : MaximalChart) (J : Finset MaximalChart)
    (hj : j ∈ J) {x : V} (hx : x ∈ toricAnalyticBranchOnIntersection b i J) :
    toricAnalyticVertexCoordinates i j x ∈ toricAnalyticBranchOnIntersection b j J := by
  obtain ⟨he, _, hY⟩ := toricAnalyticVertexCoordinates_spec i j J hj hx.1
  obtain ⟨_, hUnit, hBranch⟩ := toricComplexBranchFrameChange_spec i j _ _ he.symm
  have hB := hBranch b
  change toricAnalyticBranchCoefficient b i x =
    toricComplexBranchFrameChange i j x * toricAnalyticBranchCoefficient b j (toricAnalyticVertexCoordinates i j x) at hB
  exact ⟨hY, (mul_eq_zero.mp (hB.symm.trans hx.2)).resolve_left hUnit⟩

private theorem branchIntersection_mono (b : Fin 4) (i : MaximalChart) {J J' : Finset MaximalChart}
    (h : J ⊆ J') : toricAnalyticBranchOnIntersection b i J' ⊆ toricAnalyticBranchOnIntersection b i J :=
  fun _ hx => ⟨toricCechPuncturedCoordinates_mono i h hx.1, hx.2⟩

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- First Čech cohomology of the negatively twisted analytic branch
residues vanishes, using the actual restrictions on all overlaps. -/
theorem hBranchNegativeAnalyticResidueCech_exact_one
    (b : Fin 4) (k : ℤ) (hk : 0 < k)
    (r : MaximalChart → MaximalChart → V → ℂ)
    (hr : ∀ i j, toricAnalyticBranchLocallyHolomorphic b i {i, j} (r i j))
    (hClosed : ∀ i j l, EqOn (toricAnalyticFrameCechDOne (twist k) r i j l) 0
      (toricAnalyticBranchOnIntersection b i {i, j, l})) :
    ∃ f : MaximalChart → V → ℂ, (∀ i, Differentiable ℂ (f i)) ∧
      ∀ i j, EqOn (r i j) (toricAnalyticFrameCechDZero (twist k) f i j)
        (toricAnalyticBranchOnIntersection b i {i, j}) := by
  choose a ha hAR using fun i j => (hr i j).exists_extension
  have hA (i j l : MaximalChart) (x : V) (hx : x ∈ toricAnalyticBranchOnIntersection b i {i, j, l}) :
      toricAnalyticFrameCechDOne (twist k) a i j l x = 0 := by
    have hy := branchCoordinates_mem b i j {i, j, l} (by simp) hx
    have he := hClosed i j l hx
    change toricAnalyticFrameCechDOne (twist k) r i j l x = 0 at he
    rw [← he]
    unfold toricAnalyticFrameCechDOne toricAnalyticTransportFrame
    simp only [Pi.add_apply, Pi.sub_apply]
    rw [hAR j l (branchIntersection_mono b j (by simp) hy),
      hAR i l (branchIntersection_mono b i (by simp) hx),
      hAR i j (branchIntersection_mono b i (by simp) hx)]
  obtain ⟨f, hf, hEq⟩ := hBranchNegativeAnalyticResidueCech_exact_one_of_lifts b k hk a ha
    (fun i j l x hx hβ => hA i j l x ⟨hx, hβ⟩)
  exact ⟨f, hf, fun i j _ hx => (hAR i j hx).symm.trans (hEq i j _ hx.1 hx.2)⟩

set_option maxHeartbeats 9500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Global negatively twisted analytic branch residues vanish on each vertex. -/
theorem hBranchNegativeAnalyticResidueCech_zero
    (b : Fin 4) (k : ℤ) (hk : 0 < k)
    (r : MaximalChart → V → ℂ)
    (hr : ∀ i, toricAnalyticBranchLocallyHolomorphic b i {i} (r i))
    (hClosed : ∀ i j, EqOn (toricAnalyticFrameCechDZero (twist k) r i j) 0
      (toricAnalyticBranchOnIntersection b i {i, j})) :
    ∀ i, EqOn (r i) 0 (toricAnalyticBranchOnIntersection b i {i}) := by
  choose f hf hFR using fun i => (hr i).exists_extension
  have hf' (i : MaximalChart) : Differentiable ℂ (f i) := by
    apply differentiableOn_univ.mp
    simpa [toricCechPuncturedCoordinates_singleton, puncturedCoordinates] using hf i
  have hF (i j : MaximalChart) (x : V) (hx : x ∈ toricAnalyticBranchOnIntersection b i {i, j}) :
      toricAnalyticFrameCechDZero (twist k) f i j x = 0 := by
    have hy := branchCoordinates_mem b i j {i, j} (by simp) hx
    have he := hClosed i j hx
    change toricAnalyticFrameCechDZero (twist k) r i j x = 0 at he
    rw [← he]
    unfold toricAnalyticFrameCechDZero toricAnalyticTransportFrame
    simp only [Pi.sub_apply]
    rw [hFR j (branchIntersection_mono b j (by simp) hy),
      hFR i (branchIntersection_mono b i (by simp) hx)]
  have hZero := hBranchNegativeAnalyticResidueCech_zero_of_lifts b k hk f hf'
    (fun i j x hx hβ => hF i j x ⟨hx, hβ⟩)
  exact fun i _ hx => (hFR i hx).symm.trans (hZero i _ hx.2)

end

end Uniruledness.AbelianCover
