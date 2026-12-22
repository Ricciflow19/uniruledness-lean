import Uniruledness.AbelianCover.LaurentCoefficientSeries
import Uniruledness.AbelianCover.ToricLaurentCoefficients

/-!
# Extracting coefficients of a normally convergent toric series
-/

namespace Uniruledness.AbelianCover

open Metric Set Uniruledness.AppendixA
open scoped BigOperators

noncomputable section

private abbrev V := Fin 3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

private def coordinateCircles (J : Finset (Fin 3)) (r : Fin 3 → ℝ) : Set V :=
  {z | ∀ j ∈ J, z j ∈ sphere 0 (r j)}

private theorem circle_nonzero {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : z ∈ sphere 0 r) : z ≠ 0 := by
  rintro rfl
  have he : (0 : ℝ) = r := by simpa using hz
  exact hr.ne' he.symm

private theorem coordinateCircles_update {J : Finset (Fin 3)} {r : Fin 3 → ℝ} {i : Fin 3}
    {x : V} (hx : x ∈ coordinateCircles (J.erase i) r) {z : ℂ} (hz : z ∈ sphere 0 (r i)) :
    Function.update x i z ∈ coordinateCircles J r := by
  intro j hj
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using hz
  · simpa only [Function.update_of_ne h] using hx j (Finset.mem_erase.mpr ⟨h, hj⟩)

omit [CompleteSpace E] in
private theorem toricCoordinateLaurentStep_congr_circles
    {J : Finset (Fin 3)} {r : Fin 3 → ℝ} {f g : V → E} (hfg : EqOn f g (coordinateCircles J r))
    (i : Fin 3) (hr : 0 ≤ r i) (m : ℤ) :
    EqOn (toricCoordinateLaurentStep i (r i) m f) (toricCoordinateLaurentStep i (r i) m g)
      (coordinateCircles (J.erase i) r) :=
  fun _ hx => annularLaurentCoefficient_congr hr m (fun _ hz => hfg (coordinateCircles_update hx hz))

omit [CompleteSpace E] in
private theorem toricCoordinateLaurentStep_norm_bound
    {J : Finset (Fin 3)} {r : Fin 3 → ℝ} {f : V → E} {M : ℝ}
    (hBound : ∀ x ∈ coordinateCircles J r, ‖f x‖ ≤ M)
    (i : Fin 3) (hr : 0 < r i) (m : ℤ) (x : V) (hx : x ∈ coordinateCircles (J.erase i) r) :
    ‖toricCoordinateLaurentStep i (r i) m f x‖ ≤ M * r i ^ (-m) :=
  annularLaurentCoefficient_norm_le hr (fun _ hz => hBound _ (coordinateCircles_update hx hz)) m

variable {ι : Type*} [Countable ι]

set_option maxHeartbeats 7700000 in
private theorem toricCoordinateLaurentStep_hasSum_of_uniform_bound
    {J : Finset (Fin 3)} {r : Fin 3 → ℝ} (hr : ∀ j, 0 < r j)
    {F : ι → V → E} (hF : ∀ t, DifferentiableOn ℂ (F t) (puncturedCoordinates J))
    {u : ι → ℝ} (hu : Summable u)
    (hBound : ∀ t x, x ∈ coordinateCircles J r → ‖F t x‖ ≤ u t)
    (i : Fin 3) (m : ℤ) (x : V) (hx : x ∈ coordinateCircles (J.erase i) r) :
    HasSum (fun t => toricCoordinateLaurentStep i (r i) m (F t) x)
      (toricCoordinateLaurentStep i (r i) m (fun z => ∑' t, F t z) x) := by
  have hMap : MapsTo (Function.update x i) (sphere 0 (r i)) (puncturedCoordinates J) :=
    fun _ hz j hj => circle_nonzero (hr j) (coordinateCircles_update hx hz j hj)
  have hC (t : ι) : ContinuousOn (fun z => F t (Function.update x i z)) (sphere 0 (r i)) :=
    (hF t).continuousOn.comp (differentiable_coordinate_update i x).continuous.continuousOn hMap
  exact annularLaurentCoefficient_hasSum_of_uniform_bound hu (hr i) m hC
    (fun t _ hz => hBound t _ (coordinateCircles_update hx hz))

private theorem erasedFull₂ : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
private theorem erasedPair₁ : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide

set_option maxHeartbeats 8800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A toric Laurent coefficient commutes with a series of holomorphic
terms that has a summable norm bound on its three contour circles. -/
theorem toricLaurentCoefficientAtRadii_hasSum_of_uniform_bound
    {r : Fin 3 → ℝ} (hr : ∀ j, 0 < r j)
    {F : ι → V → E} (hF : ∀ t, DifferentiableOn ℂ (F t) (puncturedCoordinates Finset.univ))
    {u : ι → ℝ} (hu : Summable u)
    (hBound : ∀ t x, (∀ j, x j ∈ sphere 0 (r j)) → ‖F t x‖ ≤ u t)
    (m : Ray) :
    HasSum (fun t => toricLaurentCoefficientAtRadii (F t) r m)
      (toricLaurentCoefficientAtRadii (fun z => ∑' t, F t z) r m) := by
  let G (t : ι) := toricCoordinateLaurentStep 2 (r 2) m.z (F t)
  let H (t : ι) := toricCoordinateLaurentStep 1 (r 1) m.y (G t)
  let f (x : V) := ∑' t, F t x
  let g := toricCoordinateLaurentStep 2 (r 2) m.z f
  let h := toricCoordinateLaurentStep 1 (r 1) m.y g
  have hBound₃ (t : ι) (x : V) (hx : x ∈ coordinateCircles Finset.univ r) :
      ‖F t x‖ ≤ u t := hBound t x (fun i => hx i (Finset.mem_univ i))
  have hInner : EqOn g (fun z => ∑' t, G t z) (coordinateCircles {0, 1} r) := by
    intro z hz
    have hz' : z ∈ coordinateCircles (Finset.univ.erase 2) r := by rwa [erasedFull₂]
    exact (toricCoordinateLaurentStep_hasSum_of_uniform_bound hr hF hu hBound₃ 2 m.z z hz').tsum_eq.symm
  have hG (t : ι) : DifferentiableOn ℂ (G t) (puncturedCoordinates {0, 1}) := by
    simpa only [G, erasedFull₂] using toricCoordinateLaurentStep_differentiableOn (hF t) 2 (hr 2) m.z
  have hBG (t : ι) (z : V) (hz : z ∈ coordinateCircles {0, 1} r) :
      ‖G t z‖ ≤ u t * r 2 ^ (-m.z) :=
    toricCoordinateLaurentStep_norm_bound (hBound₃ t) 2 (hr 2) m.z z (by rwa [erasedFull₂])
  have hMid : EqOn h (fun z => ∑' t, H t z) (coordinateCircles {0} r) := by
    intro z hz
    have hz' : z ∈ coordinateCircles (({0, 1} : Finset (Fin 3)).erase 1) r := by rwa [erasedPair₁]
    exact (toricCoordinateLaurentStep_congr_circles hInner 1 (hr 1).le m.y hz').trans
      ((toricCoordinateLaurentStep_hasSum_of_uniform_bound hr hG (hu.mul_right _) hBG 1 m.y z hz').tsum_eq.symm)
  have hH (t : ι) : DifferentiableOn ℂ (H t) (puncturedCoordinates {0}) := by
    simpa only [H, erasedPair₁] using toricCoordinateLaurentStep_differentiableOn (hG t) 1 (hr 1) m.y
  have hBH (t : ι) (z : V) (hz : z ∈ coordinateCircles {0} r) :
      ‖H t z‖ ≤ u t * r 2 ^ (-m.z) * r 1 ^ (-m.y) :=
    toricCoordinateLaurentStep_norm_bound (hBG t) 1 (hr 1) m.y z (by rwa [erasedPair₁])
  have h0 : (0 : V) ∈ coordinateCircles (({0} : Finset (Fin 3)).erase 0) r := by
    simp [coordinateCircles]
  have hEq := toricCoordinateLaurentStep_congr_circles hMid 0 (hr 0).le m.x h0
  have hSum := toricCoordinateLaurentStep_hasSum_of_uniform_bound hr hH
    ((hu.mul_right _).mul_right _) hBH 0 m.x 0 h0
  change HasSum (fun t => toricCoordinateLaurentStep 0 (r 0) m.x (H t) 0)
    (toricCoordinateLaurentStep 0 (r 0) m.x h 0)
  rw [hEq]
  exact hSum

end

end Uniruledness.AbelianCover
