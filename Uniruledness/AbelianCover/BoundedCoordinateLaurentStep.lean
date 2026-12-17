import Uniruledness.AbelianCover.LocalAnnularLaurentSeries
import Uniruledness.AbelianCover.ToricCoordinateLaurentStep

/-!
# Laurent projection on products of bounded plane domains
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set

noncomputable section

private abbrev V (n : ℕ) := Fin n → ℂ

/-- Bounds on the selected coordinate radii, with no restriction on the
other coordinates. Negative lower radii describe filled disks. -/
def boundedAnnularCoordinates {n : ℕ} (J : Finset (Fin n)) (l R : Fin n → ℝ) :
    Set (V n) :=
  {z | ∀ j ∈ J, z j ∈ complexOpenAnnulus (l j) (R j)}

theorem boundedAnnularCoordinates_isOpen {n : ℕ} (J : Finset (Fin n)) (l R : Fin n → ℝ) :
    IsOpen (boundedAnnularCoordinates J l R) := by
  induction J using Finset.induction_on with
  | empty => simpa [boundedAnnularCoordinates] using (isOpen_univ : IsOpen (univ : Set (V n)))
  | insert i J hi ih =>
    have h : boundedAnnularCoordinates (insert i J) l R =
        (fun z : V n => z i) ⁻¹' complexOpenAnnulus (l i) (R i) ∩ boundedAnnularCoordinates J l R := by
      ext
      simp [boundedAnnularCoordinates, Finset.forall_mem_insert]
    rw [h]
    exact ((complexOpenAnnulus_isOpen _ _).preimage (continuous_apply i)).inter ih

private theorem update_mem_boundedAnnularCoordinates {n : ℕ}
    {J : Finset (Fin n)} {l R : Fin n → ℝ} {i : Fin n} {x : V n} {z : ℂ}
    (hx : x ∈ boundedAnnularCoordinates (J.erase i) l R)
    (hz : z ∈ complexOpenAnnulus (l i) (R i)) :
    Function.update x i z ∈ boundedAnnularCoordinates J l R := by
  intro j hj
  by_cases h : j = i
  · subst j
    simpa only [Function.update_self] using hz
  · simpa only [Function.update_of_ne h] using hx j (Finset.mem_erase.mpr ⟨h, hj⟩)

private theorem mem_annulus_of_mem_circle {l R r : ℝ} (hl : l < r) (hR : r < R)
    {z : ℂ} (hz : z ∈ sphere 0 r) : z ∈ complexOpenAnnulus l R := by
  have he : ‖z‖ = r := by simpa using mem_sphere_iff_norm.mp hz
  exact ⟨he.symm ▸ hl, he.symm ▸ hR⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {n : ℕ} {J : Finset (Fin n)} {l R : Fin n → ℝ} {f : V n → E}
variable (i : Fin n)

theorem boundedCoordinateLaurentStep_congr {g : V n → E}
    (hfg : EqOn f g (boundedAnnularCoordinates J l R))
    {r : ℝ} (hr : 0 ≤ r) (hl : l i < r) (hR : r < R i) (m : ℤ) :
    EqOn (toricCoordinateLaurentStep i r m f) (toricCoordinateLaurentStep i r m g)
      (boundedAnnularCoordinates (J.erase i) l R) := by
  intro x hx
  apply annularLaurentCoefficient_congr hr
  exact fun _ hz => hfg (update_mem_boundedAnnularCoordinates hx (mem_annulus_of_mem_circle hl hR hz))

private theorem boundedCoordinate_slice_differentiableOn
    (hf : DifferentiableOn ℂ f (boundedAnnularCoordinates J l R))
    {x : V n} (hx : x ∈ boundedAnnularCoordinates (J.erase i) l R) :
    DifferentiableOn ℂ (fun z => f (Function.update x i z)) (complexOpenAnnulus (l i) (R i)) :=
  hf.comp (differentiable_coordinate_update i x).differentiableOn
    (fun _ hz => update_mem_boundedAnnularCoordinates hx hz)

theorem boundedCoordinateLaurentStep_radius_eq
    (hf : DifferentiableOn ℂ f (boundedAnnularCoordinates J l R))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (hlr : l i < r) (hls : l i < s)
    (hrR : r < R i) (hsR : s < R i) (m : ℤ) :
    EqOn (toricCoordinateLaurentStep i r m f) (toricCoordinateLaurentStep i s m f)
      (boundedAnnularCoordinates (J.erase i) l R) := by
  intro x hx
  exact annularLaurentCoefficient_eq_on_openAnnulus (boundedCoordinate_slice_differentiableOn i hf hx)
    hr hs hlr hls hrR hsR m

theorem boundedCoordinateLaurentStep_eq_zero_of_filled
    (hf : DifferentiableOn ℂ f (boundedAnnularCoordinates J l R))
    {r : ℝ} (hr : 0 ≤ r) (hl : l i < 0) (hR : r < R i) {m : ℤ} (hm : m < 0) :
    EqOn (toricCoordinateLaurentStep i r m f) 0 (boundedAnnularCoordinates (J.erase i) l R) := by
  intro x hx
  exact annularLaurentCoefficient_eq_zero_of_filled_annulus
    (boundedCoordinate_slice_differentiableOn i hf hx) hl hr hR hm

variable [CompleteSpace E]

theorem boundedCoordinateLaurentStep_differentiableOn
    (hf : DifferentiableOn ℂ f (boundedAnnularCoordinates J l R))
    {r : ℝ} (hr : 0 < r) (hl : l i < r) (hR : r < R i) (m : ℤ) :
    DifferentiableOn ℂ (toricCoordinateLaurentStep i r m f) (boundedAnnularCoordinates (J.erase i) l R) :=
  coordinateLaurentCoefficient_differentiableOn_of_circle_subset i (boundedAnnularCoordinates_isOpen _ _ _)
    (boundedAnnularCoordinates_isOpen _ _ _) hf
    (fun _ hz => mem_annulus_of_mem_circle hl hR hz)
    (fun _ hx _ hz => update_mem_boundedAnnularCoordinates hx hz) hr m

theorem boundedCoordinateLaurentStep_hasSum
    (hf : DifferentiableOn ℂ f (boundedAnnularCoordinates J l R))
    {r : ℝ} (hr : 0 < r) (hl : l i < r) (hR : r < R i)
    {x : V n} (hx : x ∈ boundedAnnularCoordinates (J.erase i) l R)
    (hi : x i ∈ complexOpenAnnulus (l i) (R i)) (h₀ : x i ≠ 0) :
    HasSum (fun m : ℤ => x i ^ m • toricCoordinateLaurentStep i r m f x) (f x) := by
  simpa only [toricCoordinateLaurentStep, Function.update_eq_self] using
    localAnnularLaurent_hasSum (boundedCoordinate_slice_differentiableOn i hf hx) hr hl hR hi h₀

end

end Uniruledness.AbelianCover
