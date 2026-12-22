import Uniruledness.AbelianCover.BoundedCoordinateLaurentStep
import Uniruledness.AbelianCover.LocalLaurentRadiusBounds
import Uniruledness.AbelianCover.ToricLaurentExpansion
import Uniruledness.AbelianCover.ToricLaurentSupport

/-!
# Laurent coefficients on bounded products of annuli
-/

namespace Uniruledness.AbelianCover

open Complex Metric Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev domain (l R : Fin 3 → ℝ) := boundedAnnularCoordinates Finset.univ l R

/-- The positive contour radii lie strictly inside the radial domain. -/
def InteriorPolyradius (l R r : Fin 3 → ℝ) : Prop :=
  ∀ j, 0 < r j ∧ l j < r j ∧ r j < R j

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
variable {l R : Fin 3 → ℝ}

private theorem reverse_erase_two : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
private theorem reverse_erase_one : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide
private theorem reverse_erase_zero : ({0} : Finset (Fin 3)).erase 0 = ∅ := by decide

set_option maxHeartbeats 6200000 in
/-- The Laurent coefficients on a product of annuli are independent
of the positive interior contour radii. -/
theorem boundedToricLaurentCoefficientAtRadii_eq {f : V → E} (hf : DifferentiableOn ℂ f (boundedAnnularCoordinates Finset.univ l R))
    {r s : Fin 3 → ℝ} (hr : InteriorPolyradius l R r) (hs : InteriorPolyradius l R s) (m : Ray) :
    toricLaurentCoefficientAtRadii f r m = toricLaurentCoefficientAtRadii f s m := by
  have hInner := boundedCoordinateLaurentStep_radius_eq 2 hf (hr 2).1 (hs 2).1 (hr 2).2.1 (hs 2).2.1 (hr 2).2.2 (hs 2).2.2 m.z
  rw [reverse_erase_two] at hInner
  have hInner₁ := boundedCoordinateLaurentStep_congr 1 hInner (hr 1).1.le (hr 1).2.1 (hr 1).2.2 m.y
  rw [reverse_erase_one] at hInner₁
  have hInner₂ := boundedCoordinateLaurentStep_congr 0 hInner₁ (hr 0).1.le (hr 0).2.1 (hr 0).2.2 m.x
  rw [reverse_erase_zero] at hInner₂
  have hD₂ := boundedCoordinateLaurentStep_differentiableOn 2 hf (hs 2).1 (hs 2).2.1 (hs 2).2.2 m.z
  rw [reverse_erase_two] at hD₂
  have hMid := boundedCoordinateLaurentStep_radius_eq 1 hD₂ (hr 1).1 (hs 1).1 (hr 1).2.1 (hs 1).2.1 (hr 1).2.2 (hs 1).2.2 m.y
  rw [reverse_erase_one] at hMid
  have hMid₁ := boundedCoordinateLaurentStep_congr 0 hMid (hr 0).1.le (hr 0).2.1 (hr 0).2.2 m.x
  rw [reverse_erase_zero] at hMid₁
  have hD₁ := boundedCoordinateLaurentStep_differentiableOn 1 hD₂ (hs 1).1 (hs 1).2.1 (hs 1).2.2 m.y
  rw [reverse_erase_one] at hD₁
  have hOuter := boundedCoordinateLaurentStep_radius_eq 0 hD₁ (hr 0).1 (hs 0).1 (hr 0).2.1 (hs 0).2.1 (hr 0).2.2 (hs 0).2.2 m.x
  rw [reverse_erase_zero] at hOuter
  have h0 : (0 : V) ∈ boundedAnnularCoordinates ∅ l R := by simp [boundedAnnularCoordinates]
  exact (hInner₂ h0).trans ((hMid₁ h0).trans (hOuter h0))

private theorem boundedCoordinateLaurentStep_preserves_zero {n : ℕ}
    {J : Finset (Fin n)} {l R : Fin n → ℝ} {f : (Fin n → ℂ) → E}
    (hf : EqOn f 0 (boundedAnnularCoordinates J l R))
    (i : Fin n) {r : ℝ} (hr : 0 < r) (hlr : l i < r) (hrR : r < R i) (m : ℤ) :
    EqOn (toricCoordinateLaurentStep i r m f) 0 (boundedAnnularCoordinates (J.erase i) l R) := by
  intro x hx
  have h := (boundedCoordinateLaurentStep_congr i hf hr.le hlr hrR m) hx
  rw [h]
  simp [toricCoordinateLaurentStep, annularLaurentCoefficient, circleIntegral]

set_option maxHeartbeats 8100000 in
/-- The Laurent series of a holomorphic section on a standard mixed
coordinate domain has no negative exponent along any filled coordinate. -/
theorem boundedToricLaurentCoefficientAtRadii_eq_zero_of_filled
    {f : V → E} (hf : DifferentiableOn ℂ f (boundedAnnularCoordinates Finset.univ l R))
    {r : Fin 3 → ℝ} (hr : InteriorPolyradius l R r) (m : Ray)
    {i : Fin 3} (hi : l i < 0) (hm : toricLaurentExponent m i < 0) :
    toricLaurentCoefficientAtRadii f r m = 0 := by
  let f₂ := toricCoordinateLaurentStep 2 (r 2) m.z f
  let f₁ := toricCoordinateLaurentStep 1 (r 1) m.y f₂
  have hD₂ : DifferentiableOn ℂ f₂ (boundedAnnularCoordinates (Finset.univ.erase 2) l R) :=
    boundedCoordinateLaurentStep_differentiableOn 2 hf (hr 2).1 (hr 2).2.1 (hr 2).2.2 m.z
  have hD₁ : DifferentiableOn ℂ f₁ (boundedAnnularCoordinates ((Finset.univ.erase 2).erase 1) l R) :=
    boundedCoordinateLaurentStep_differentiableOn 1 hD₂ (hr 1).1 (hr 1).2.1 (hr 1).2.2 m.y
  have h0 : (0 : V) ∈ boundedAnnularCoordinates (((Finset.univ.erase 2).erase 1).erase 0) l R := by
    intro j hj
    fin_cases j <;> simp at hj
  fin_cases i
  · exact boundedCoordinateLaurentStep_eq_zero_of_filled 0 hD₁ (hr 0).1.le hi (hr 0).2.2 hm h0
  · have h' := boundedCoordinateLaurentStep_eq_zero_of_filled 1 hD₂ (hr 1).1.le hi (hr 1).2.2 hm
    exact (boundedCoordinateLaurentStep_preserves_zero h' 0 (hr 0).1 (hr 0).2.1 (hr 0).2.2 m.x) h0
  · have h' := boundedCoordinateLaurentStep_eq_zero_of_filled 2 hf (hr 2).1.le hi (hr 2).2.2 hm
    have h'' := boundedCoordinateLaurentStep_preserves_zero h' 1 (hr 1).1 (hr 1).2.1 (hr 1).2.2 m.y
    exact (boundedCoordinateLaurentStep_preserves_zero h'' 0 (hr 0).1 (hr 0).2.1 (hr 0).2.2 m.x) h0


set_option maxHeartbeats 5400000 in
/-- Absolute summability at all admissible coordinate radii in a
bounded radial product. -/
theorem boundedToricLaurentCoefficient_summable_at_radius {f : V → E}
    (hf : DifferentiableOn ℂ f (domain l R)) {t r : Fin 3 → ℝ}
    (ht : InteriorPolyradius l R t) (hr : InteriorPolyradius l R r) :
    Summable (fun m => ‖toricLaurentCoefficientAtRadii f t m‖ * toricLaurentRadiusWeight r m) := by
  let a (j : Fin 3) := (max 0 (l j) + r j) / 2
  let b (j : Fin 3) := (r j + R j) / 2
  have ha (j : Fin 3) : 0 < a j ∧ l j < a j ∧ a j < r j := by
    have h := max_lt_iff.mpr ⟨(hr j).1, (hr j).2.1⟩
    dsimp [a]
    constructor
    · linarith [le_max_left (0 : ℝ) (l j)]
    · constructor <;> linarith [le_max_right (0 : ℝ) (l j)]
  have hb (j : Fin 3) : r j < b j ∧ b j < R j := by
    have h := (hr j).2.2
    dsimp [b]
    constructor <;> linarith
  apply toricLaurent_summable_at_radius_between _ (fun j => (ha j).1)
    (fun j => (ha j).2.2) (fun j => (hb j).1)
  intro p
  let q (j : Fin 3) := if p j then b j else a j
  have hq : InteriorPolyradius l R q := by
    intro j
    dsimp [q]
    split
    · exact ⟨(hr j).1.trans (hb j).1, (hr j).2.1.trans (hb j).1, (hb j).2⟩
    · exact ⟨(ha j).1, (ha j).2.1, (ha j).2.2.trans (hr j).2.2⟩
  let K := (univ : Set (Fin 3)).pi (fun j => sphere (0 : ℂ) (q j))
  have hK : IsCompact K := isCompact_univ_pi (fun j => isCompact_sphere 0 (q j))
  have hSub : K ⊆ domain l R := by
    intro x hx j _
    have he : ‖x j‖ = q j := by simpa using mem_sphere_iff_norm.mp (hx j (mem_univ j))
    exact ⟨he.symm ▸ (hq j).2.1, he.symm ▸ (hq j).2.2⟩
  obtain ⟨M, hM⟩ := hK.bddAbove_image (hf.continuousOn.mono hSub).norm
  refine ⟨M, fun m => ?_⟩
  rw [boundedToricLaurentCoefficientAtRadii_eq hf ht hq]
  exact toricLaurentCoefficientAtRadii_norm_le (fun j => (hq j).1)
    (fun x hx => hM ⟨x, fun j _ => hx j, rfl⟩) m

private def reversedRayEquiv : ℤ × (ℤ × ℤ) ≃ Ray where
  toFun p := ⟨p.2.2, p.2.1, p.1⟩
  invFun m := (m.z, m.y, m.x)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem erase₂ : (Finset.univ : Finset (Fin 3)).erase 2 = {0, 1} := by decide
private theorem erase₁ : ({0, 1} : Finset (Fin 3)).erase 1 = {0} := by decide

set_option maxHeartbeats 8800000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Laurent expansion of a holomorphic function on the ordinary
bounded coordinate product converges absolutely to its value at
every point with nonzero coordinates. -/
theorem boundedToricLaurentExpansion_hasSum {f : V → E} (hf : DifferentiableOn ℂ f (domain l R))
    {t : Fin 3 → ℝ} (ht : InteriorPolyradius l R t)
    {z : V} (hz : z ∈ domain l R) (hz₀ : ∀ i, z i ≠ 0) :
    HasSum (fun m : Ray => toricLaurentMonomial z m • toricLaurentCoefficientAtRadii f t m) (f z) := by
  let F (m : Ray) := toricLaurentMonomial z m • toricLaurentCoefficientAtRadii f t m
  have hNormPos (i : Fin 3) : 0 < ‖z i‖ := norm_pos_iff.mpr (hz₀ i)
  have hNorm : Summable (fun m => ‖F m‖) := by
    simpa only [F, norm_smul, toricLaurentMonomial, toricLaurentRadiusWeight, norm_mul, Complex.norm_zpow,
      mul_comm] using boundedToricLaurentCoefficient_summable_at_radius hf ht
        (r := fun i => ‖z i‖) (fun i => ⟨hNormPos i, hz i (Finset.mem_univ i)⟩)
  have hF : Summable F := hNorm.of_norm
  have hProd : HasSum (fun p : ℤ × (ℤ × ℤ) => F ⟨p.2.2, p.2.1, p.1⟩) (∑' m, F m) :=
    (reversedRayEquiv.hasSum_iff).mpr hF.hasSum
  let f₂ (k : ℤ) := toricCoordinateLaurentStep 2 (t 2) k f
  let f₁ (k j : ℤ) := toricCoordinateLaurentStep 1 (t 1) j (f₂ k)
  have hD₂ (k : ℤ) : DifferentiableOn ℂ (f₂ k) (boundedAnnularCoordinates {0, 1} l R) := by
    simpa only [f₂, erase₂] using boundedCoordinateLaurentStep_differentiableOn 2 hf (ht 2).1 (ht 2).2.1 (ht 2).2.2 k
  have hD₁ (k j : ℤ) : DifferentiableOn ℂ (f₁ k j) (boundedAnnularCoordinates {0} l R) := by
    simpa only [f₁, erase₁] using boundedCoordinateLaurentStep_differentiableOn 1 (hD₂ k) (ht 1).1 (ht 1).2.1 (ht 1).2.2 j
  have hzErased (J : Finset (Fin 3)) : z ∈ boundedAnnularCoordinates J l R := fun i _ => hz i (Finset.mem_univ i)
  have hInner (k j : ℤ) :
      HasSum (fun i : ℤ => F ⟨i, j, k⟩) ((z 1 ^ j * z 2 ^ k) • f₁ k j z) := by
    have h := (boundedCoordinateLaurentStep_hasSum 0 (hD₁ k j) (ht 0).1 (ht 0).2.1 (ht 0).2.2 (hzErased _) (hz 0 (Finset.mem_univ _)) (hz₀ 0)).const_smul
      (z 1 ^ j * z 2 ^ k)
    change HasSum (fun i : ℤ => (z 1 ^ j * z 2 ^ k) •
      (z 0 ^ i • toricCoordinateLaurentStep 0 (t 0) i (f₁ k j) z)) _ at h
    have hTerm (i : ℤ) : (z 1 ^ j * z 2 ^ k) •
        (z 0 ^ i • toricCoordinateLaurentStep 0 (t 0) i (f₁ k j) z) = F ⟨i, j, k⟩ := by
      have hA : toricCoordinateLaurentStep 0 (t 0) i (f₁ k j) z = toricLaurentCoefficientAtRadii f t ⟨i, j, k⟩ := by
        unfold f₁ f₂
        exact toricLaurentCoefficientAtRadii_anypoint f t (fun i => (ht i).1.le) ⟨i, j, k⟩ z
      rw [hA, smul_smul]
      unfold F toricLaurentMonomial
      rw [show (z 1 ^ j * z 2 ^ k) * z 0 ^ i = z 0 ^ i * z 1 ^ j * z 2 ^ k by ring]
    simpa only [hTerm] using h
  have hFiber (k : ℤ) :
      HasSum (fun p : ℤ × ℤ => F ⟨p.2, p.1, k⟩) (z 2 ^ k • f₂ k z) := by
    have hS : Summable (fun p : ℤ × ℤ => F ⟨p.2, p.1, k⟩) :=
      hProd.summable.comp_injective (i := fun p : ℤ × ℤ => (k, p))
        (fun _ _ h => congrArg Prod.snd h)
    have hP := hS.hasSum.prod_fiberwise (hInner k)
    have hM := (boundedCoordinateLaurentStep_hasSum 1 (hD₂ k) (ht 1).1 (ht 1).2.1 (ht 1).2.2 (hzErased _) (hz 1 (Finset.mem_univ _)) (hz₀ 1)).const_smul
      (z 2 ^ k)
    have hM' : HasSum (fun j => (z 1 ^ j * z 2 ^ k) • f₁ k j z) (z 2 ^ k • f₂ k z) := by
      simpa only [Pi.smul_apply, smul_smul, mul_comm (z 2 ^ k), f₁] using hM
    exact (hP.unique hM') ▸ hS.hasSum
  have hOuter := boundedCoordinateLaurentStep_hasSum 2 hf (ht 2).1 (ht 2).2.1 (ht 2).2.2 (hzErased _) (hz 2 (Finset.mem_univ _)) (hz₀ 2)
  have hEq : (∑' m, F m) = f z := (hProd.prod_fiberwise hFiber).unique hOuter
  exact hEq ▸ hF.hasSum


end

end Uniruledness.AbelianCover
