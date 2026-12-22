import Uniruledness.AbelianCover.FramedCircleTubeCutoffRetainedTransfer
import Uniruledness.AbelianCover.CircleSurgeryWithPrescribedCutoff

/-! The overlap graph of circle surgery in its two framed annular
coordinate systems. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

variable {M : Type} [TopologicalSpace M] {n : ℕ}
  [ChartedSpace (Euc (n + 2)) M]

/-- A lower exterior point and a cap point are related when they use
the same radial and sphere parameters in the surgery overlap. -/
def FramedCircleAnnulusRel
    (A : FramedInteriorCircleTube (J (Euc (n + 2))) M (n + 1))
    (a b : ℝ) (x : M) (y : ℂ × Sphere n) : Prop :=
  ∃ r : ℝ, ∃ p : Circle, ∃ q : Sphere n,
    r ∈ Ioo a b ∧ x = A.tube (p, r • q.val) ∧ y = (r • p.val, q)

set_option maxHeartbeats 5000000 in
/-- An open annulus attachment with the radial surgery formula has
the exact framed annulus graph in both directions. -/
theorem framedCircleSurgery_overlap_iff_annulusRel
    (A : FramedInteriorCircleTube (J (Euc (n + 2))) M (n + 1))
    {a b : ℝ} (ha : 0 < a) (hb : b < A.radius) (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (A.tube (p, v)) = ‖v‖)
    (e : OpenPartialHomeomorph (⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩ : Opens M)
      (circleSurgeryCap n b))
    (hES : e.source = {x | ρ x.val < b})
    (hSwap : ∀ x ∈ e.source, let z := A.tube.symm x.val;
      (e x).val.1 = ρ x.val • z.1.val ∧ (e x).val.2.val = (ρ x.val)⁻¹ • z.2)
    (hPolar : ∀ x ∈ e.source, ∃ r : ℝ, ∃ p : Circle, ∃ q : Sphere n,
        r ∈ Ioo a b ∧ x.val = A.tube (p, r • q.val) ∧ (e x).val = (r • p.val, q))
    (x : (⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩ : Opens M)) (y : circleSurgeryCap n b) :
    x ∈ e.source ∧ e x = y ↔ FramedCircleAnnulusRel A a b x.val y.val := by
  constructor
  · rintro ⟨hx, rfl⟩
    exact hPolar x hx
  · rintro ⟨r, p, q, hr, hX, hY⟩
    have hrPos : 0 < r := ha.trans hr.1
    have hNorm : ‖r • q.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hrPos, mem_sphere_zero_iff_norm.mp q.property, mul_one]
    have hS : (p, r • q.val) ∈ A.tube.source := by
      rw [A.tube_source]
      exact ⟨mem_univ _, mem_ball_zero_iff.mpr (hNorm.trans_lt (hr.2.trans hb))⟩
    have hR : ρ x.val = r := by
      rw [hX, hRadius p _ (hNorm.trans_le hr.2.le), hNorm]
    have hx : x ∈ e.source := by
      rw [hES]
      change ρ x.val < b
      rw [hR]
      exact hr.2
    have he := hSwap x hx
    rw [hR, hX, A.tube.left_inv hS] at he
    refine ⟨hx, Subtype.ext (hY.symm ▸ ?_)⟩
    refine Prod.ext he.1 (Subtype.ext ?_)
    rw [he.2, smul_smul, inv_mul_cancel₀ hrPos.ne', one_smul]

/-- A transfer which fixes the original framed coordinates also
fixes the framed annulus graph on every retained point. -/
theorem framedCircleAnnulusRel_transfer
    (A : FramedInteriorCircleTube (J (Euc (n + 2))) M (n + 1))
    {W : Type} [TopologicalSpace W] [ChartedSpace (Euc (n + 2)) W]
    (B : FramedInteriorCircleTube (J (Euc (n + 2))) W (n + 1))
    (U : Opens M) (f : U → W) (hf : Injective f)
    (hTube : ∀ z ∈ A.tube.source, ∃ x : U, x.val = A.tube z ∧ B.tube z = f x)
    {a b : ℝ} (ha : 0 < a) (hb : b < A.radius) (x : U) (y : ℂ × Sphere n) :
    FramedCircleAnnulusRel B a b (f x) y ↔ FramedCircleAnnulusRel A a b x.val y := by
  have hCoord {r : ℝ} (p : Circle) (q : Sphere n) (hr : r ∈ Ioo a b) :
      f x = B.tube (p, r • q.val) ↔ x.val = A.tube (p, r • q.val) := by
    have hNorm : ‖r • q.val‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1),
        mem_sphere_zero_iff_norm.mp q.property, mul_one]
    have hS : (p, r • q.val) ∈ A.tube.source := by
      rw [A.tube_source]
      exact ⟨mem_univ _, mem_ball_zero_iff.mpr (hNorm.trans_lt (hr.2.trans hb))⟩
    obtain ⟨z, hZ, hF⟩ := hTube _ hS
    rw [hF, ← hZ]
    exact ⟨fun h => congrArg Subtype.val (hf h), fun h => congrArg f (Subtype.ext h)⟩
  constructor
  · rintro ⟨r, p, q, hr, hx, hy⟩
    exact ⟨r, p, q, hr, (hCoord p q hr).mp hx, hy⟩
  · rintro ⟨r, p, q, hr, hx, hy⟩
    exact ⟨r, p, q, hr, (hCoord p q hr).mpr hx, hy⟩

end

end Uniruledness.AbelianCover
