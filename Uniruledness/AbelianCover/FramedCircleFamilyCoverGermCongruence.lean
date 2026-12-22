import Uniruledness.AbelianCover.FramedCircleFamilySurgeryCover

/-! A surgery cover depends only on the framed coordinates in the
disk containing its annulus, and on the actual retained open set. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))

variable {M Y ι : Type} [Finite ι] [TopologicalSpace M] [TopologicalSpace Y]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) Y]

/-- Different outer tube extensions and radial cutoff functions with
the same smaller framed disks define the same exact surgery cover. -/
theorem FramedCircleFamilySurgeryCover.exists_of_same_framed_disks
    {A B : ι → FramedInteriorCircleTube (J n) M (n + 1)}
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    {ρ σ : ι → M → ℝ} {hρ : ∀ i, Continuous (ρ i)} {hσ : ∀ i, Continuous (σ i)}
    (S : FramedCircleFamilySurgeryCover A a b (circleFamilySurgeryExterior a hρ) Y)
    (hCoords : ∀ i p v, ‖v‖ ≤ b → (B i).tube (p, v) = (A i).tube (p, v))
    (hRadiusA : ∀ i p v, ‖v‖ ≤ b → ρ i ((A i).tube (p, v)) = ‖v‖)
    (hRadiusB : ∀ i p v, ‖v‖ ≤ b → σ i ((B i).tube (p, v)) = ‖v‖)
    (hBelowA : ∀ i, ρ i ⁻¹' Iio b = (A i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hBelowB : ∀ i, σ i ⁻¹' Iio b = (B i).tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b)) :
    ∃ T : FramedCircleFamilySurgeryCover B a b (circleFamilySurgeryExterior a hσ) Y,
      ∀ i y, T.cap i y = S.cap i y := by
  have hClosedA (i : ι) := framedCircleCutoff_closedSublevel (A i) hab (ρ i) (hRadiusA i) (hBelowA i)
  have hClosedB (i : ι) := framedCircleCutoff_closedSublevel (B i) hab (σ i) (hRadiusB i) (hBelowB i)
  have hDisc (i : ι) :
      (B i).tube '' (univ ×ˢ closedBall (0 : Euc (n + 1)) a) =
        (A i).tube '' (univ ×ˢ closedBall (0 : Euc (n + 1)) a) := by
    apply image_congr
    intro z hz
    exact hCoords i z.1 z.2 ((mem_closedBall_zero_iff.mp hz.2).trans hab.le)
  have hU : circleFamilySurgeryExterior a hσ = circleFamilySurgeryExterior a hρ := by
    ext x
    change (∀ i, a < σ i x) ↔ ∀ i, a < ρ i x
    apply forall_congr'
    intro i
    rw [← not_le, ← not_le]
    change x ∉ {z | σ i z ≤ a} ↔ x ∉ {z | ρ i z ≤ a}
    rw [hClosedB, hClosedA, hDisc]
  rw [hU]
  refine ⟨{
      exterior := S.exterior
      cap := S.cap
      exterior_injective := S.exterior_injective
      cap_injective := S.cap_injective
      exterior_local := S.exterior_local
      cap_local := S.cap_local
      overlap := ?_
      disjoint_caps := S.disjoint_caps
      cover := S.cover }, fun _ _ => rfl⟩
  intro i x y
  rw [S.overlap]
  have h (r : ℝ) (p : Circle) (q : sphere (0 : Euc (n + 1)) 1) (hr : r ∈ Ioo a b) :
      (B i).tube (p, r • q.val) = (A i).tube (p, r • q.val) := by
    apply hCoords
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1),
      mem_sphere_zero_iff_norm.mp q.property, mul_one]
    exact hr.2.le
  constructor
  · rintro ⟨r, p, q, hr, hx, hy⟩
    exact ⟨r, p, q, hr, hx.trans (h r p q hr).symm, hy⟩
  · rintro ⟨r, p, q, hr, hx, hy⟩
    exact ⟨r, p, q, hr, hx.trans (h r p q hr), hy⟩

end

end Uniruledness.AbelianCover
