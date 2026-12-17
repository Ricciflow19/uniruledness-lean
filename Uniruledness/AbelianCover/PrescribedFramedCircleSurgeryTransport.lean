import Uniruledness.AbelianCover.FramedCircleAnnulusRelation
import Uniruledness.AbelianCover.OpenSubsetLocalDiffeomorph

/-! An aligned framed tube transports a specified circle surgery
and its radial cutoff, preserving the cap pointwise. -/

namespace Uniruledness.AbelianCover

open Function Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev Euc (d : ℕ) := EuclideanSpace ℝ (Fin d)
private abbrev J (n : ℕ) := 𝓘(ℝ, Euc (n + 2))
private abbrev Sphere (n : ℕ) := sphere (0 : Euc (n + 1)) 1

variable {M N : Type} [TopologicalSpace M] [TopologicalSpace N] [CompactSpace N] [T2Space N]
  {n : ℕ} [ChartedSpace (Euc (n + 2)) M] [ChartedSpace (Euc (n + 2)) N]
  [IsManifold (J n) ∞ M] [IsManifold (J n) ∞ N]

set_option maxHeartbeats 13600000 in
/-- Starting from an existing circle surgery, transplant its cutoff
and both attaching maps using a diffeomorphism aligning the framed
tubes on the prescribed closed disk. -/
theorem exists_prescribed_framedCircleSurgery_transport
    (A : FramedInteriorCircleTube (J n) M (n + 1))
    (B : FramedInteriorCircleTube (J n) N (n + 1))
    (F : M ≃ₘ^∞⟮J n, J n⟯ N) (q : Sphere n)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hbB : b < B.radius)
    (ρ : M → ℝ) (hρ : Continuous ρ)
    (hRadius : ∀ p v, ‖v‖ ≤ b → ρ (A.tube (p, v)) = ‖v‖)
    (hBelow : ρ ⁻¹' Iio b = A.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b))
    (hAlign : ∀ p v, ‖v‖ ≤ b → F (A.tube (p, v)) = B.tube (p, v)) :
    let U₀ : Opens M := ⟨{x | a < ρ x}, isOpen_lt continuous_const hρ⟩
    let σ := ρ ∘ F.symm
    let hσ := hρ.comp F.symm.contMDiff.continuous
    let U₁ : Opens N := ⟨{x | a < σ x}, isOpen_lt continuous_const hσ⟩
    let K := circleSurgeryCap n b
    letI := circleSurgeryCapEuclideanChartedSpace n b
    letI := circleSurgeryCap_isManifold n b
    ∀ (e₀ : OpenPartialHomeomorph U₀ K)
      (he₀ : ContMDiffOn (J n) (J n) ∞ e₀ e₀.source)
      (hei₀ : ContMDiffOn (J n) (J n) ∞ e₀.symm e₀.target),
      (∀ x y, x ∈ e₀.source ∧ e₀ x = y ↔ FramedCircleAnnulusRel A a b x.val y.val) →
      ∃ (e₁ : OpenPartialHomeomorph U₁ K)
        (he₁ : ContMDiffOn (J n) (J n) ∞ e₁ e₁.source)
        (hei₁ : ContMDiffOn (J n) (J n) ∞ e₁.symm e₁.target),
        letI := openOverlapChartedSpace (E := Euc (n + 2)) e₀
        letI := openOverlapGlue_isManifold e₀ he₀ hei₀
        letI := openOverlapChartedSpace (E := Euc (n + 2)) e₁
        letI := openOverlapGlue_isManifold e₁ he₁ hei₁
        e₁.source = {x | σ x.val < b} ∧ e₁.target = {y | a < ‖y.val.1‖} ∧
        (∀ x y, x ∈ e₁.source ∧ e₁ x = y ↔ FramedCircleAnnulusRel B a b x.val y.val) ∧
        CompactSpace (OpenOverlapGlue e₁) ∧ T2Space (OpenOverlapGlue e₁) ∧
        ∃ D : OpenOverlapGlue e₀ ≃ₘ^∞⟮J n, J n⟯ OpenOverlapGlue e₁,
          (∀ x, ∃ y : U₁, y.val = F x.val ∧ D (openOverlapGlueInl e₀ x) = openOverlapGlueInl e₁ y) ∧
          ∀ y, D (openOverlapGlueInr e₀ y) = openOverlapGlueInr e₁ y := by
  intro U₀ σ hσ U₁ K
  let := circleSurgeryCapEuclideanChartedSpace n b
  let := circleSurgeryCap_isManifold n b
  intro e₀ he₀ hei₀ hGraph
  have hR (p : Circle) (v : Euc (n + 1)) (hv : ‖v‖ ≤ b) : σ (B.tube (p, v)) = ‖v‖ := by
    change ρ (F.symm (B.tube (p, v))) = ‖v‖
    rw [← hAlign p v hv, F.symm_apply_apply]
    exact hRadius p v hv
  have hB : σ ⁻¹' Iio b = B.tube '' (univ ×ˢ ball (0 : Euc (n + 1)) b) := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz, hZ⟩ := hBelow ▸ (show F.symm x ∈ ρ ⁻¹' Iio b from hx)
      have hNorm : ‖z.2‖ < b := mem_ball_zero_iff.mp hz.2
      refine ⟨z, hz, ?_⟩
      rw [← hAlign z.1 z.2 hNorm.le, hZ, F.apply_symm_apply]
    · rintro ⟨z, hz, rfl⟩
      have hNorm : ‖z.2‖ < b := mem_ball_zero_iff.mp hz.2
      change σ (B.tube z) < b
      rw [hR z.1 z.2 hNorm.le]
      exact hNorm
  obtain ⟨e₁, hES₁, hET₁, hSwap, _, hPolar, he₁, hei₁, hC, hT, _⟩ :=
    exists_framedCircleSurgery_of_prescribed_cutoff B q ha hab hbB σ hσ hR hB
  let D₀ := diffeomorphRestrictOpens F U₀ U₁ (fun x => by
    change a < ρ (F.symm (F x)) ↔ a < ρ x
    rw [F.symm_apply_apply])
  have hGraph' := framedCircleSurgery_overlap_iff_annulusRel B ha hbB σ hσ hR e₁ hES₁ hSwap hPolar
  have hRel (x : U₀) (y : K) :
      FramedCircleAnnulusRel A a b x.val y.val ↔ FramedCircleAnnulusRel B a b (D₀ x).val y.val := by
    have hCoord {r : ℝ} {p : Circle} {v : Sphere n} (hr : r ∈ Ioo a b) :
        x.val = A.tube (p, r • v.val) ↔ (D₀ x).val = B.tube (p, r • v.val) := by
      have hNorm : ‖r • v.val‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (ha.trans hr.1),
          mem_sphere_zero_iff_norm.mp v.property, mul_one]
      change x.val = A.tube (p, r • v.val) ↔ F x.val = B.tube (p, r • v.val)
      rw [← hAlign p _ (hNorm.trans_le hr.2.le)]
      exact F.injective.eq_iff.symm
    constructor
    · rintro ⟨r, p, v, hr, hx, hy⟩
      exact ⟨r, p, v, hr, (hCoord hr).mp hx, hy⟩
    · rintro ⟨r, p, v, hr, hx, hy⟩
      exact ⟨r, p, v, hr, (hCoord hr).mpr hx, hy⟩
  have hEq (x : U₀) (y : K) :
      x ∈ e₀.source ∧ e₀ x = y ↔ D₀ x ∈ e₁.source ∧ e₁ (D₀ x) = y :=
    (hGraph x y).trans ((hRel x y).trans (hGraph' (D₀ x) y).symm)
  have hES (x : U₀) : D₀ x ∈ e₁.source ↔ x ∈ e₀.source :=
    ⟨fun hx => ((hEq x _).mpr ⟨hx, rfl⟩).1, fun hx => ((hEq x _).mp ⟨hx, rfl⟩).1⟩
  have hMatch (x : U₀) (hx : x ∈ e₀.source) : e₁ (D₀ x) = e₀ x :=
    ((hEq x _).mp ⟨hx, rfl⟩).2
  obtain ⟨D, hLeft, hRight⟩ := exists_openOverlapGlue_diffeomorph_of_piece_diffeomorphs e₀ e₁
    he₀ hei₀ he₁ hei₁ D₀ (Diffeomorph.refl (J n) K ∞) hES hMatch
  exact ⟨e₁, he₁, hei₁, hES₁, hET₁, hGraph', hC, hT, D, fun x => ⟨D₀ x, rfl, hLeft x⟩, hRight⟩

end

end Uniruledness.AbelianCover
