import Uniruledness.AbelianCover.CompactAmbientTransversality
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Reparametrize a smooth level isotopy to be stationary
before and after a prescribed height interval. -/

namespace Uniruledness.AbelianCover

open Function Set Topology
open scoped ContDiff Manifold

noncomputable section

variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace F M]

private abbrev Model (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D] := 𝓘(ℝ, D)
private abbrev R := Model ℝ

/-- A smooth product isotopy defined on an open interval
containing zero and one can be reparametrized over the full
height line. Its initial map is used below the prescribed
lower height and its terminal map above the upper height. -/
theorem exists_stationary_product_isotopy
    (S : OpenPartialHomeomorph (M × ℝ) (M × ℝ))
    (hS : ContMDiffOn ((Model F).prod R) ((Model F).prod R) ∞ S S.source)
    (hSi : ContMDiffOn ((Model F).prod R) ((Model F).prod R) ∞ S.symm S.target)
    (hTime : ∀ z ∈ S.source, (S z).2 = z.2)
    (hSrc : (univ : Set M) ×ˢ Icc (0 : ℝ) 1 ⊆ S.source)
    (hTgt : (univ : Set M) ×ˢ Icc (0 : ℝ) 1 ⊆ S.target)
    {a b : ℝ} (hab : a < b) :
    ∃ H : OpenPartialHomeomorph (M × ℝ) (M × ℝ),
      H.source = univ ∧ H.target = univ ∧
      ContMDiff ((Model F).prod R) ((Model F).prod R) ∞ H ∧
      ContMDiff ((Model F).prod R) ((Model F).prod R) ∞ H.symm ∧
      (∀ z, (H z).2 = z.2) ∧
      (∀ (x : M) (t : ℝ), t ≤ a → H (x, t) = ((S (x, 0)).1, t)) ∧
      ∀ (x : M) (t : ℝ), b ≤ t → H (x, t) = ((S (x, 1)).1, t) := by
  let θ (t : ℝ) := Real.smoothTransition ((t - a) / (b - a))
  have hθ : ContMDiff R R ∞ θ :=
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const (b - a))).contMDiff
  have hRange (t : ℝ) : θ t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hθ₀ (t : ℝ) (ht : t ≤ a) : θ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (sub_pos.mpr hab).le)
  have hθ₁ (t : ℝ) (ht : b ≤ t) : θ t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ (sub_pos.mpr hab)).mpr (by linarith))
  obtain ⟨H, hSrcH, hTgtH, hH, hHi, hEq⟩ :=
    exists_time_preserving_pullback_of_parameter_family S hS hSi hTime θ hθ (I := univ)
      isOpen_univ (fun x t _ => hSrc ⟨mem_univ x, hRange t⟩)
      (fun x t _ => hTgt ⟨mem_univ x, hRange t⟩)
  have hHS : H.source = univ := hSrcH.trans univ_prod_univ
  have hHT : H.target = univ := hTgtH.trans univ_prod_univ
  have hAll (z : M × ℝ) : H z = ((S (z.1, θ z.2)).1, z.2) :=
    hEq z (hHS.symm ▸ mem_univ z)
  refine ⟨H, hHS, hHT, contMDiffOn_univ.mp (hHS ▸ hH), contMDiffOn_univ.mp (hHT ▸ hHi), ?_, ?_, ?_⟩
  · intro z
    have h := congrArg (Prod.snd : M × ℝ → ℝ) (hAll z)
    exact h
  · intro x t ht
    exact (hAll (x, t)).trans (by rw [hθ₀ t ht])
  · intro x t ht
    exact (hAll (x, t)).trans (by rw [hθ₁ t ht])

end

end Uniruledness.AbelianCover
