import Uniruledness.AbelianCover.LogarithmicPolarHomeomorph
import Uniruledness.AbelianCover.ProperCylindricalEndHeight

/-! A punctured Euclidean ball is a cylinder over the unit
sphere, with the puncture at infinite positive time. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {d : ℕ} [Fact (Module.finrank ℝ E = d + 1)]

private abbrev Sphere := sphere (0 : E) 1
private abbrev R := 𝓘(ℝ, ℝ)
private abbrev Pos : Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩

/-- The punctured open ball as an open subset of the ambient
inner product space. -/
def puncturedBallOpen (r : ℝ) : Opens E :=
  ⟨ball 0 r ∩ {0}ᶜ, isOpen_ball.inter isOpen_compl_singleton⟩

/-- Logarithmic polar coordinates with radius decreasing
exponentially as the cylinder time increases. -/
def puncturedBallCylindricalDiffeomorph (p₀ : Sphere (E := E)) (r : ℝ) (hr : 0 < r) :
    (Sphere (E := E) × Pos) ≃ₘ^∞⟮(𝓡 d).prod R, 𝓘(ℝ, E)⟯ (puncturedBallOpen (E := E) r) := by
  let O : Opens E := puncturedBallOpen r
  let D := logarithmicPolarHomeomorph p₀
  let q (p : Sphere (E := E) × Pos) : ℝ × Sphere (E := E) := (Real.log r - p.2.val, p.1)
  let F (p : Sphere (E := E) × Pos) := D (q p)
  have hNorm (p : Sphere (E := E) × Pos) : ‖F p‖ = r * Real.exp (-p.2.val) := by
    change ‖D (Real.log r - p.2.val, p.1)‖ = _
    rw [norm_logarithmicPolarHomeomorph, sub_eq_add_neg, Real.exp_add, Real.exp_log hr]
  have hF (p : Sphere (E := E) × Pos) : F p ∈ O := by
    refine ⟨mem_ball_zero_iff.mpr ?_, D.map_source (mem_univ _)⟩
    rw [hNorm]
    exact mul_lt_of_lt_one_right hr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos p.2.property))
  have hIn (x : O) : x.val ∈ D.target := x.property.2
  let u (x : O) : Pos :=
    ⟨Real.log r - (D.symm x.val).1, by
      change 0 < Real.log r - Real.log ‖x.val‖
      exact sub_pos.mpr (Real.log_lt_log (norm_pos_iff.mpr (hIn x)) (mem_ball_zero_iff.mp x.property.1))⟩
  let G (x : O) : Sphere (E := E) × Pos := ((D.symm x.val).2, u x)
  refine
    { toFun := fun p => ⟨F p, hF p⟩
      invFun := G
      left_inv := ?_
      right_inv := ?_
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_ }
  · intro p
    have he := D.left_inv (mem_univ (q p))
    apply Prod.ext
    · exact congrArg Prod.snd he
    · apply Subtype.ext
      change Real.log r - (D.symm (D (q p))).1 = p.2.val
      rw [he]
      simp [q]
  · intro x
    apply Subtype.ext
    have hq : q (G x) = D.symm x.val := by
      apply Prod.ext
      · change Real.log r - (Real.log r - (D.symm x.val).1) = _
        ring
      · rfl
    change D (q (G x)) = x.val
    rw [hq, D.right_inv (hIn x)]
  · apply (ContMDiff.subtypeVal_comp_iff O _).mp
    have ht : ContMDiff ((𝓡 d).prod R) R ∞ (fun p : Sphere (E := E) × Pos => Real.log r - p.2.val) :=
      contMDiff_const.sub (contMDiff_subtype_val.comp contMDiff_snd)
    have hq : ContMDiff ((𝓡 d).prod R) (R.prod (𝓡 d)) ∞ q := ht.prodMk contMDiff_fst
    exact (logarithmicPolarHomeomorph_contMDiff p₀).comp hq
  · have hD : ContMDiff 𝓘(ℝ, E) (R.prod (𝓡 d)) ∞ (fun x : O => D.symm x.val) :=
      (logarithmicPolarHomeomorph_symm_contMDiffOn p₀).comp_contMDiff contMDiff_subtype_val hIn
    have hu : ContMDiff 𝓘(ℝ, E) R ∞ u :=
      (ContMDiff.subtypeVal_comp_iff Pos u).mp (contMDiff_const.sub (contMDiff_fst.comp hD))
    exact (contMDiff_snd.comp hD).prodMk hu

/-- Time determines the Euclidean radius in the cylindrical chart. -/
theorem norm_puncturedBallCylindricalDiffeomorph (p₀ : Sphere (E := E)) (r : ℝ) (hr : 0 < r)
    (p : Sphere (E := E) × Pos) :
    ‖(puncturedBallCylindricalDiffeomorph (d := d) p₀ r hr p).val‖ = r * Real.exp (-p.2.val) := by
  change ‖logarithmicPolarHomeomorph p₀ (Real.log r - p.2.val, p.1)‖ = _
  rw [norm_logarithmicPolarHomeomorph p₀ (Real.log r - p.2.val) p.1, sub_eq_add_neg, Real.exp_add, Real.exp_log hr]

end

end Uniruledness.AbelianCover
