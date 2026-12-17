import Uniruledness.AbelianCover.QuadraticMorseSurgery

/-! Model level coordinates and their inverses as maps on open subsets of the ambient chart. -/

namespace Uniruledness.AbelianCover

open Function Metric Set TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private abbrev Sphere (F : Type*) [NormedAddCommGroup F] := sphere (0 : F) 1
private abbrev Model (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] := 𝓘(ℝ, F)

/-- Shift the height by the critical value without changing the points on a level. -/
def quadraticMorseShiftLevel (c a : ℝ) :
    {z : E × V // quadraticMorseFunction z = a} ≃ₜ {z : E × V // c + quadraticMorseFunction z = c + a} where
  toFun z := ⟨z.1, congrArg (c + ·) z.2⟩
  invFun z := ⟨z.1, add_left_cancel z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ V] in
@[simp]
theorem quadraticMorseShiftLevel_coe (c a : ℝ) (z : {z : E × V // quadraticMorseFunction z = a}) :
    (quadraticMorseShiftLevel c a z).1 = z.1 := rfl

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ V] in
@[simp]
theorem quadraticMorseShiftLevel_symm_coe (c a : ℝ)
    (z : {z : E × V // c + quadraticMorseFunction z = c + a}) :
    ((quadraticMorseShiftLevel c a).symm z).1 = z.1 := rfl

private def unitDirection {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F) (hv : v ≠ 0) :
    Sphere F := ⟨‖v‖⁻¹ • v, by
  have hNorm := norm_pos_iff.mpr hv
  rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNorm),
    inv_mul_cancel₀ hNorm.ne']⟩

/-- The lower angular coordinate extends smoothly wherever the first
component of the Morse chart is nonzero. -/
def quadraticMorseLowerDomain : Opens (E × V) :=
  ⟨{z | z.1 ≠ 0}, isOpen_compl_singleton.preimage continuous_fst⟩

/-- The upper angular coordinate extends smoothly wherever the second
component of the Morse chart is nonzero. -/
def quadraticMorseUpperDomain : Opens (E × V) :=
  ⟨{z | z.2 ≠ 0}, isOpen_compl_singleton.preimage continuous_snd⟩

/-- The inverse lower parametrization uses the first direction and the second vector. -/
def quadraticMorseLowerCoordinates (z : quadraticMorseLowerDomain (E := E) (V := V)) :
    Sphere E × V :=
  (unitDirection z.1.1 z.2, z.1.2)

/-- The inverse upper parametrization uses the first vector and the second direction. -/
def quadraticMorseUpperCoordinates (z : quadraticMorseUpperDomain (E := E) (V := V)) :
    E × Sphere V :=
  (z.1.1, unitDirection z.1.2 z.2)

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ V] in
theorem negativeQuadraticMorseLevel_mem_lowerDomain {t : ℝ} (ht : 0 < t)
    (z : {z : E × V // quadraticMorseFunction z = -t}) :
    z.1 ∈ quadraticMorseLowerDomain := by
  change z.1.1 ≠ 0
  intro hz
  have h := z.2
  simp only [quadraticMorseFunction, hz, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] at h
  linarith [sq_nonneg ‖z.1.2‖]

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ V] in
theorem positiveQuadraticMorseLevel_mem_upperDomain {t : ℝ} (ht : 0 < t)
    (z : {z : E × V // quadraticMorseFunction z = t}) :
    z.1 ∈ quadraticMorseUpperDomain := by
  change z.1.2 ≠ 0
  intro hz
  have h := z.2
  simp only [quadraticMorseFunction, hz, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0), zero_sub] at h
  linarith [sq_nonneg ‖z.1.1‖]

omit [InnerProductSpace ℝ V] in
theorem quadraticMorseLowerCoordinates_inverse {t : ℝ} (ht : 0 < t)
    (z : {z : E × V // quadraticMorseFunction z = -t}) :
    quadraticMorseLowerCoordinates ⟨z.1, negativeQuadraticMorseLevel_mem_lowerDomain ht z⟩ =
      (negativeQuadraticMorseLevel t ht).symm z := rfl

omit [InnerProductSpace ℝ E] in
theorem quadraticMorseUpperCoordinates_inverse {t : ℝ} (ht : 0 < t)
    (z : {z : E × V // quadraticMorseFunction z = t}) :
    quadraticMorseUpperCoordinates ⟨z.1, positiveQuadraticMorseLevel_mem_upperDomain ht z⟩ =
      (positiveQuadraticMorseLevel t ht).symm z := rfl

private theorem unitDirection_contMDiff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {n : ℕ} [Fact (Module.finrank ℝ F = n + 1)]
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {O : Opens G} (ψ : O → F) (hψ : ContMDiff (Model G) (Model F) ∞ ψ) (hN : ∀ z, ψ z ≠ 0) :
    ContMDiff (Model G) (𝓡 n) ∞ (fun z => unitDirection (ψ z) (hN z)) := by
  have hSm : ContMDiff (Model G) (Model F) ∞ (fun z => ‖ψ z‖⁻¹ • ψ z) := by
    intro z
    have hP := (contDiffAt_norm ℝ (hN z)).contMDiffAt.comp z (hψ z)
    exact (hP.inv₀ (norm_ne_zero_iff.mpr (hN z))).smul (hψ z)
  exact hSm.codRestrict_sphere (fun z => (unitDirection (ψ z) (hN z)).2)

theorem quadraticMorseLowerCoordinates_contMDiff [FiniteDimensional ℝ E]
    {m : ℕ} [Fact (Module.finrank ℝ E = m + 1)] :
    ContMDiff (Model (E × V)) ((𝓡 m).prod (Model V)) ∞
      (quadraticMorseLowerCoordinates (E := E) (V := V)) := by
  let O := quadraticMorseLowerDomain (E := E) (V := V)
  have hVal : ContMDiff (Model (E × V)) (Model (E × V)) ∞ (Subtype.val : O → E × V) :=
    contMDiff_subtype_val
  have hF := contDiff_fst.contMDiff.comp hVal
  have hS := contDiff_snd.contMDiff.comp hVal
  exact (unitDirection_contMDiff (n := m) _ hF (fun z : O => z.2)).prodMk hS

theorem quadraticMorseUpperCoordinates_contMDiff [FiniteDimensional ℝ V]
    {n : ℕ} [Fact (Module.finrank ℝ V = n + 1)] :
    ContMDiff (Model (E × V)) ((Model E).prod (𝓡 n)) ∞
      (quadraticMorseUpperCoordinates (E := E) (V := V)) := by
  let O := quadraticMorseUpperDomain (E := E) (V := V)
  have hVal : ContMDiff (Model (E × V)) (Model (E × V)) ∞ (Subtype.val : O → E × V) :=
    contMDiff_subtype_val
  have hF := contDiff_fst.contMDiff.comp hVal
  have hS := contDiff_snd.contMDiff.comp hVal
  exact hF.prodMk (unitDirection_contMDiff (n := n) _ hS (fun z : O => z.2))

end

end Uniruledness.AbelianCover
