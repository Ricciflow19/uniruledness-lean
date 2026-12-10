import Mathlib.LinearAlgebra.Isomorphisms
import Uniruledness.AbelianCover.DiagonalResidueSequence
import Uniruledness.AbelianCover.EquationLogCotangentGenerators

/-!
# Residues of logarithmic forms given by affine equations
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

universe u

noncomputable section

variable (K A L : Type u) [CommRing K] [CommRing A] [IsDomain A] [Field L]
variable [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (s : ι → A)

/-- The presentation by a regular form and one coefficient per logarithmic generator. -/
def equationLogCotangentPresentation :
    Ω[A⁄K] × (ι → A) →ₗ[A] equationLogCotangent K A L s :=
  (equationLogCotangentRegular K A L s).coprod
    (∑ i, (LinearMap.proj i).smulRight (equationLogCotangentGenerator K A L s i))

theorem equationLogCotangentPresentation_apply (x : Ω[A⁄K]) (c : ι → A) :
    equationLogCotangentPresentation K A L s (x, c) =
      equationLogCotangentRegular K A L s x + ∑ i, c i • equationLogCotangentGenerator K A L s i := by
  simp [equationLogCotangentPresentation, LinearMap.coprod_apply, LinearMap.sum_apply]

@[simp]
theorem equationLogCotangentPresentation_regular (x : Ω[A⁄K]) :
    equationLogCotangentPresentation K A L s (x, 0) = equationLogCotangentRegular K A L s x := by
  rw [equationLogCotangentPresentation_apply]
  simp

@[simp]
theorem equationLogCotangentPresentation_generator (i : ι) :
    equationLogCotangentPresentation K A L s (0, Pi.single i 1) =
      equationLogCotangentGenerator K A L s i := by
  rw [equationLogCotangentPresentation_apply, map_zero, zero_add, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

set_option backward.isDefEq.respectTransparency false in
theorem equationLogCotangentPresentation_surjective :
    Function.Surjective (equationLogCotangentPresentation K A L s) := by
  let M := equationLogCotangent K A L s
  let P := equationLogCotangentPresentation K A L s
  let W := P.range.map M.subtype
  have hRegular : (KaehlerDifferential.map K K A L).range ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact ⟨equationLogCotangentRegular K A L s x, ⟨(x, 0), equationLogCotangentPresentation_regular K A L s x⟩, rfl⟩
  have hLog : Submodule.span A (Set.range (fun i => equationDLog K A L (s i))) ≤ W := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨equationLogCotangentGenerator K A L s i,
      ⟨(0, Pi.single i 1), equationLogCotangentPresentation_generator K A L s i⟩, rfl⟩
  intro x
  obtain ⟨y, ⟨v, hv⟩, hxy⟩ := sup_le hRegular hLog x.property
  exact ⟨v, hv.trans (Subtype.ext hxy)⟩

/-- Relations among regular and logarithmic generators give zero
residue exactly when each coefficient is divisible by its equation. -/
def EquationLogCoefficientCriterion : Prop :=
  ∀ (x : Ω[A⁄K]) (c : ι → A),
    KaehlerDifferential.map K K A L x + ∑ i, c i • equationDLog K A L (s i) = 0 →
      ∀ i, s i ∣ c i

private theorem equationLogCotangentPresentation_ker_le
    (h : EquationLogCoefficientCriterion K A L s) :
    (equationLogCotangentPresentation K A L s).ker ≤
      ((diagonalResidueMap s).comp (LinearMap.snd A Ω[A⁄K] (ι → A))).ker := by
  rintro ⟨x, c⟩ hc
  rw [LinearMap.mem_ker, LinearMap.comp_apply]
  have hr := congrArg Subtype.val (LinearMap.mem_ker.mp hc)
  rw [equationLogCotangentPresentation_apply] at hr
  change (equationLogCotangent K A L s).subtype
    (equationLogCotangentRegular K A L s x + ∑ i, c i • equationLogCotangentGenerator K A L s i) = 0 at hr
  simp only [map_add, map_sum, map_smul] at hr
  funext i
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton.mpr (h x c hr i))

/-- Take the coefficient of each logarithmic generator modulo its branch equation. -/
def equationLogCotangentResidue (h : EquationLogCoefficientCriterion K A L s) :
    equationLogCotangent K A L s →ₗ[A] (∀ i, A ⧸ Ideal.span {s i}) :=
  LinearMap.liftOfSurjective (equationLogCotangentPresentation_surjective K A L s)
    ⟨(diagonalResidueMap s).comp (LinearMap.snd A Ω[A⁄K] (ι → A)),
      equationLogCotangentPresentation_ker_le K A L s h⟩

@[simp]
theorem equationLogCotangentResidue_presentation (h : EquationLogCoefficientCriterion K A L s)
    (x : Ω[A⁄K]) (c : ι → A) :
    equationLogCotangentResidue K A L s h (equationLogCotangentPresentation K A L s (x, c)) =
      diagonalResidueMap s c :=
  LinearMap.equivOfSurjective_apply _ _

@[simp]
theorem equationLogCotangentResidue_regular (h : EquationLogCoefficientCriterion K A L s) (x : Ω[A⁄K]) :
    equationLogCotangentResidue K A L s h (equationLogCotangentRegular K A L s x) = 0 := by
  simpa using equationLogCotangentResidue_presentation K A L s h x (0 : ι → A)

@[simp]
theorem equationLogCotangentResidue_generator (h : EquationLogCoefficientCriterion K A L s) (i : ι) :
    equationLogCotangentResidue K A L s h (equationLogCotangentGenerator K A L s i) =
      diagonalResidueMap s (Pi.single i 1) := by
  simpa only [equationLogCotangentPresentation_generator] using
    equationLogCotangentResidue_presentation K A L s h 0 (Pi.single i 1)

theorem equationLogCotangentResidue_surjective (h : EquationLogCoefficientCriterion K A L s) :
    Function.Surjective (equationLogCotangentResidue K A L s h) := by
  intro y
  obtain ⟨c, hc⟩ := diagonalResidueMap_surjective s y
  exact ⟨equationLogCotangentPresentation K A L s (0, c),
    (equationLogCotangentResidue_presentation K A L s h 0 c).trans hc⟩

set_option maxHeartbeats 3600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The regular differentials are exactly the logarithmic forms with zero residue. -/
theorem equationLogCotangentResidue_exact (h : EquationLogCoefficientCriterion K A L s)
    (hs : ∀ i, s i ≠ 0) :
    Function.Exact (equationLogCotangentRegular K A L s) (equationLogCotangentResidue K A L s h) := by
  intro y
  constructor
  · obtain ⟨⟨x, c⟩, rfl⟩ := equationLogCotangentPresentation_surjective K A L s y
    intro hc
    rw [equationLogCotangentResidue_presentation] at hc
    obtain ⟨d, hd⟩ := (diagonalResidue_exact s c).mp hc
    refine ⟨x + ∑ i, d i • D K A (s i), ?_⟩
    rw [equationLogCotangentPresentation_apply, map_add, map_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    apply Subtype.ext
    have hi : s i * d i = c i := congrFun hd i
    have hsi : algebraMap A L (s i) ≠ 0 := by
      simpa only [map_zero] using (IsFractionRing.injective A L).ne (hs i)
    change KaehlerDifferential.map K K A L (d i • D K A (s i)) =
      c i • equationDLog K A L (s i)
    rw [map_smul, map_D, ← hi, mul_comm (s i), ← smul_smul]
    congr 1
    rw [← IsScalarTower.algebraMap_smul L, equationDLog, smul_smul, mul_inv_cancel₀ hsi, one_smul]
  · rintro ⟨x, rfl⟩
    exact equationLogCotangentResidue_regular K A L s h x

end

end Uniruledness.AbelianCover
