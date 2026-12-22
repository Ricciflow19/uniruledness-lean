import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Uniruledness.AbelianCover.ClosedCoordinateTwoFormPowers

/-!
# The degree-two real de Rham quotient in holomorphic charts
-/

namespace Uniruledness.AbelianCover

open ContinuousAlternatingMap
open scoped ContDiff

noncomputable section

variable {M E I : Type*} [TopologicalSpace M]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]

private abbrev Form (n : ℕ) := E [⋀^Fin n]→L[ℝ] ℝ

/-- Smooth real form coefficients in charts with compatible pullbacks
on every overlap. -/
def smoothCompatibleChartForms (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E)
    (n : ℕ) : Submodule ℝ (I → E → Form (E := E) n) where
  carrier := {α | (∀ i, ContDiffOn ℝ ∞ (α i) (c i).target) ∧
    ∀ i j x, x ∈ ((c i).symm.trans (c j)).source →
      α i x = (α j (((c i).symm.trans (c j)) x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ)}
  zero_mem' := by
    refine ⟨fun _ => contDiffOn_const, fun i j x _ => ?_⟩
    exact (_root_.map_zero (compContinuousLinearMapₗ ((A i j x).restrictScalars ℝ))).symm
  add_mem' := by
    intro α β hα hβ
    refine ⟨fun i => (hα.1 i).add (hβ.1 i), ?_⟩
    intro i j x hx
    let L : Form (E := E) n →ₗ[ℝ] Form (E := E) n := compContinuousLinearMapₗ ((A i j x).restrictScalars ℝ)
    let y := ((c i).symm.trans (c j)) x
    change α i x + β i x = L (α j y + β j y)
    exact (congrArg₂ (· + ·) (hα.2 i j x hx) (hβ.2 i j x hx)).trans (L.map_add _ _).symm
  smul_mem' := by
    intro r α hα
    refine ⟨fun i => (hα.1 i).const_smul r, ?_⟩
    intro i j x hx
    let L : Form (E := E) n →ₗ[ℝ] Form (E := E) n := compContinuousLinearMapₗ ((A i j x).restrictScalars ℝ)
    let y := ((c i).symm.trans (c j)) x
    change r • α i x = L (r • α j y)
    exact (congrArg (r • ·) (hα.2 i j x hx)).trans (L.map_smul r _).symm

/-- The smoothness condition for a compatible family of chart forms. -/
theorem smoothCompatibleChartForms_smooth {c : I → OpenPartialHomeomorph M E} {A : I → I → E → E →L[ℂ] E}
    {n : ℕ} {α : I → E → Form (E := E) n} (h : α ∈ smoothCompatibleChartForms c A n) (i : I) :
    ContDiffOn ℝ ∞ (α i) (c i).target := h.1 i

/-- The pullback condition for a compatible family of chart forms. -/
theorem smoothCompatibleChartForms_pullback {c : I → OpenPartialHomeomorph M E} {A : I → I → E → E →L[ℂ] E}
    {n : ℕ} {α : I → E → Form (E := E) n} (h : α ∈ smoothCompatibleChartForms c A n)
    (i j : I) (x : E) (hx : x ∈ ((c i).symm.trans (c j)).source) :
    α i x = (α j (((c i).symm.trans (c j)) x)).compContinuousLinearMap ((A i j x).restrictScalars ℝ) :=
  h.2 i j x hx

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] in
/-- The exterior derivative of the zero coordinate form is zero. -/
theorem chartForm_extDeriv_zero (n : ℕ) (x : E) : extDeriv (0 : E → Form (E := E) n) x = 0 := by
  rw [extDeriv, fderiv_zero, ← alternatizeUncurryFinCLM_apply]
  exact map_zero (alternatizeUncurryFinCLM ℝ E ℝ)

/-- Smooth compatible closed real two-forms. -/
def closedChartTwoForms (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) :
    Submodule ℝ (I → E → Form (E := E) 2) where
  carrier := {α | α ∈ smoothCompatibleChartForms c A 2 ∧
    ∀ i x, x ∈ (c i).target → extDeriv (α i) x = 0}
  zero_mem' := by
    refine ⟨(smoothCompatibleChartForms c A 2).zero_mem, fun i x _ => ?_⟩
    exact chartForm_extDeriv_zero 2 x
  add_mem' := by
    intro α β hα hβ
    refine ⟨(smoothCompatibleChartForms c A 2).add_mem hα.1 hβ.1, ?_⟩
    intro i x hx
    have hU := (c i).open_target.mem_nhds hx
    have ha := ((smoothCompatibleChartForms_smooth hα.1 i).contDiffAt hU).differentiableAt (by simp)
    have hb := ((smoothCompatibleChartForms_smooth hβ.1 i).contDiffAt hU).differentiableAt (by simp)
    change extDeriv (α i + β i) x = 0
    rw [extDeriv_add ha hb, hα.2 i x hx, hβ.2 i x hx, add_zero]
  smul_mem' := by
    intro r α hα
    refine ⟨(smoothCompatibleChartForms c A 2).smul_mem r hα.1, ?_⟩
    intro i x hx
    change extDeriv (r • α i) x = 0
    rw [extDeriv_smul, hα.2 i x hx, smul_zero]

/-- A closed chart form has smooth compatible coefficients. -/
theorem closedChartTwoForms_compatible {c : I → OpenPartialHomeomorph M E} {A : I → I → E → E →L[ℂ] E}
    (α : closedChartTwoForms c A) : α.val ∈ smoothCompatibleChartForms c A 2 := α.property.1

/-- A closed chart form has vanishing exterior derivative on the chart target. -/
theorem closedChartTwoForms_closed {c : I → OpenPartialHomeomorph M E} {A : I → I → E → E →L[ℂ] E}
    (α : closedChartTwoForms c A) (i : I) (x : E) (hx : x ∈ (c i).target) : extDeriv (α.val i) x = 0 :=
  α.property.2 i x hx

/-- Closed forms admitting a compatible global smooth one-form
primitive. Form coefficients outside the chart targets play no role. -/
def exactChartTwoForms (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) :
    Submodule ℝ (closedChartTwoForms c A) where
  carrier := {α | ∃ θ : smoothCompatibleChartForms c A 1,
    ∀ i x, x ∈ (c i).target → α.val i x = extDeriv (θ.val i) x}
  zero_mem' := by
    refine ⟨0, fun i x _ => ?_⟩
    exact (chartForm_extDeriv_zero 1 x).symm
  add_mem' := by
    intro α β hα hβ
    obtain ⟨θ, hθ⟩ := hα
    obtain ⟨φ, hφ⟩ := hβ
    refine ⟨θ + φ, fun i x hx => ?_⟩
    have hU := (c i).open_target.mem_nhds hx
    have hθD := ((smoothCompatibleChartForms_smooth θ.property i).contDiffAt hU).differentiableAt (by simp)
    have hφD := ((smoothCompatibleChartForms_smooth φ.property i).contDiffAt hU).differentiableAt (by simp)
    change α.val i x + β.val i x = extDeriv (θ.val i + φ.val i) x
    rw [extDeriv_add hθD hφD, hθ i x hx, hφ i x hx]
  smul_mem' := by
    intro r α hα
    obtain ⟨θ, hθ⟩ := hα
    refine ⟨r • θ, fun i x hx => ?_⟩
    change r • α.val i x = extDeriv (r • θ.val i) x
    rw [extDeriv_smul, hθ i x hx]

/-- Closed two-form classes modulo globally exact two-forms in the atlas. -/
abbrev AtlasDeRhamTwo (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) :=
  @HasQuotient.Quotient ↥(closedChartTwoForms c A) (Submodule ℝ ↥(closedChartTwoForms c A))
    (Submodule.hasQuotient (R := ℝ) (M := ↥(closedChartTwoForms c A))) (exactChartTwoForms c A)

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
instance atlasDeRhamTwo_addCommGroup (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) :
    AddCommGroup (AtlasDeRhamTwo c A) :=
  Submodule.Quotient.addCommGroup (R := ℝ) (M := ↥(closedChartTwoForms c A)) (exactChartTwoForms c A)

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
instance atlasDeRhamTwo_module (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E) :
    Module ℝ (AtlasDeRhamTwo c A) :=
  Submodule.Quotient.module (R := ℝ) (M := ↥(closedChartTwoForms c A)) (exactChartTwoForms c A)

/-- Two forms represent the same class precisely when their difference
has a globally compatible primitive. -/
theorem atlasDeRhamTwo_classes_eq_iff (c : I → OpenPartialHomeomorph M E) (A : I → I → E → E →L[ℂ] E)
    (α β : closedChartTwoForms c A) :
    (Submodule.Quotient.mk α : AtlasDeRhamTwo c A) = Submodule.Quotient.mk β ↔
      ∃ θ : smoothCompatibleChartForms c A 1,
        ∀ i x, x ∈ (c i).target → α.val i x - β.val i x = extDeriv (θ.val i) x := by
  rw [Submodule.Quotient.eq]
  rfl

end

end Uniruledness.AbelianCover
