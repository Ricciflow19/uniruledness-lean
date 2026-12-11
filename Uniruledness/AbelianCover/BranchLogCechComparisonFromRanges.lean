import Uniruledness.AbelianCover.CotangentCechFamilyDecomposition
import Uniruledness.AbelianCover.ExplicitBranchLogCechHOne

/-!
# Compare actual Čech cochains with logarithmic lattices in a common field
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential Uniruledness.AppendixA

universe u v

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance logRangesBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev F := (toricScheme K).functionField

local instance logRangesGround : Algebra K (F K) := (hBranchGroundFieldMap K).toAlgebra

variable [CharZero (F K)] {X : Scheme.{u}} {V : Type v} [AddCommGroup V] [Module K V]
variable (P : X.Opensᵒᵖ ⥤ ModuleCat.{u} K) (U : MaximalChart → X.Opens)
variable (S : Finset (Fin 4)) (d : InvariantDivisor)
variable (r : ∀ J : Finset MaximalChart, J.Nonempty → ModulePresheafCechSection P U J →ₗ[K] V)
variable (p : Ω[F K⁄K] →ₗ[K] V)

private def rangeComparison {A B : Type*} [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    (f : A →ₗ[K] V) (g : B →ₗ[K] V) (hf : Function.Injective f) (hg : Function.Injective g)
    (h : f.range = g.range) : A ≃ₗ[K] B :=
  (LinearEquiv.ofInjective f hf).trans ((LinearEquiv.ofEq _ _ h).trans (LinearEquiv.ofInjective g hg).symm)

private theorem rangeComparison_eval {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] (f : A →ₗ[K] V) (g : B →ₗ[K] V)
    (hf : Function.Injective f) (hg : Function.Injective g) (h : f.range = g.range) (x : A) :
    g (rangeComparison K f g hf hg h x) = f x := by
  have e := (LinearEquiv.ofInjective g hg).apply_symm_apply
    ((LinearEquiv.ofEq _ _ h) ((LinearEquiv.ofInjective f hf) x))
  exact congrArg Subtype.val e

set_option maxHeartbeats 7600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Once the regular weight images and logarithmic images agree on
the affine intersections, the two Čech groups agree. Both restriction
systems use the same ambient rational coordinates. -/
def branchLogCechHZeroOneEquivOfRanges
    (hr : ∀ J hJ, Function.Injective (r J hJ)) (hp : Function.Injective p)
    (hRes : ∀ {J T} (h : J ⊆ T) (hJ : J.Nonempty) (hT : T.Nonempty) (x : ModulePresheafCechSection P U J),
      r T hT (modulePresheafCechRes P U h x) = r J hJ x)
    (hRange : ∀ J i (hi : i ∈ J),
      (r J ⟨i, hi⟩).range = (p.comp (branchLogCechToField K S d J i hi)).range) :
    ((modulePresheafCechDifferentialZero P U).ker ≃ₗ[K] (branchLogCechDZero K S d).ker) ×
      (ModulePresheafCechHOne P U ≃ₗ[K] BranchLogCechHOne K S d) := by
  let s (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :=
    p.comp (branchLogCechToField K S d J i hi)
  have hsi (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :
      Function.Injective (s J i hi) := hp.comp (branchLogCechToField_injective K S d J i hi)
  let E (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J) :=
    rangeComparison K (r J ⟨i, hi⟩) (s J i hi) (hr J _) (hsi J i hi) (hRange J i hi)
  have hE (J : Finset MaximalChart) (i : MaximalChart) (hi : i ∈ J)
      (x : ModulePresheafCechSection P U J) :
      s J i hi (E J i hi x) = r J ⟨i, hi⟩ x :=
    rangeComparison_eval K _ _ _ _ _ _
  have hER {J T : Finset MaximalChart} (h : J ⊆ T) (i j : MaximalChart) (hi : i ∈ J) (hj : j ∈ T)
      (x : ModulePresheafCechSection P U J) :
      E T j hj (modulePresheafCechRes P U h x) =
        branchLogCechRestriction K S d h i j hi hj (E J i hi x) := by
    apply hsi T j hj
    rw [hE, hRes h ⟨i, hi⟩ ⟨j, hj⟩]
    change _ = p (branchLogCechToField K S d T j hj
      (branchLogCechRestriction K S d h i j hi hj (E J i hi x)))
    rw [branchLogCechToField_restrict]
    exact (hE J i hi x).symm
  let E₀ : ModulePresheafCechZero P U ≃ₗ[K] BranchLogCechZero K S :=
    LinearEquiv.piCongrRight (fun i => E {i} i (by simp))
  let E₁ : ModulePresheafCechOne P U ≃ₗ[K] BranchLogCechOne K S :=
    LinearEquiv.piCongrRight (fun i => LinearEquiv.piCongrRight (fun j => E {i, j} i (by simp)))
  let E₂ : ModulePresheafCechTwo P U ≃ₗ[K] BranchLogCechTwo K S :=
    LinearEquiv.piCongrRight (fun i => LinearEquiv.piCongrRight (fun j =>
      LinearEquiv.piCongrRight (fun k => E {i, j, k} i (by simp))))
  let d₀ := modulePresheafCechDifferentialZero P U
  let e₀ := branchLogCechDZero K S d
  have h₀ (x : ModulePresheafCechZero P U) : E₁ (d₀ x) = e₀ (E₀ x) := by
    funext i j
    change E {i, j} i (by simp)
        (modulePresheafCechRes P U (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp) (x j) -
          modulePresheafCechRes P U (show ({i} : Finset MaximalChart) ⊆ {i, j} by simp) (x i)) = _
    rw [map_sub,
      hER (show ({j} : Finset MaximalChart) ⊆ {i, j} by simp) j i (by simp) (by simp),
      hER (show ({i} : Finset MaximalChart) ⊆ {i, j} by simp) i i (by simp) (by simp)] <;> rfl
  refine ⟨cechKernelEquivOfChain d₀ e₀ E₀ E₁ h₀, cechHOneEquivOfChain
    d₀ (modulePresheafCechDifferentialOne P U) e₀ (branchLogCechDOne K S d)
    (modulePresheafCech_square P U) (branchLogCechDOne_comp_zero K S d) E₀ E₁ E₂ h₀ ?_⟩
  · intro x
    funext i j k
    change E {i, j, k} i (by simp)
        (modulePresheafCechRes P U (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) (x j k) -
          modulePresheafCechRes P U (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) (x i k) +
          modulePresheafCechRes P U (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp) (x i j)) = _
    rw [map_add, map_sub,
      hER (show ({j, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) j i (by simp) (by simp),
      hER (show ({i, k} : Finset MaximalChart) ⊆ {i, j, k} by simp) i i (by simp) (by simp),
      hER (show ({i, j} : Finset MaximalChart) ⊆ {i, j, k} by simp) i i (by simp) (by simp)] <;> rfl

/-- The first cohomology comparison induced by the local lattice identifications. -/
def branchLogCechHOneEquivOfRanges
    (hr : ∀ J hJ, Function.Injective (r J hJ)) (hp : Function.Injective p)
    (hRes : ∀ {J T} (h : J ⊆ T) (hJ : J.Nonempty) (hT : T.Nonempty) (x : ModulePresheafCechSection P U J),
      r T hT (modulePresheafCechRes P U h x) = r J hJ x)
    (hRange : ∀ J i (hi : i ∈ J),
      (r J ⟨i, hi⟩).range = (p.comp (branchLogCechToField K S d J i hi)).range) :
    ModulePresheafCechHOne P U ≃ₗ[K] BranchLogCechHOne K S d :=
  (branchLogCechHZeroOneEquivOfRanges K P U S d r p hr hp hRes hRange).2

end

end Uniruledness.AbelianCover
