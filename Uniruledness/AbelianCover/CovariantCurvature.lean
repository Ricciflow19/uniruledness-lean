import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorField.LieBracket
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# Curvature of a connection on the tangent bundle
-/

namespace Uniruledness.AbelianCover

open Bundle
open scoped Manifold ContDiff

noncomputable section

variable {𝕜 E H M : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners 𝕜 E H)
  [IsManifold I 1 M]

private abbrev Field := (x : M) → TangentSpace I x

/-- Apply the covariant derivative of a vector field in another vector
field's direction. -/
def covariantInDirection (cov : CovariantDerivative I E (fun x : M => TangentSpace I x))
    (X Z : Field (M := M) I) : Field (M := M) I :=
  fun x => cov Z x (X x)

theorem covariantInDirection_smul (cov : CovariantDerivative I E (fun x : M => TangentSpace I x))
    (f : M → 𝕜) (X Z : Field (M := M) I) :
    covariantInDirection I cov (f • X) Z = f • covariantInDirection I cov X Z := by
  funext x
  exact map_smul (cov Z x) (f x) (X x)

/-- The curvature convention `R(X,Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`,
whose coordinate contraction gives the Ricci tensor. -/
def covariantCurvature (cov : CovariantDerivative I E (fun x : M => TangentSpace I x))
    (X Y Z : Field (M := M) I) (x : M) : TangentSpace I x :=
  cov (covariantInDirection I cov Y Z) x (X x) -
    cov (covariantInDirection I cov X Z) x (Y x) -
    cov Z x (VectorField.mlieBracket I X Y x)

theorem covariantCurvature_swap (cov : CovariantDerivative I E (fun x : M => TangentSpace I x))
    (X Y Z : Field (M := M) I) (x : M) :
    covariantCurvature I cov X Y Z x = -covariantCurvature I cov Y X Z x := by
  simp only [covariantCurvature]
  rw [VectorField.mlieBracket_swap_apply (I := I) (V := X) (W := Y), map_neg]
  abel

/-- The curvature is linear over scalar functions in its first slot.
The derivative of the scalar in the second covariant derivative
cancels the derivative in the Lie bracket. -/
theorem covariantCurvature_smul_left [IsManifold I 2 M] [CompleteSpace E]
    (cov : CovariantDerivative I E (fun x : M => TangentSpace I x))
    (f : M → 𝕜) (X Y Z : Field (M := M) I) (x : M)
    (hf : MDifferentiableAt I (𝓘(𝕜, 𝕜)) f x)
    (hX : MDifferentiableAt I I.tangent (fun y => (X y : TangentBundle I M)) x)
    (hXZ : MDifferentiableAt I I.tangent
      (fun y => (covariantInDirection I cov X Z y : TangentBundle I M)) x) :
    covariantCurvature I cov (f • X) Y Z x = f x • covariantCurvature I cov X Y Z x := by
  have hCov := cov.isCovariantDerivativeOnUniv.leibniz hXZ hf
  have hBracket := VectorField.mlieBracket_smul_left (I := I) (V := X) (W := Y) hf hX
  simp only [covariantCurvature, covariantInDirection_smul]
  rw [hCov, hBracket, show (f • X) x = f x • X x from rfl]
  simp only [covariantInDirection, add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, map_add, neg_smul, map_neg, map_smul]
  module

/-- The curvature is linear over scalar functions in its second slot. -/
theorem covariantCurvature_smul_middle [IsManifold I 2 M] [CompleteSpace E]
    (cov : CovariantDerivative I E (fun x : M => TangentSpace I x))
    (f : M → 𝕜) (X Y Z : Field (M := M) I) (x : M)
    (hf : MDifferentiableAt I (𝓘(𝕜, 𝕜)) f x)
    (hY : MDifferentiableAt I I.tangent (fun y => (Y y : TangentBundle I M)) x)
    (hYZ : MDifferentiableAt I I.tangent
      (fun y => (covariantInDirection I cov Y Z y : TangentBundle I M)) x) :
    covariantCurvature I cov X (f • Y) Z x = f x • covariantCurvature I cov X Y Z x := by
  rw [covariantCurvature_swap I cov X (f • Y), covariantCurvature_smul_left I cov f Y X Z x hf hY hYZ,
    covariantCurvature_swap I cov Y X, smul_neg, neg_neg]

section DirectionalTensor

variable [IsManifold I 2 M] [CompleteSpace E]
  (cov : CovariantDerivative I E (fun x : M => TangentSpace I x))
  (Z : Field (M := M) I) (x : M)

private theorem covariantInDirection_add (X Y : Field (M := M) I) :
    covariantInDirection I cov (X + Y) Z =
      covariantInDirection I cov X Z + covariantInDirection I cov Y Z := by
  funext y
  exact map_add (cov Z y) (X y) (Y y)

theorem covariantCurvature_add_left (X X' Y : Field (M := M) I)
    (hX : MDifferentiableAt I I.tangent (fun y => (X y : TangentBundle I M)) x)
    (hX' : MDifferentiableAt I I.tangent (fun y => (X' y : TangentBundle I M)) x)
    (hXZ : MDifferentiableAt I I.tangent
      (fun y => (covariantInDirection I cov X Z y : TangentBundle I M)) x)
    (hX'Z : MDifferentiableAt I I.tangent
      (fun y => (covariantInDirection I cov X' Z y : TangentBundle I M)) x) :
    covariantCurvature I cov (X + X') Y Z x =
      covariantCurvature I cov X Y Z x + covariantCurvature I cov X' Y Z x := by
  have hCov := cov.isCovariantDerivativeOnUniv.add hXZ hX'Z
  have hBracket := VectorField.mlieBracket_add_left (I := I) (W := Y) hX hX'
  simp only [covariantCurvature, covariantInDirection_add]
  rw [hCov, hBracket, show (X + X') x = X x + X' x from rfl]
  simp only [add_apply, map_add]
  abel

private theorem covariantInDirection_mdifferentiableAt
    (hCov : CovariantDerivative.ContMDiffCovariantDerivative cov 1)
    (hZ : ContMDiff I (I.prod 𝓘(𝕜, E)) (1 + 1) (fun y => (Z y : TangentBundle I M)))
    (X : Field (M := M) I)
    (hX : MDifferentiableAt I I.tangent (fun y => (X y : TangentBundle I M)) x) :
    MDifferentiableAt I I.tangent
      (fun y => (covariantInDirection I cov X Z y : TangentBundle I M)) x := by
  have hCovZ := hCov.contMDiff.contMDiff (σ := Z) hZ.contMDiffOn
  have hAt := hCovZ.contMDiffAt (isOpen_univ.mem_nhds (Set.mem_univ x))
  exact (hAt.mdifferentiableAt (by simp)).clm_bundle_apply hX

private theorem covariantCurvature_tensorial_left
    (hCov : CovariantDerivative.ContMDiffCovariantDerivative cov 1)
    (hZ : ContMDiff I (I.prod 𝓘(𝕜, E)) (1 + 1) (fun y => (Z y : TangentBundle I M)))
    (Y : Field (M := M) I) :
    TensorialAt I E (fun X => covariantCurvature I cov X Y Z x) x where
  smul hf hX := covariantCurvature_smul_left I cov _ _ Y Z x hf hX
    (covariantInDirection_mdifferentiableAt I cov Z x hCov hZ _ hX)
  add hX hX' := covariantCurvature_add_left I cov Z x _ _ Y hX hX'
    (covariantInDirection_mdifferentiableAt I cov Z x hCov hZ _ hX)
    (covariantInDirection_mdifferentiableAt I cov Z x hCov hZ _ hX')

private theorem covariantCurvature_tensorial_middle
    (hCov : CovariantDerivative.ContMDiffCovariantDerivative cov 1)
    (hZ : ContMDiff I (I.prod 𝓘(𝕜, E)) (1 + 1) (fun y => (Z y : TangentBundle I M)))
    (X : Field (M := M) I) :
    TensorialAt I E (fun Y => covariantCurvature I cov X Y Z x) x := by
  have hLeft := covariantCurvature_tensorial_left I cov Z x hCov hZ X
  constructor
  · intro f Y hf hY
    rw [covariantCurvature_swap I cov X (f • Y), covariantCurvature_swap I cov X Y, smul_neg, neg_inj]
    exact hLeft.smul hf hY
  · intro Y Y' hY hY'
    rw [covariantCurvature_swap I cov X (Y + Y'), covariantCurvature_swap I cov X Y,
      covariantCurvature_swap I cov X Y', ← neg_add, neg_inj]
    exact hLeft.add hY hY'

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E]

/-- For a `C¹` connection and a `C²` section, the two curvature
directions form a continuous bilinear map on the tangent fiber. -/
def covariantCurvatureDirections
    (hCov : CovariantDerivative.ContMDiffCovariantDerivative cov 1)
    (hZ : ContMDiff I (I.prod 𝓘(𝕜, E)) (1 + 1) (fun y => (Z y : TangentBundle I M))) :
    TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] TangentSpace I x :=
  TensorialAt.mkHom₂ (fun X Y => covariantCurvature I cov X Y Z x) x
    (fun Y _ => covariantCurvature_tensorial_left I cov Z x hCov hZ Y)
    (fun X _ => covariantCurvature_tensorial_middle I cov Z x hCov hZ X)

theorem covariantCurvatureDirections_apply
    (hCov : CovariantDerivative.ContMDiffCovariantDerivative cov 1)
    (hZ : ContMDiff I (I.prod 𝓘(𝕜, E)) (1 + 1) (fun y => (Z y : TangentBundle I M)))
    (X Y : Field (M := M) I)
    (hX : MDifferentiableAt I I.tangent (fun y => (X y : TangentBundle I M)) x)
    (hY : MDifferentiableAt I I.tangent (fun y => (Y y : TangentBundle I M)) x) :
    covariantCurvatureDirections I cov Z x hCov hZ (X x) (Y x) =
      covariantCurvature I cov X Y Z x :=
  TensorialAt.mkHom₂_apply
    (fun Y _ => covariantCurvature_tensorial_left I cov Z x hCov hZ Y)
    (fun X _ => covariantCurvature_tensorial_middle I cov Z x hCov hZ X) hX hY

end DirectionalTensor

end

end Uniruledness.AbelianCover
