import Uniruledness.AbelianCover.CubeChartEquationSmooth
import Uniruledness.AbelianCover.CubicRootEtale

/-!
# Separate the vanishing branch coordinates from the unit ratios
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

variable {A : Type u} [CommRing A]

abbrev InactiveBranch (B : Finset (Fin 3)) := {i : Fin 3 // i ∉ B}

/-- Map the cubic coordinate chart to the full root algebra. Coordinates outside
`B` retain their given affine coordinate values. -/
def mixedChartCoreMap (a r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = a i) :
    CubeChartEquationAlgebra r B →ₐ[A] CubicRootAlgebra a :=
  cubeChartEquationLift r B
    (fun i => if i ∈ B then cubicRoot a i else algebraMap A (CubicRootAlgebra a) (r i))
    (by
      intro i
      by_cases hi : i ∈ B
      · simp [cubeChartPower, hi, hr i hi, cubicRoot_cube]
      · simp [cubeChartPower, hi])

abbrev MixedChartExtras (a r : Fin 3 → A) (B : Finset (Fin 3)) :=
  CubicRootAlgebra (fun i : InactiveBranch B => algebraMap A (CubeChartEquationAlgebra r B) (a i))

set_option backward.isDefEq.respectTransparency false in
/-- The full root algebra is obtained from the independent coordinate chart by adjoining
the remaining roots over that chart. -/
def mixedChartEquiv (a r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = a i) :
    letI := (mixedChartCoreMap a r B hr).toRingHom.toAlgebra
    CubicRootAlgebra a ≃ₐ[CubeChartEquationAlgebra r B] MixedChartExtras a r B := by
  classical
  let Q := CubeChartEquationAlgebra r B
  let P := CubicRootAlgebra a
  let b (i : InactiveBranch B) := algebraMap A Q (a i)
  let T := MixedChartExtras a r B
  let c : Q →ₐ[A] P := mixedChartCoreMap a r B hr
  let _ : Algebra Q P := c.toRingHom.toAlgebra
  let _ : IsScalarTower A Q P := IsScalarTower.of_algebraMap_eq (fun i => (c.commutes i).symm)
  let t (i : Fin 3) : T :=
    if h : i ∈ B then algebraMap Q T (cubeChartRoot r B i) else cubicRoot b ⟨i, h⟩
  have ht (i : Fin 3) : t i ^ 3 = algebraMap A T (a i) := by
    by_cases hi : i ∈ B
    · have h := cubeChartRoot_equation r B i
      rw [cubeChartPower, ite_eq_left hi, hr i hi] at h
      dsimp only [t]
      rw [dif_pos hi, ← map_pow, h, ← IsScalarTower.algebraMap_apply A Q T]
    · dsimp only [t]
      rw [dif_neg hi, cubicRoot_cube]
      exact (IsScalarTower.algebraMap_apply A Q T (a i)).symm
  let f : P →ₐ[A] T := cubicRootLift a t ht
  have hf (i : Fin 3) : f (cubicRoot a i) = t i := cubicRootLift_root a t ht i
  have hc (i : Fin 3) : c (cubeChartRoot r B i) =
      if i ∈ B then cubicRoot a i else algebraMap A P (r i) := by
    unfold c mixedChartCoreMap
    exact cubeChartEquationLift_root _ _ _ _ _
  have hOver : f.comp c = (Algebra.ofId Q T).restrictScalars A := by
    apply cubeChartEquation_hom_ext
    intro i
    change f (c (cubeChartRoot r B i)) = algebraMap Q T (cubeChartRoot r B i)
    by_cases hi : i ∈ B
    · rw [hc, ite_eq_left hi, hf]
      simp only [t, dif_pos hi]
    · have h := cubeChartRoot_equation r B i
      rw [cubeChartPower, ite_eq_right hi] at h
      rw [hc, ite_eq_right hi, f.commutes, h, ← IsScalarTower.algebraMap_apply A Q T]
  let fQ : P →ₐ[Q] T :=
    { f.toRingHom with commutes' := fun q => AlgHom.congr_fun hOver q }
  have hu (i : InactiveBranch B) :
      cubicRoot a i.val ^ 3 = algebraMap Q P (b i) := by
    rw [cubicRoot_cube]
    exact IsScalarTower.algebraMap_apply A Q P (a i)
  let gQ : T →ₐ[Q] P := cubicRootLift b (fun i => cubicRoot a i.val) hu
  have hgf : (gQ.comp fQ).restrictScalars A = AlgHom.id A P := by
    apply cubicRootHom_ext
    intro i
    change gQ (f (cubicRoot a i)) = cubicRoot a i
    rw [hf]
    by_cases hi : i ∈ B
    · dsimp only [t]
      rw [dif_pos hi, gQ.commutes]
      change c (cubeChartRoot r B i) = _
      rw [hc, ite_eq_left hi]
    · dsimp only [t]
      rw [dif_neg hi]
      exact cubicRootLift_root b _ hu ⟨i, hi⟩
  have hfg : fQ.comp gQ = AlgHom.id Q T := by
    apply cubicRootHom_ext
    intro i
    have hg (j : InactiveBranch B) : gQ (cubicRoot b j) = cubicRoot a j.val :=
      cubicRootLift_root b _ hu j
    change f (gQ (cubicRoot b i)) = cubicRoot b i
    rw [hg, hf]
    simp [t, i.property]
  exact AlgEquiv.ofAlgHom fQ gQ hfg (AlgHom.ext fun x => AlgHom.congr_fun hgf x)

/-- Once the inactive branch ratios are units, the full root algebra is étale over
the coordinate part of the chart. -/
theorem mixedChart_etale (a r : Fin 3 → A) (B : Finset (Fin 3))
    (hr : ∀ i ∈ B, r i = a i) (hUnit : ∀ i ∉ B, IsUnit (a i))
    (h3 : IsUnit (3 : A)) :
    letI := (mixedChartCoreMap a r B hr).toRingHom.toAlgebra
    Algebra.Etale (CubeChartEquationAlgebra r B) (CubicRootAlgebra a) := by
  let Q := CubeChartEquationAlgebra r B
  let _ : Algebra Q (CubicRootAlgebra a) := (mixedChartCoreMap a r B hr).toRingHom.toAlgebra
  let b (i : InactiveBranch B) := algebraMap A Q (a i)
  let _ : Algebra.Etale Q (MixedChartExtras a r B) :=
    cubicRootAlgebra_etale b (fun i => (hUnit i.val i.property).map (algebraMap A Q))
      (by
        have hMap : algebraMap A Q (3 : A) = (3 : Q) := map_natCast (algebraMap A Q) 3
        exact hMap ▸ h3.map (algebraMap A Q))
  exact Algebra.Etale.of_equiv (mixedChartEquiv a r B hr).symm

end

end Uniruledness.AbelianCover
