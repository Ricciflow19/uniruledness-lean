import Uniruledness.AbelianCover.CechUnitTransitions
import Uniruledness.AbelianCover.HermitianDivisorCurvatureLocalization
import Uniruledness.AbelianCover.NormalizationAffineOpenSections
import Uniruledness.AbelianCover.SchemeCotangentPresheaf

/-!
# Evaluating algebraic line transitions in complex coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite Set TopologicalSpace Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance analyticDivisorBaseIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance analyticDivisorBaseCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ) ≫ toricStructureMap ℂ
private abbrev M := normalizationComplexPoints
private abbrev V := Fin 3 → ℂ

variable {T : Type} [DecidableEq T] (U : T → Z.Opens)
  (hAff : ∀ J : Finset T, J.Nonempty → IsAffineOpen (J.inf U))

variable (A : T → NormalizationComplexAnalyticChart)
  (hSub : ∀ i q, q ∈ (A i).chart.source → normalizationComplexPointSupport q ∈ U i)
  (t : CechUnitTransitions (schemeSectionsOver ℂ p) U)

private def pairRegularUnit (i j : T) : (Γ(Z, ({i, j} : Finset T).inf U))ˣ :=
  t.unit i j

include hAff in
private theorem pairOpen (i j : T) : IsAffineOpen (({i, j} : Finset T).inf U) :=
  hAff {i, j} (by simp)

/-- Evaluate the algebraic transition unit in the source analytic chart. -/
def normalizationAnalyticAffineLineTransition (i j : T) (v : V) : ℂ :=
  normalizationAffineSectionValue (pairOpen U hAff i j) (pairRegularUnit U t i j) ((A i).chart.symm v)

include hSub in
private theorem pair_mem {q : M} (i j : T) (hi : q ∈ (A i).chart.source) (hj : q ∈ (A j).chart.source) :
    normalizationComplexPointSupport q ∈ ({i, j} : Finset T).inf U := by
  simp only [Finset.inf_insert, Finset.inf_singleton, Opens.mem_inf]
  exact ⟨hSub i q hi, hSub j q hj⟩

include hSub in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Each analytic transition is holomorphic and nonzero on its overlap. -/
theorem normalizationAnalyticAffineLineTransition_isUnit (i j : T) (v : V)
    (hv : v ∈ (((A i).chart).symm.trans (A j).chart).source) :
    AnalyticAt ℂ (normalizationAnalyticAffineLineTransition U hAff A t i j) v ∧
      normalizationAnalyticAffineLineTransition U hAff A t i j v ≠ 0 := by
  have h : v ∈ (A i).chart.target ∧ (A i).chart.symm v ∈ (A j).chart.source := hv
  let q := (A i).chart.symm v
  have hQ := pair_mem U A hSub i j ((A i).chart.map_target h.1) h.2
  refine ⟨normalizationAffineSectionValue_analyticAt _ _ (A i) v h.1 hQ, ?_⟩
  classical
  rw [normalizationAnalyticAffineLineTransition, normalizationAffineSectionValue, dite_eq_left hQ]
  exact ((pairRegularUnit U t i j).isUnit.map
    (normalizationAffineOpenEvaluation (pairOpen U hAff i j) q hQ)).ne_zero

include hSub in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluating the algebraic cocycle preserves its triple-overlap equation. -/
theorem normalizationAnalyticAffineLineTransition_cocycle (i j k : T) (q : M)
    (hi : q ∈ (A i).chart.source) (hj : q ∈ (A j).chart.source) (hk : q ∈ (A k).chart.source) :
    normalizationAnalyticAffineLineTransition U hAff A t i k ((A i).chart q) =
      normalizationAnalyticAffineLineTransition U hAff A t j k ((A j).chart q) *
      normalizationAnalyticAffineLineTransition U hAff A t i j ((A i).chart q) := by
  classical
  let J : Finset T := {i, j, k}
  have hQ : normalizationComplexPointSupport q ∈ J.inf U := by
    simp only [J, Finset.inf_insert, Finset.inf_singleton, Opens.mem_inf]
    exact ⟨hSub i q hi, hSub j q hj, hSub k q hk⟩
  let hJ := hAff J (by simp [J])
  let e := normalizationAffineOpenEvaluation hJ q hQ
  have hRes (a b : T) (ha : q ∈ (A a).chart.source) (hb : q ∈ (A b).chart.source)
      (h : ({a, b} : Finset T) ⊆ J) :
      e ((Z.presheaf.map (homOfLE (Finset.le_inf fun _ hx => Finset.inf_le (h hx))).op)
        (pairRegularUnit U t a b).val) =
        normalizationAnalyticAffineLineTransition U hAff A t a b ((A a).chart q) := by
    unfold normalizationAnalyticAffineLineTransition normalizationAffineSectionValue
    rw [(A a).chart.left_inv ha, dite_eq_left (pair_mem U A hSub a b ha hb)]
    exact normalizationAffineOpenEvaluation_restrict (pairOpen U hAff a b) hJ _ q hQ _
  let P := schemeSectionsOver ℂ p
  have hc := congrArg (fun u : CechSectionUnit P U J => e u.val) (t.cocycle i j k)
  change e (((Z.presheaf.map (homOfLE (Finset.le_inf fun _ hi => Finset.inf_le
    ((show ({i, j} : Finset T) ⊆ J from by simp [J]) hi))).op) (pairRegularUnit U t i j).val) *
    ((Z.presheaf.map (homOfLE (Finset.le_inf fun _ hi => Finset.inf_le
      ((show ({j, k} : Finset T) ⊆ J from by simp [J]) hi))).op) (pairRegularUnit U t j k).val)) =
    e ((Z.presheaf.map (homOfLE (Finset.le_inf fun _ hi => Finset.inf_le
      ((show ({i, k} : Finset T) ⊆ J from by simp [J]) hi))).op) (pairRegularUnit U t i k).val) at hc
  rw [map_mul, hRes i j hi hj (by simp [J]), hRes j k hj hk (by simp [J]), hRes i k hi hk (by simp [J])] at hc
  rw [mul_comm]
  exact hc.symm

include hAff in
private theorem singleOpen (i : T) : IsAffineOpen (U i) := by
  simpa only [Finset.inf_singleton] using hAff {i} (Finset.singleton_nonempty i)

/-- The restriction from one algebraic chart to a pair intersection. -/
def affineLinePairRestriction (i j k : T) (h : k ∈ ({i, j} : Finset T)) :
    Γ(Z, U k) ⟶ Γ(Z, ({i, j} : Finset T).inf U) :=
  Z.presheaf.map (homOfLE (Finset.inf_le h)).op

include hSub in
set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Compatible regular coefficients on an affine cover evaluate to a
holomorphic line section on its analytic refinement. -/
def normalizationAnalyticAffineLineSection (r : ∀ i, Γ(Z, U i))
    (hr : ∀ i j, affineLinePairRestriction U i j j (by simp) (r j) =
      (pairRegularUnit U t i j).val * affineLinePairRestriction U i j i (by simp) (r i)) :
    ChartHolomorphicLineSection (fun i => (A i).chart) (normalizationAnalyticAffineLineTransition U hAff A t) where
  coefficient i v := normalizationAffineSectionValue (singleOpen U hAff i) (r i) ((A i).chart.symm v)
  analyticAt i v hv :=
    normalizationAffineSectionValue_analyticAt (singleOpen U hAff i) (r i) (A i) v hv
      (hSub i _ ((A i).chart.map_target hv))
  transition i j q hi hj := by
    classical
    let hQ := pair_mem U A hSub i j hi hj
    let e := normalizationAffineOpenEvaluation (pairOpen U hAff i j) q hQ
    have he := congrArg e (hr i j)
    have hI := normalizationAffineOpenEvaluation_restrict (singleOpen U hAff i)
      (pairOpen U hAff i j) (Finset.inf_le (by simp)) q hQ (r i)
    have hJ := normalizationAffineOpenEvaluation_restrict (singleOpen U hAff j)
      (pairOpen U hAff i j) (Finset.inf_le (by simp)) q hQ (r j)
    unfold affineLinePairRestriction at he
    rw [map_mul, hI, hJ] at he
    unfold normalizationAnalyticAffineLineTransition normalizationAffineSectionValue
    rw [(A i).chart.left_inv hi, (A j).chart.left_inv hj, dite_eq_left (hSub i q hi),
      dite_eq_left (hSub j q hj), dite_eq_left hQ]
    exact he

end

end Uniruledness.AbelianCover
