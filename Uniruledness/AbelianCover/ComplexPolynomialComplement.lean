import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Cardinality
import Uniruledness.AppendixA.ClosedAffineComplexPoints

/-!
# Path connectedness of complex polynomial complements
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

variable {I : Type}

private def complexAffineLine (x y : I → ℂ) (t : ℂ) (i : I) : ℂ :=
  x i + t * (y i - x i)

private theorem complexAffineLine_continuous (x y : I → ℂ) : Continuous (complexAffineLine x y) := by
  apply continuous_pi
  intro i
  exact continuous_const.add (continuous_id.mul continuous_const)

private def complexPolynomialAlongLine (p : MvPolynomial I ℂ) (x y : I → ℂ) : Polynomial ℂ :=
  MvPolynomial.aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)) p

set_option maxHeartbeats 6500000 in
private theorem complexPolynomialAlongLine_eval (p : MvPolynomial I ℂ) (x y : I → ℂ) (t : ℂ) :
    (complexPolynomialAlongLine p x y).eval t = MvPolynomial.aeval (complexAffineLine x y t) p := by
  let r (i : I) : Polynomial ℂ := Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i - x i)
  have h : (Polynomial.aeval t).comp (MvPolynomial.aeval r) =
      MvPolynomial.aeval (complexAffineLine x y t) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
    simp [r, complexAffineLine]
  have hVal := DFunLike.congr_fun h p
  change Polynomial.aeval t (complexPolynomialAlongLine p x y) = _ at hVal
  simpa [Polynomial.aeval_def] using hVal

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonempty polynomial nonvanishing locus in complex coordinates
is path connected. Restricting to the complex line between two
points removes only finitely many points of that line. -/
theorem complexPolynomial_nonvanishing_isPathConnected (p : MvPolynomial I ℂ)
    (hNonempty : {z : I → ℂ | MvPolynomial.aeval z p ≠ 0}.Nonempty) :
    IsPathConnected {z : I → ℂ | MvPolynomial.aeval z p ≠ 0} := by
  obtain ⟨x, hx⟩ := hNonempty
  refine ⟨x, hx, ?_⟩
  intro y hy
  let line := complexAffineLine x y
  let q := complexPolynomialAlongLine p x y
  have hLine : Continuous line := complexAffineLine_continuous x y
  have hEval (t : ℂ) : q.eval t = MvPolynomial.aeval (line t) p := complexPolynomialAlongLine_eval p x y t
  have h0 : line 0 = x := by funext i; simp [line, complexAffineLine]
  have h1 : line 1 = y := by funext i; simp [line, complexAffineLine]
  have hz : q ≠ 0 := by
    intro hq
    apply hx
    rw [← h0, ← hEval, hq, Polynomial.eval_zero]
  let Z : Set ℂ := {t | q.IsRoot t}
  have hZ : Z.Finite := Polynomial.finite_setOfPred_isRoot hz
  have hRank : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hPath : IsPathConnected Zᶜ := hZ.countable.isPathConnected_compl_of_one_lt_rank hRank
  have hx' : (0 : ℂ) ∈ Zᶜ := by
    change q.eval 0 ≠ 0
    change MvPolynomial.aeval x p ≠ 0 at hx
    simpa only [hEval, h0] using hx
  have hy' : (1 : ℂ) ∈ Zᶜ := by
    change q.eval 1 ≠ 0
    change MvPolynomial.aeval y p ≠ 0 at hy
    simpa only [hEval, h1] using hy
  have hJoined : JoinedIn (line '' Zᶜ) (line 0) (line 1) :=
    (hPath.joinedIn 0 hx' 1 hy').map hLine.continuousOn
  rw [h0, h1] at hJoined
  apply hJoined.mono
  rintro _ ⟨t, ht, rfl⟩
  change q.eval t ≠ 0 at ht
  change MvPolynomial.aeval (line t) p ≠ 0
  rwa [← hEval]

set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonempty complex polynomial nonvanishing locus is dense.
On a line towards a point of that locus, only finitely many parameters are excluded. -/
theorem complexPolynomial_nonvanishing_dense (p : MvPolynomial I ℂ)
    (hNonempty : {z : I → ℂ | MvPolynomial.aeval z p ≠ 0}.Nonempty) :
    Dense {z : I → ℂ | MvPolynomial.aeval z p ≠ 0} := by
  obtain ⟨y, hy⟩ := hNonempty
  intro x
  let line := complexAffineLine x y
  let q := complexPolynomialAlongLine p x y
  have hEval (t : ℂ) : q.eval t = MvPolynomial.aeval (line t) p := complexPolynomialAlongLine_eval p x y t
  have h0 : line 0 = x := by funext i; simp [line, complexAffineLine]
  have h1 : line 1 = y := by funext i; simp [line, complexAffineLine]
  have hq : q ≠ 0 := by
    intro h
    exact hy (by rw [← h1, ← hEval, h, Polynomial.eval_zero])
  let Z : Set ℂ := {t | q.IsRoot t}
  have hZ : Z.Finite := Polynomial.finite_setOfPred_isRoot hq
  have hDense : Dense Zᶜ := hZ.countable.dense_compl ℝ
  have hCl : line 0 ∈ closure (line '' Zᶜ) :=
    (complexAffineLine_continuous x y).image_closure_subset_closure_image ⟨0, hDense 0, rfl⟩
  rw [h0] at hCl
  apply closure_mono _ hCl
  rintro _ ⟨t, ht, rfl⟩
  change q.eval t ≠ 0 at ht
  change MvPolynomial.aeval (line t) p ≠ 0
  rwa [← hEval]

end

end Uniruledness.AbelianCover
