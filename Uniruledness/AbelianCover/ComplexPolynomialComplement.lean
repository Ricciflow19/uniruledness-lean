import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.Cardinality
import Uniruledness.AbelianCover.ConvexOpenCountableComplement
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
  rw [← h0]
  apply map_mem_closure (complexAffineLine_continuous x y) (hDense 0)
  intro t ht
  change q.eval t ≠ 0 at ht
  change MvPolynomial.aeval (line t) p ≠ 0
  rwa [← hEval]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A nonzero complex polynomial has path-connected nonvanishing
locus in every nonempty open convex subset of the coordinate space. -/
theorem complexPolynomial_nonvanishing_inter_convex_isPathConnected (p : MvPolynomial I ℂ)
    (hNonempty : {z : I → ℂ | MvPolynomial.aeval z p ≠ 0}.Nonempty)
    {U : Set (I → ℂ)} (hConv : Convex ℝ U) (hOpen : IsOpen U) (hU : U.Nonempty) :
    IsPathConnected ({z : I → ℂ | MvPolynomial.aeval z p ≠ 0} ∩ U) := by
  obtain ⟨x, hxU, hx⟩ := (complexPolynomial_nonvanishing_dense p hNonempty).inter_open_nonempty U hOpen hU
  refine ⟨x, ⟨hx, hxU⟩, ?_⟩
  intro y hy
  let l := complexAffineLine x y
  let q := complexPolynomialAlongLine p x y
  have h0 : l 0 = x := by funext i; simp [l, complexAffineLine]
  have h1 : l 1 = y := by funext i; simp [l, complexAffineLine]
  have hEval (t : ℂ) : q.eval t = MvPolynomial.aeval (l t) p := complexPolynomialAlongLine_eval p x y t
  have hq : q ≠ 0 := by
    intro h
    apply hx
    rw [← h0, ← hEval, h, Polynomial.eval_zero]
  let A : Set ℂ := {t | q.IsRoot t}
  let W : Set ℂ := l ⁻¹' U
  have hL := complexAffineLine_continuous x y
  have hW : IsOpen W := hOpen.preimage hL
  have hWConv : Convex ℝ W := by
    intro u hu v hv a b ha hb hab
    have hEq : l (a • u + b • v) = a • l u + b • l v := by
      funext i
      simp only [l, complexAffineLine, Complex.real_smul, Pi.add_apply, Pi.smul_apply]
      have hC : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
      linear_combination -(x i) * hC
    change l (a • u + b • v) ∈ U
    rw [hEq]
    exact hConv hu hv ha hb hab
  have hZero : (0 : ℂ) ∈ W \ A := by
    change l 0 ∈ U ∧ q.eval 0 ≠ 0
    rw [hEval, h0]
    exact ⟨hxU, hx⟩
  have hOne : (1 : ℂ) ∈ W \ A := by
    change l 1 ∈ U ∧ q.eval 1 ≠ 0
    rw [hEval, h1]
    exact ⟨hy.2, hy.1⟩
  have hDim : 1 < Module.rank ℝ ℂ := by rw [Complex.rank_real_complex]; norm_num
  have hPath := convex_isOpen_sdiff_countable_isPathConnected hDim hWConv hW ⟨0, hZero.1⟩
    (Polynomial.finite_setOfPred_isRoot hq).countable
  have hJoined := (hPath.joinedIn 0 hZero 1 hOne).map hL.continuousOn
  change JoinedIn (l '' (W \ A)) (l 0) (l 1) at hJoined
  rw [h0, h1] at hJoined
  apply hJoined.mono
  rintro _ ⟨t, ⟨htW, htA⟩, rfl⟩
  change q.eval t ≠ 0 at htA
  refine ⟨?_, htW⟩
  change MvPolynomial.aeval (l t) p ≠ 0
  rw [← hEval]
  exact htA

end

end Uniruledness.AbelianCover
