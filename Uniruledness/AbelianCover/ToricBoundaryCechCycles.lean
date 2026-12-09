import Uniruledness.AbelianCover.ToricBoundarySectionDimensions
import Uniruledness.AbelianCover.ToricLogResidueCechLinear

/-!
# Compatible boundary cochains in Laurent coordinates
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

private theorem cechRays_singleton (i : MaximalChart) :
    cechCommonRays ({i} : Finset MaximalChart) = chartFacets i := by
  ext a
  simp

private theorem cechRays_pair_mem {i j : MaximalChart} {a : Fin 6}
    (hi : a ∈ chartFacets i) (hj : a ∈ chartFacets j) : a ∈ cechCommonRays {i, j} := by
  simp [hi, hj]

private def boundaryCechExpansion (d : InvariantDivisor) (c : ToricBoundaryCechZero K)
    (a : Fin 6) (i : BoundaryChart a) : TorusRing K :=
  boundarySectionOnTorus K d i.val _ a (c i.val ⟨a, by simpa using i.property⟩)

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
/-- A boundary zero-cochain is a cocycle exactly when on each ray its
Laurent expansions agree on the charts containing that ray. -/
theorem toricBoundaryCechZero_closed_iff (d : InvariantDivisor) (c : ToricBoundaryCechZero K) :
    toricBoundaryCechDZero K d c = 0 ↔
      ∀ a : Fin 6, ∀ i j : BoundaryChart a, boundaryCechExpansion K d c a i = boundaryCechExpansion K d c a j := by
  change toricBoundaryCechDifferentialZero K d c = 0 ↔ _
  constructor
  · intro h a i j
    let b : cechCommonRays ({i.val, j.val} : Finset MaximalChart) :=
      ⟨a, cechRays_pair_mem i.property j.property⟩
    have hE := toricBoundaryCechDifferentialZero_toTorus K d c i.val j.val b
    simp only [h, Pi.zero_apply, map_zero] at hE
    change 0 = boundaryCechExpansion K d c a j - boundaryCechExpansion K d c a i at hE
    exact (sub_eq_zero.mp hE.symm).symm
  · intro h
    funext i j a
    apply boundarySectionOnTorus_injective K d i _ a.val
    simp only [toricBoundaryCechDifferentialZero_toTorus, Pi.zero_apply, map_zero]
    exact sub_eq_zero.mpr (h a.val ⟨i, mem_cechCommonRays.mp a.property i (by simp)⟩
      ⟨j, mem_cechCommonRays.mp a.property j (by simp)⟩).symm

private def boundaryAnchor (a : Fin 6) : BoundaryChart a :=
  ⟨(exists_maximalChart_ray a).choose, (exists_maximalChart_ray a).choose_spec⟩

private theorem boundaryCechExpansion_mem (d : InvariantDivisor) (c : ToricBoundaryCechZero K)
    (a : Fin 6) (i : BoundaryChart a) : boundaryCechExpansion K d c a i ∈
      Set.range (boundarySectionOnTorus K d i.val (chartFacets i.val) a) := by
  rw [← cechRays_singleton i.val]
  exact ⟨c i.val ⟨a, by simpa using i.property⟩, rfl⟩

private theorem boundarySectionOnTorus_smul (d : InvariantDivisor) (i : MaximalChart)
    (s : Finset (Fin 6)) (a : Fin 6) (t : K) (x : BoundaryFaceRing K s a) :
    boundarySectionOnTorus K d i s a (t • x) = t • boundarySectionOnTorus K d i s a x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | single m c => simp only [AddMonoidAlgebra.smul_single', boundarySectionOnTorus_single]

set_option maxHeartbeats 4200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The kernel of the first boundary differential is the product of the
compatible Laurent section spaces of the six invariant boundaries. -/
def toricBoundaryCechCyclesEquiv (k : ℤ) (hk : 0 ≤ k) :
    (toricBoundaryCechDZero K (liftCoordinates ⟨0, 0, -k⟩)).ker ≃ₗ[K]
      (∀ a : Fin 6, toricBoundaryLaurentSpace K k a) := by
  let d := liftCoordinates ⟨0, 0, -k⟩
  let e₀ := toricBoundaryCechDZero K d
  let enc : e₀.ker →ₗ[K] (∀ a : Fin 6, toricBoundaryLaurentSpace K k a) :=
    { toFun := fun c a => ⟨boundaryCechExpansion K d c a (boundaryAnchor a),
        (mem_toricBoundaryLaurentSpace_iff K k hk a _).mpr fun i => by
          rw [(toricBoundaryCechZero_closed_iff K d c).mp c.property a (boundaryAnchor a) i]
          exact boundaryCechExpansion_mem K d c a i⟩
      map_add' := fun c b => funext fun a => Subtype.ext (map_add (boundarySectionOnTorus K d _ _ a) _ _)
      map_smul' := fun r c => funext fun a => Subtype.ext (by
        change boundarySectionOnTorus K d _ _ a (r • _) = r • boundarySectionOnTorus K d _ _ a _
        exact boundarySectionOnTorus_smul K d _ _ a r _) }
  refine LinearEquiv.ofBijective enc ⟨?_, ?_⟩
  · intro c b he
    apply Subtype.ext
    funext i a
    let j : BoundaryChart a.val := ⟨i, mem_cechCommonRays.mp a.property i (by simp)⟩
    apply boundarySectionOnTorus_injective K d i _ a.val
    change boundaryCechExpansion K d c a.val j = boundaryCechExpansion K d b a.val j
    have h := congrArg (fun f => (f a.val : TorusRing K)) he
    have hc := (toricBoundaryCechZero_closed_iff K d c).mp c.property a.val (boundaryAnchor a.val) j
    have hb := (toricBoundaryCechZero_closed_iff K d b).mp b.property a.val (boundaryAnchor a.val) j
    exact hc.symm.trans (h.trans hb)
  · intro f
    have hLocal (i : MaximalChart) (a : cechCommonRays ({i} : Finset MaximalChart)) :
        ∃ x, boundarySectionOnTorus K d i (cechCommonRays {i}) a.val x = (f a.val : TorusRing K) := by
      let b : Fin 6 := a.val
      have hRange : (f b : TorusRing K) ∈ Set.range (boundarySectionOnTorus K d i (chartFacets i) b) :=
        (mem_toricBoundaryLaurentSpace_iff K k hk b _).mp (f b).property
        ⟨i, mem_cechCommonRays.mp a.property i (by simp)⟩
      have he := congrArg (fun s => Set.range (boundarySectionOnTorus K d i s b)) (cechRays_singleton i)
      rw [← he] at hRange
      exact hRange
    choose c hc using hLocal
    have hker : c ∈ e₀.ker := (toricBoundaryCechZero_closed_iff K d c).mpr fun a i j =>
      (hc i.val ⟨a, by simpa using i.property⟩).trans (hc j.val ⟨a, by simpa using j.property⟩).symm
    exact ⟨⟨c, hker⟩, funext fun a => Subtype.ext (hc (boundaryAnchor a).val ⟨a, by simp [(boundaryAnchor a).property]⟩)⟩

private theorem toricBoundaryLaurentSpace_finite (k : ℤ) (a : Fin 6) :
    Module.Finite K (toricBoundaryLaurentSpace K k a) := by
  classical
  let s : Set Character := if a = 0 ∨ k = 0 then {0} else ∅
  have hs : s.Finite := by
    by_cases h : a = 0 ∨ k = 0 <;> simp [s, h]
  letI := hs.fintype
  exact Module.Finite.of_surjective
    (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) s).symm.toLinearMap
    (AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) s).symm.surjective

theorem toricBoundaryCechCycles_finrank (k : ℤ) (hk : 0 ≤ k) :
    Module.finrank K (toricBoundaryCechDZero K (liftCoordinates ⟨0, 0, -k⟩)).ker =
      if k = 0 then 6 else 1 := by
  letI (a : Fin 6) : Module.Finite K (toricBoundaryLaurentSpace K k a) :=
    toricBoundaryLaurentSpace_finite K k a
  rw [(toricBoundaryCechCyclesEquiv K k hk).finrank_eq, Module.finrank_pi_fintype]
  simp_rw [toricBoundaryLaurentSpace_finrank]
  by_cases h : k = 0 <;> simp [h]

end

end Uniruledness.AbelianCover
