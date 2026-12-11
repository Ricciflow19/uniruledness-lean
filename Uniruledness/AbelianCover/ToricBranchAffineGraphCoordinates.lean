import Uniruledness.AbelianCover.ToricBranchAffineRegularLocus
import Uniruledness.AbelianCover.ToricBranchGraphFiberProduct

/-!
# Comparing graph coordinates with the affine toric complement
-/

namespace Uniruledness.AbelianCover

open Set Path.Homotopic.Quotient

noncomputable section

private abbrev B := Fin 2 → ℂ
private abbrev V := Fin 3 → ℂ

private def affineGraphBase (v : V) : B := v ∘ (Fin.castSucc : Fin 2 → Fin 3)
private def affineGraphVector (v : B) (w : ℂ) : V := ![v 0, v 1, w]

private theorem affineGraphBase_vector (v : B) (w : ℂ) :
    affineGraphBase (affineGraphVector v w) = v := by
  funext i
  fin_cases i <;> rfl

private theorem affineGraphVector_coordinates (v : V) : affineGraphVector (affineGraphBase v) (v 2) = v := by
  funext i
  fin_cases i <;> rfl

private theorem affineGraphBase_continuous : Continuous affineGraphBase :=
  continuous_pi fun _ => continuous_apply _

private theorem affineGraphVector_continuous : Continuous (fun p : B × ℂ => affineGraphVector p.1 p.2) := by
  apply continuous_pi
  intro i
  fin_cases i
  · change Continuous (fun p : B × ℂ => p.1 0)
    exact (continuous_apply 0).comp continuous_fst
  · change Continuous (fun p : B × ℂ => p.1 1)
    exact (continuous_apply 1).comp continuous_fst
  · change Continuous (fun p : B × ℂ => p.2)
    exact continuous_snd

private theorem affineGraphVector_mem_complement_iff (v : B) (w : ℂ) :
    affineGraphVector v w ∈ toricBranchAffineComplement ↔ ∀ i, w ≠ toricBranchGraphHeight v i := by
  change (∀ i, MvPolynomial.aeval (affineGraphVector v w) (hBranchPolynomialSection ℂ 2 i) ≠ 0) ↔ _
  apply forall_congr'
  intro i
  rw [affineGraphVector, toricBranchGraphHeight_affine_branch_value, sub_ne_zero]

def toricBranchAffineFromGraph : C(ToricBranchGraphComplement, toricBranchAffineComplement) :=
  ⟨fun q => ⟨affineGraphVector q.val.1 q.val.2, (affineGraphVector_mem_complement_iff _ _).mpr q.property⟩,
    (affineGraphVector_continuous.comp continuous_subtype_val).subtype_mk _⟩

def toricBranchAffineToGraph : C(toricBranchAffineComplement, ToricBranchGraphComplement) :=
  ⟨fun v => ⟨(affineGraphBase v.val, v.val 2), (affineGraphVector_mem_complement_iff _ _).mp
    ((affineGraphVector_coordinates v.val).symm ▸ v.property)⟩, by
      apply Continuous.subtype_mk
      exact (affineGraphBase_continuous.prodMk (continuous_apply 2)).comp continuous_subtype_val⟩

theorem toricBranchAffineToGraph_fromGraph (q : ToricBranchGraphComplement) :
    toricBranchAffineToGraph (toricBranchAffineFromGraph q) = q := by
  apply Subtype.ext
  exact Prod.ext (affineGraphBase_vector _ _) rfl

theorem toricBranchAffineFromGraph_toGraph (v : toricBranchAffineComplement) :
    toricBranchAffineFromGraph (toricBranchAffineToGraph v) = v :=
  Subtype.ext (affineGraphVector_coordinates v.val)

private theorem affineGraphRegular_mem (q : ToricBranchGraphRegularComplement) :
    toricBranchAffineFromGraph (toricBranchGraphRegularInclusion q) ∈ toricBranchAffineRegularLocus := by
  apply (toricBranchAffineDiscriminant_nonzero_iff _).mpr
  change Function.Injective (toricBranchGraphHeight (affineGraphBase
    (affineGraphVector q.val.1.val q.val.2)))
  rw [affineGraphBase_vector]
  exact q.val.1.property

def toricBranchAffineRegularFromGraph :
    C(ToricBranchGraphRegularComplement, toricBranchAffineRegularLocus) :=
  ⟨fun q => ⟨toricBranchAffineFromGraph (toricBranchGraphRegularInclusion q), affineGraphRegular_mem q⟩,
    (toricBranchAffineFromGraph.continuous.comp toricBranchGraphRegularInclusion.continuous)
      .subtype_mk affineGraphRegular_mem⟩

def toricBranchAffineRegularToGraph :
    C(toricBranchAffineRegularLocus, ToricBranchGraphRegularComplement) :=
  ⟨fun v => ⟨(⟨affineGraphBase v.val.val, (toricBranchAffineDiscriminant_nonzero_iff _).mp v.property⟩,
    v.val.val 2), (toricBranchAffineToGraph v.val).property⟩, by
    apply Continuous.subtype_mk
    have h := continuous_subtype_val.comp (toricBranchAffineToGraph.continuous.comp
      (continuous_subtype_val : Continuous (Subtype.val : toricBranchAffineRegularLocus → toricBranchAffineComplement)))
    exact ((continuous_fst.comp h).subtype_mk _).prodMk (continuous_snd.comp h)⟩

theorem toricBranchAffineRegularToGraph_fromGraph (q : ToricBranchGraphRegularComplement) :
    toricBranchAffineRegularToGraph (toricBranchAffineRegularFromGraph q) = q := by
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    change affineGraphBase (affineGraphVector q.val.1.val q.val.2) = q.val.1.val
    exact affineGraphBase_vector _ _
  · rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 20000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every graph-complement loop based at a regular point is represented by a regular loop. -/
theorem toricBranchGraphRegularInclusion_loops_surjective
    (o : ToricBranchGraphRegularComplement)
    (p : Path (toricBranchGraphRegularInclusion o) (toricBranchGraphRegularInclusion o)) :
    ∃ q : Path o o, (q.map toricBranchGraphRegularInclusion.continuous).Homotopic p := by
  let a := toricBranchAffineRegularFromGraph o
  let f : C(toricBranchAffineRegularLocus, toricBranchAffineComplement) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let P : Path a.val a.val := p.map toricBranchAffineFromGraph.continuous
  obtain ⟨g, hg⟩ := toricBranchAffineRegularLocus_fundamentalGroup_surjective a
    (FundamentalGroup.fromPath (mk P))
  obtain ⟨q, hq⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have hQP : (q.map f.continuous).Homotopic P := by
    apply Path.Homotopic.Quotient.eq.mp
    change mk q = FundamentalGroup.toPath g at hq
    rw [mk_map, hq]
    exact congrArg FundamentalGroup.toPath hg
  let o' := toricBranchAffineRegularToGraph a
  have ho : o = o' := (toricBranchAffineRegularToGraph_fromGraph o).symm
  let Q := (q.map toricBranchAffineRegularToGraph.continuous).cast ho ho
  refine ⟨Q, ?_⟩
  let incl := toricBranchGraphRegularInclusion
  have hMap := (hQP.map toricBranchAffineToGraph).pathCast (congrArg incl ho) (congrArg incl ho)
  have hQ : Q.map incl.continuous =
      ((q.map f.continuous).map toricBranchAffineToGraph.continuous).cast (congrArg incl ho) (congrArg incl ho) :=
    DFunLike.ext _ _ (fun _ => rfl)
  have hP : (P.map toricBranchAffineToGraph.continuous).cast (congrArg incl ho) (congrArg incl ho) = p := by
    apply DFunLike.ext
    intro t
    change toricBranchAffineToGraph (toricBranchAffineFromGraph (p t)) = p t
    exact toricBranchAffineToGraph_fromGraph (p t)
  rwa [← hQ, hP] at hMap

end

end Uniruledness.AbelianCover
