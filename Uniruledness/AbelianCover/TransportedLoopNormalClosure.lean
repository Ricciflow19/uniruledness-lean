import Uniruledness.AbelianCover.LoopFamilyBasepointTransport

/-! A loop can be tested for membership in a normal subgroup at a
fixed basepoint using any path to the loop. This is the form needed
for a family of disjoint surgery circles. -/

namespace Uniruledness.AbelianCover

open Function Path.Homotopic.Quotient
open scoped unitInterval

noncomputable section

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {a b : X}

/-- A loop closed at an external basepoint by a reference path. -/
def transportedLoop (r : Path a b) (p : Path b b) : FundamentalGroup X a :=
  FundamentalGroup.fromPath (mk ((r.trans p).trans r.symm))

/-- Transport along the constant reference path is the ordinary
change of a loop's endpoint by equality. -/
theorem transportedLoop_cast_refl {Z : Type*} [TopologicalSpace Z] {x y : Z}
    (h : y = x) (p : Path y y) :
    transportedLoop ((Path.refl x).cast rfl h) p = FundamentalGroup.fromPath (mk (p.cast h.symm h.symm)) := by
  subst y
  simp [transportedLoop, mk_trans, mk_symm]

/-- Basepoint transport by a path commutes with postcomposition. -/
theorem fundamentalGroup_map_transportedLoop (f : C(X, Y)) (r : Path a b) (p : Path b b) :
    FundamentalGroup.map f a (transportedLoop r p) =
      transportedLoop (r.map f.continuous) (p.map f.continuous) := by
  change FundamentalGroup.fromPath ((mk ((r.trans p).trans r.symm)).map f) = _
  rw [← mk_map, Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

/-- At the actual image basepoint the two map constructions agree. -/
theorem fundamentalGroup_mapOfEq_rfl (f : C(X, Y)) :
    FundamentalGroup.mapOfEq f (x := a) rfl = FundamentalGroup.map f a := by
  apply MonoidHom.ext
  intro x
  rw [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

/-- Transport of a loop also commutes with the induced map when the
destination basepoint is specified by a separate equality. -/
theorem fundamentalGroup_mapOfEq_transportedLoop (f : C(X, Y)) {y : Y} (h : f a = y)
    (r : Path a b) (p : Path b b) :
    FundamentalGroup.mapOfEq f h (transportedLoop r p) =
      transportedLoop ((r.map f.continuous).cast h.symm rfl) (p.map f.continuous) := by
  subst y
  rw [fundamentalGroup_mapOfEq_rfl]
  exact fundamentalGroup_map_transportedLoop f r p

/-- Two reference paths give conjugate transported classes. -/
theorem transportedLoop_conjugate (r s : Path a b) (p : Path b b) :
    let c := FundamentalGroup.fromPath (mk (r.trans s.symm))
    transportedLoop r p = c⁻¹ * transportedLoop s p * c := by
  intro c
  change FundamentalGroup.fromPath (mk ((r.trans p).trans r.symm)) =
    FundamentalGroup.fromPath
      ((mk (r.trans s.symm)).trans ((mk ((s.trans p).trans s.symm)).trans (mk (r.trans s.symm)).symm))
  apply congrArg FundamentalGroup.fromPath
  have hs : (mk s).symm.symm = mk s := by
    change mk s.symm.symm = mk s
    rw [Path.symm_symm]
  simp only [mk_trans, mk_symm, pathQuotient_symm_of_trans, hs]
  have hCancel {z : X} (q : Path.Homotopic.Quotient b z) :
      (mk s).symm.trans ((mk s).trans q) = q := by
    rw [← trans_assoc, symm_trans, refl_trans]
  simp only [trans_assoc, hCancel]

/-- Changing the reference path only conjugates the transported
loop, so its membership in a normal subgroup is unchanged. -/
theorem transportedLoop_mem_normal_iff (N : Subgroup (FundamentalGroup X a)) [N.Normal]
    (r s : Path a b) (p : Path b b) :
    transportedLoop r p ∈ N ↔ transportedLoop s p ∈ N := by
  have h (u v : Path a b) (hv : transportedLoop v p ∈ N) : transportedLoop u p ∈ N := by
    have he := transportedLoop_conjugate u v p
    rw [he]
    exact Subgroup.Normal.conj_mem' inferInstance _ hv _
  exact ⟨h s r, h r s⟩

/-- For a family of loops, the normal closure of the transported
classes is independent of all reference paths. -/
theorem normalClosure_transportedLoop_range_eq {ι : Type*} {x : ι → X}
    (r s : ∀ i, Path a (x i)) (p : ∀ i, Path (x i) (x i)) :
    Subgroup.normalClosure (Set.range (fun i => transportedLoop (r i) (p i))) =
      Subgroup.normalClosure (Set.range (fun i => transportedLoop (s i) (p i))) := by
  apply le_antisymm <;> apply Subgroup.normalClosure_le_normal
  · rintro _ ⟨i, rfl⟩
    exact (transportedLoop_mem_normal_iff _ (r i) (s i) (p i)).mpr (Subgroup.subset_normalClosure ⟨i, rfl⟩)
  · rintro _ ⟨i, rfl⟩
    exact (transportedLoop_mem_normal_iff _ (s i) (r i) (p i)).mpr (Subgroup.subset_normalClosure ⟨i, rfl⟩)

/-- A family of freely varying loops can be transported to a fixed
basepoint by extending its reference path along the moving basepoint. -/
theorem transportedLoop_eq_of_free_homotopy {Z : Type*} [TopologicalSpace Z]
    {f g : C(Z, X)} (H : f.Homotopy g) (z : Z) (p : Path z z) (r : Path a (f z)) :
    transportedLoop (r.trans (H.evalAt z)) (p.map g.continuous) =
      transportedLoop r (p.map f.continuous) := by
  let F : C(I × I, X) :=
    H.toContinuousMap.comp ⟨fun q => (q.1, p q.2), continuous_fst.prodMk (p.continuous.comp continuous_snd)⟩
  have hLoop := loopFamily_basepoint_conjugation_homotopic F
    (p.map f.continuous) (p.map g.continuous) (H.evalAt z)
    (fun t => H.apply_zero (p t)) (fun t => H.apply_one (p t))
    (fun t => congrArg (fun q => H (t, q)) p.source) (fun t => congrArg (fun q => H (t, q)) p.target)
  apply congrArg FundamentalGroup.fromPath
  have he := Path.Homotopic.Quotient.eq.mpr hLoop
  calc
    mk ((((r.trans (H.evalAt z)).trans (p.map g.continuous))).trans (r.trans (H.evalAt z)).symm) =
        ((mk r).trans (mk (((H.evalAt z).trans (p.map g.continuous)).trans (H.evalAt z).symm))).trans (mk r).symm := by
      simp [mk_trans, mk_symm, pathQuotient_symm_of_trans, trans_assoc]
    _ = mk ((r.trans (p.map f.continuous)).trans r.symm) := by rw [he, mk_trans, mk_trans, mk_symm]


end

end Uniruledness.AbelianCover
