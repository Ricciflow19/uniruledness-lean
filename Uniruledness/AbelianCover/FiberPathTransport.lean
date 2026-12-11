import Uniruledness.AbelianCover.CommonPointOpenCoverLoops
import Uniruledness.AbelianCover.LocalProductFiberTransport

/-!
# Transport of fiber loops along paths covered by product charts
-/

namespace Uniruledness.AbelianCover

open Set unitInterval Path.Homotopic.Quotient

noncomputable section

variable {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]

/-- Product charts for a projection, with fibers modeled on subsets of a fixed space. -/
def HasFiberProductCharts (π : C(E, B)) (F : Type*) [TopologicalSpace F] : Prop :=
  ∀ b : B, ∃ (U : Set B) (D : Set F), IsOpen U ∧ b ∈ U ∧
    ∃ e : (U × D) ≃ₜ {x : E // π x ∈ U}, ∀ z, π (e z).val = z.1.val

private def transportLoop {a b : E} (p : Path.Homotopic.Quotient a b)
    (l : Path.Homotopic.Quotient b b) : Path.Homotopic.Quotient a a :=
  (p.trans l).trans p.symm

private theorem pathQuotient_symm_trans {a b c : E}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  have hCancel : (q.symm.trans p.symm).trans (p.trans q) = refl c := by
    rw [trans_assoc, ← trans_assoc p.symm p q, symm_trans, refl_trans, symm_trans]
  calc
    _ = ((q.symm.trans p.symm).trans (p.trans q)).trans (p.trans q).symm := by
      rw [hCancel, refl_trans]
    _ = _ := by rw [trans_assoc, trans_symm, trans_refl]

private theorem transportLoop_trans {a b c : E} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) (l : Path.Homotopic.Quotient c c) :
    transportLoop (p.trans q) l = transportLoop p (transportLoop q l) := by
  simp only [transportLoop, pathQuotient_symm_trans, trans_assoc]

private theorem isFiberPathClass_cast {π : C(E, B)} {a a' : E}
    {l : Path.Homotopic.Quotient a a} (ha : a' = a) (hl : IsFiberPathClass π l) :
    IsFiberPathClass π (l.cast ha ha) := by
  subst a'
  simpa using hl

private theorem transportLoop_cast_terminal {a b b' : E} (p : Path a b) (hb : b' = b)
    (l : Path.Homotopic.Quotient b b) :
    transportLoop (mk (p.cast rfl hb)) (l.cast hb hb) = transportLoop (mk p) l := by
  subst b'
  simp

private theorem isFiberPathClass_transport_constant {π : C(E, B)} {a b : E}
    (p : Path a b) (hp : ∀ t, p t = a) (l : Path.Homotopic.Quotient b b)
    (hl : IsFiberPathClass π l) : IsFiberPathClass π (transportLoop (mk p) l) := by
  have h : b = a := p.target.symm.trans (hp 1)
  subst b
  have hp' : p = Path.refl a := DFunLike.ext _ _ hp
  have hRefl : (refl a).symm = refl a := by
    change mk (Path.refl a).symm = mk (Path.refl a)
    rw [Path.refl_symm]
  simpa only [hp', transportLoop, mk_refl, refl_trans, hRefl, trans_refl] using hl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Conjugating a fiber loop along a path in a locally product projection
gives a class represented in the initial fiber. -/
theorem fiberPathClass_conjugation_of_fiberProductCharts (π : C(E, B))
    (hAtlas : HasFiberProductCharts π F) {a b : E} (p : Path a b)
    (l : Path.Homotopic.Quotient b b) (hl : IsFiberPathClass π l) :
    IsFiberPathClass π (((mk p).trans l).trans (mk p).symm) := by
  classical
  choose U D hOpen hPoint e he using hAtlas
  let V (x : B) : Set I := (π ∘ p) ⁻¹' U x
  have hV : univ ⊆ ⋃ x, V x := fun t _ => mem_iUnion.mpr ⟨π (p t), hPoint _⟩
  obtain ⟨t, hZero, hMono, ⟨n, hLast⟩, hCells⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun x => (hOpen x).preimage (π.continuous.comp p.continuous)) hV
  choose k hk using hCells
  let seg (j : ℕ) := p.subpath (t j) (t (j + 1))
  have hSeg (j : ℕ) (s : I) : π (seg j s) ∈ U (k j) := by
    have hRange := mem_range_self s (f := seg j)
    change seg j s ∈ range (p.subpath (t j) (t (j + 1))) at hRange
    rw [Path.range_subpath_of_le _ _ _ (hMono (Nat.le_succ j))] at hRange
    obtain ⟨v, hv, hEq⟩ := hRange
    exact congrArg π hEq ▸ hk j hv
  let pref (j : ℕ) : Path a (p (t j)) := (p.subpath 0 (t j)).cast p.source.symm rfl
  have hStep (j : ℕ) : (mk (pref j)).trans (mk (seg j)) = mk (pref (j + 1)) := by
    simpa only [pref, seg, Path.cast_rfl_rfl] using
      pathQuotient_cast_subpath_trans p 0 (t j) (t (j + 1)) p.source.symm rfl rfl
  have hAll (j : ℕ) (q : Path.Homotopic.Quotient (p (t j)) (p (t j)))
      (hq : IsFiberPathClass π q) : IsFiberPathClass π (transportLoop (mk (pref j)) q) := by
    induction j with
    | zero =>
      apply isFiberPathClass_transport_constant _ _ _ hq
      intro s
      change p (Icc.convexComb 0 (t 0) s) = a
      rw [hZero, Icc.convexComb_eq, p.source]
    | succ j ih =>
      rw [← hStep j, transportLoop_trans]
      exact ih _ (localProduct_conjugation_isFiberPathClass π (e (k j))
        (he (k j)) (seg j) (hSeg j) q hq)
  have hn : t n = 1 := hLast n le_rfl
  have hb : p (t n) = b := (congrArg p hn).trans p.target
  have hEnd : pref n = p.cast rfl hb := by
    apply DFunLike.ext
    intro s
    change p (Icc.convexComb 0 (t n) s) = p s
    rw [hn, Icc.convexComb_zero_one]
  have h := hAll n (l.cast hb hb) (isFiberPathClass_cast hb hl)
  rwa [hEnd, transportLoop_cast_terminal] at h

private theorem trans_stays {S : Set E} {a b c : E} (p : Path a b) (q : Path b c)
    (hp : ∀ t, p t ∈ S) (hq : ∀ t, q t ∈ S) (t : I) : (p.trans q) t ∈ S := by
  rw [Path.trans_apply]
  split_ifs <;> first | exact hp _ | exact hq _

private def fiberLoopSubgroup (π : C(E, B)) (o : E) : Subgroup (FundamentalGroup E o) where
  carrier := {g | IsFiberPathClass π (FundamentalGroup.toPath g)}
  one_mem' := ⟨Path.refl o, rfl, fun _ => rfl⟩
  mul_mem' := by
    rintro g h ⟨p, hp, hπp⟩ ⟨q, hq, hπq⟩
    refine ⟨q.trans p, ?_, fun t => ?_⟩
    · rw [mk_trans, hp, hq]
      rfl
    · exact trans_stays (S := {a | π a = π o}) q p hπq hπp t
  inv_mem' := by
    rintro g ⟨p, hp, hπp⟩
    refine ⟨p.symm, ?_, fun t => hπp (σ t)⟩
    rw [mk_symm, hp]
    rfl

private theorem sectionFiber_segment_label {a b x y o : E}
    (r : Path.Homotopic.Quotient o a) (s : Path.Homotopic.Quotient a b)
    (u : Path.Homotopic.Quotient a x) (v : Path.Homotopic.Quotient b y)
    (p : Path.Homotopic.Quotient x y) :
    (((r.trans u).trans p).trans ((r.trans s).trans v).symm) =
      transportLoop r (((u.trans p).trans v.symm).trans s.symm) := by
  simp only [transportLoop, pathQuotient_symm_trans, trans_assoc]

/-- The loop obtained by lifting the projection of a based loop through a section. -/
def sectionProjectedLoop (π : C(E, B)) (s : C(B, E)) {o : E} (ho : s (π o) = o)
    (p : Path o o) : Path o o :=
  ((p.map π.continuous).map s.continuous).cast ho.symm ho.symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 37000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a locally product projection with path-connected fibers, a loop differs from
its lift by a section by a class represented entirely in its initial fiber. -/
theorem fiberPathClass_difference_sectionProjectedLoop (π : C(E, B))
    (hAtlas : HasFiberProductCharts π F) (s : C(B, E)) (hs : Function.RightInverse s π)
    (hConn : ∀ x : B, IsPathConnected (π ⁻¹' {x})) {o : E} (ho : s (π o) = o)
    (p : Path o o) : IsFiberPathClass π ((mk p).trans (mk (sectionProjectedLoop π s ho p)).symm) := by
  classical
  let α := sectionProjectedLoop π s ho p
  have hLocalCharts := hAtlas
  choose U D hOpen hPoint e he using hLocalCharts
  let V (x : B) : Set I := (π ∘ p) ⁻¹' U x
  have hV : univ ⊆ ⋃ x, V x := fun t _ => mem_iUnion.mpr ⟨π (p t), hPoint _⟩
  obtain ⟨t, hZero, hMono, ⟨n, hLast⟩, hCells⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun x => (hOpen x).preimage (π.continuous.comp p.continuous)) hV
  choose k hk using hCells
  let pref (j : ℕ) : Path o (α (t j)) := (α.subpath 0 (t j)).cast α.source.symm rfl
  have hα (v : I) : π (α v) = π (p v) := hs _
  let entry (j : ℕ) := (hConn (π (p (t j)))).joinedIn (α (t j)) (hα _) (p (t j)) rfl
  let u (j : ℕ) : Path (α (t j)) (p (t j)) :=
    if h : α (t j) = p (t j) then (Path.refl (p (t j))).cast h rfl else (entry j).somePath
  have hU (j : ℕ) (v : I) : π (u j v) = π (p (t j)) := by
    by_cases h : α (t j) = p (t j)
    · simp [u, h]
    · exact (show (u j v) ∈ π ⁻¹' {π (p (t j))} from by
        simpa [u, h] using (entry j).somePath_mem v)
  let r (j : ℕ) : Path o (p (t j)) := (pref j).trans (u j)
  have hStart (v : I) : r 0 v = o := by
    have hEq : α (t 0) = p (t 0) := by rw [hZero, α.source, p.source]
    rw [show r 0 = (pref 0).trans (u 0) from rfl, Path.trans_apply]
    split_ifs
    · change α (Icc.convexComb 0 (t 0) _) = o
      rw [hZero, Icc.convexComb_eq, α.source]
    · simp [u, hEq, hZero, p.source]
  have hCell (j : ℕ) : IsFiberPathClass π
      ((mk (((r j).trans (p.subpath (t j) (t (j + 1)))).trans (r (j + 1)).symm))) := by
    let P := p.subpath (t j) (t (j + 1))
    let S := α.subpath (t j) (t (j + 1))
    let Q := ((u j).trans P).trans (u (j + 1)).symm
    let W : Set E := π ⁻¹' U (k j)
    have hP (v : I) : P v ∈ W := by
      have hR := mem_range_self v (f := P)
      change P v ∈ range (p.subpath (t j) (t (j + 1))) at hR
      rw [Path.range_subpath_of_le _ _ _ (hMono (Nat.le_succ j))] at hR
      obtain ⟨w, hw, heq⟩ := hR
      exact heq ▸ hk j hw
    have hS (v : I) : S v ∈ W := by
      change π (α (Icc.convexComb (t j) (t (j + 1)) v)) ∈ U (k j)
      rw [hα]
      exact hP v
    have hQ (v : I) : Q v ∈ W := by
      apply trans_stays _ _
      · refine trans_stays _ _ ?_ hP
        intro w
        change π (u j w) ∈ U (k j)
        rw [hU]
        exact hk j ⟨le_rfl, hMono (Nat.le_succ j)⟩
      · intro w
        change π (u (j + 1) (σ w)) ∈ U (k j)
        rw [hU]
        exact hk j ⟨hMono (Nat.le_succ j), le_rfl⟩
    let S' := ((Path.refl (α (t j))).trans S).trans (Path.refl (α (t (j + 1))))
    have hS' (v : I) : S' v ∈ W := by
      apply trans_stays _ _
      · refine trans_stays _ _ ?_ hS
        intro w
        change π (α (t j)) ∈ U (k j)
        rw [hα]
        exact hk j ⟨le_rfl, hMono (Nat.le_succ j)⟩
      · intro w
        change π (α (t (j + 1))) ∈ U (k j)
        rw [hα]
        exact hk j ⟨hMono (Nat.le_succ j), le_rfl⟩
    have hProj (v : I) : π (Q v) = π (S' v) := by
      simp only [Q, S', Path.trans_apply, Path.symm_apply, Function.comp_apply]
      split_ifs
      · rw [hU, Path.refl_apply, hα]
      · exact (hα _).symm
      · rw [hU, Path.refl_apply, hα]
    have hPref : (mk (pref j)).trans (mk S) = mk (pref (j + 1)) := by
      simpa only [pref, S, Path.cast_rfl_rfl] using
        pathQuotient_cast_subpath_trans α 0 (t j) (t (j + 1)) α.source.symm rfl rfl
    have hLocal : IsFiberPathClass π ((mk Q).trans (mk S).symm) := by
      have h := localProduct_path_difference_isFiberPathClass π (e (k j)) (he (k j)) Q S' hQ hS' hProj
      simpa only [S', mk_trans, mk_refl, refl_trans, trans_refl] using h
    have hGlobal := fiberPathClass_conjugation_of_fiberProductCharts π hAtlas (pref j) _ hLocal
    change IsFiberPathClass π (transportLoop (mk (pref j)) ((mk Q).trans (mk S).symm)) at hGlobal
    simp only [r, mk_trans, mk_symm, ← hPref, sectionFiber_segment_label]
    simpa only [Q, mk_trans, mk_symm] using hGlobal
  have hn : t n = 1 := hLast n le_rfl
  let hEnd := (congrArg p hn).trans p.target
  have hR : (r n).cast rfl hEnd.symm = α.trans (Path.refl o) := by
    have hEq : α (t n) = p (t n) := by rw [hn, α.target, p.target]
    apply DFunLike.ext
    intro v
    simp only [r, Path.cast_coe, Path.trans_apply]
    split_ifs
    · change α (Icc.convexComb 0 (t n) _) = α _
      rw [hn, Icc.convexComb_zero_one]
    · simp [u, hEq, hn, p.target]
  have h := basedPath_subdivision_transports_mem_subgroup p t n hZero hn r hStart
    (fiberLoopSubgroup π o) (fun j _ => hCell j)
  change IsFiberPathClass π (mk (p.trans ((r n).cast rfl hEnd.symm).symm)) at h
  simpa only [hR, mk_trans, mk_symm, mk_refl, trans_refl] using h

end

end Uniruledness.AbelianCover
