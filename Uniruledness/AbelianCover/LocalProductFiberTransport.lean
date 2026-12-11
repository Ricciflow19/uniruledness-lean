import Uniruledness.AbelianCover.ProductPathFiberTransport

/-!
# Fiber loops in local product coordinates
-/

namespace Uniruledness.AbelianCover

open Set unitInterval Path.Homotopic.Quotient

noncomputable section

variable {E B F : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace F]

/-- A based path class has a representative contained in the fiber of its basepoint. -/
def IsFiberPathClass (π : C(E, B)) {a : E} (l : Path.Homotopic.Quotient a a) : Prop :=
  ∃ p : Path a a, mk p = l ∧ ∀ t, π (p t) = π a

private def pathInSubtype {S : Set E} {a b : S} (p : Path a.val b.val)
    (hp : ∀ t, p t ∈ S) : Path a b where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private theorem image_vertical_isFiberPathClass {U : Set B} (π : C(E, B))
    (f : C(U × F, E)) (hf : ∀ x, π (f x) = x.1.val) (x : U) {y : F}
    (q : Path.Homotopic.Quotient y y) :
    IsFiberPathClass π ((Path.Homotopic.prod (refl x) q).map f) := by
  induction q using Path.Homotopic.Quotient.ind with
  | mk p =>
    let u : Path (x, y) (x, y) := (Path.refl x).prod p
    refine ⟨u.map f.continuous, ?_, ?_⟩
    · rfl
    · intro t
      exact (hf (u t)).trans (hf (x, y)).symm

private theorem cast_pathDifference {a b a' b' : E} (p q : Path a b)
    (ha : a' = a) (hb : b' = b) :
    (((mk (p.cast ha hb)).trans (mk (q.cast ha hb)).symm)).cast ha.symm ha.symm =
      (mk p).trans (mk q).symm := by
  subst a'
  subst b'
  simp

private theorem cast_pathConjugation {a b a' b' : E} (p : Path a b) (q : Path b b)
    (ha : a' = a) (hb : b' = b) :
    (((mk (p.cast ha hb)).trans (mk (q.cast hb hb))).trans (mk (p.cast ha hb)).symm).cast
      ha.symm ha.symm = ((mk p).trans (mk q)).trans (mk p).symm := by
  subst a'
  subst b'
  simp

variable {U : Set B} (π : C(E, B))
variable (e : (U × F) ≃ₜ {a : E // π a ∈ U})

private def localProductInclusion : C(U × F, E) :=
  ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩

set_option maxHeartbeats 9000000 in
private theorem pathInLocalProduct_image {a b : U × F}
    (p : Path (e a).val (e b).val) (hp : ∀ t, π (p t) ∈ U) :
    ∃ q : Path a b, q.map (localProductInclusion π e).continuous = p := by
  let lifted : Path (e a) (e b) := pathInSubtype (a := e a) (b := e b) p hp
  let q := (lifted.map e.symm.continuous).cast (e.symm_apply_apply a).symm
    (e.symm_apply_apply b).symm
  refine ⟨q, ?_⟩
  apply DFunLike.ext
  intro t
  change (e (e.symm (lifted t))).val = p t
  rw [e.apply_symm_apply]
  rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Inside a product chart, two paths with identical projections differ by a fiber loop. -/
theorem localProduct_path_difference_isFiberPathClass
    (he : ∀ x, π (e x).val = x.1.val) {a b : E}
    (p q : Path a b) (hp : ∀ t, π (p t) ∈ U) (hq : ∀ t, π (q t) ∈ U)
    (hpq : ∀ t, π (p t) = π (q t)) :
    IsFiberPathClass π ((mk p).trans (mk q).symm) := by
  let A := e.symm ⟨a, p.source ▸ hp 0⟩
  let C := e.symm ⟨b, p.target ▸ hp 1⟩
  have ha : (e A).val = a := congrArg Subtype.val (e.apply_symm_apply _)
  have hb : (e C).val = b := congrArg Subtype.val (e.apply_symm_apply _)
  let P := p.cast ha hb
  let Q := q.cast ha hb
  obtain ⟨u, hu⟩ := pathInLocalProduct_image π e P hp
  obtain ⟨v, hv⟩ := pathInLocalProduct_image π e Q hq
  let f := localProductInclusion π e
  have hπ (t : I) : (u t).1 = (v t).1 := by
    apply Subtype.ext
    rw [← he, ← he]
    have hu' := DFunLike.congr_fun hu t
    have hv' := DFunLike.congr_fun hv t
    change (e (u t)).val = p t at hu'
    change (e (v t)).val = q t at hv'
    rw [hu', hv', hpq]
  have hProj : Path.Homotopic.projLeft (mk u) = Path.Homotopic.projLeft (mk v) := by
    apply congrArg mk
    exact DFunLike.ext _ _ hπ
  have h := productPath_difference_in_initial_fiber (x := A.1) (x' := C.1)
    (y := A.2) (y' := C.2) (mk u) (mk v) hProj
  have hFiber := image_vertical_isFiberPathClass π f he A.1
    ((Path.Homotopic.projRight (mk u)).trans (Path.Homotopic.projRight (mk v)).symm)
  rw [← h, productPath_map_trans, productPath_map_symm, ← mk_map, ← mk_map, hu, hv] at hFiber
  obtain ⟨r, hr, hπr⟩ := hFiber
  refine ⟨r.cast ha.symm ha.symm, ?_, fun t => ?_⟩
  · exact (congrArg (fun l => l.cast ha.symm ha.symm) hr).trans (cast_pathDifference p q ha hb)
  · exact (hπr t).trans (congrArg π ha)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A fiber loop can be carried backwards along any path inside a product chart. -/
theorem localProduct_conjugation_isFiberPathClass
    (he : ∀ x, π (e x).val = x.1.val) {a b : E}
    (p : Path a b) (hp : ∀ t, π (p t) ∈ U) (q : Path.Homotopic.Quotient b b)
    (hq : IsFiberPathClass π q) : IsFiberPathClass π (((mk p).trans q).trans (mk p).symm) := by
  obtain ⟨r, rfl, hr⟩ := hq
  let A := e.symm ⟨a, p.source ▸ hp 0⟩
  let C := e.symm ⟨b, p.target ▸ hp 1⟩
  have ha : (e A).val = a := congrArg Subtype.val (e.apply_symm_apply _)
  have hb : (e C).val = b := congrArg Subtype.val (e.apply_symm_apply _)
  let P := p.cast ha hb
  let Q := r.cast hb hb
  have hQ (t : I) : π (Q t) ∈ U := (hr t).symm ▸ (p.target ▸ hp 1)
  obtain ⟨u, hu⟩ := pathInLocalProduct_image π e P hp
  obtain ⟨v, hv⟩ := pathInLocalProduct_image π e Q hQ
  let f := localProductInclusion π e
  have hπ (t : I) : (v t).1 = C.1 := by
    apply Subtype.ext
    rw [← he, ← he]
    have hv' := DFunLike.congr_fun hv t
    change (e (v t)).val = r t at hv'
    rw [hv', hb, hr]
  have hProj : Path.Homotopic.projLeft (mk v) = refl C.1 := by
    rw [← mk_refl]
    apply congrArg mk
    exact DFunLike.ext _ _ hπ
  have hProd : mk v = Path.Homotopic.prod (refl C.1) (Path.Homotopic.projRight (mk v)) := by
    rw [← hProj, Path.Homotopic.prod_projLeft_projRight]
  have h := productPath_conjugate_terminal_fiber_loop (x := A.1) (x' := C.1)
    (y := A.2) (y' := C.2) (mk u) (Path.Homotopic.projRight (mk v))
  rw [← hProd] at h
  have hFiber := image_vertical_isFiberPathClass π f he A.1
    (((Path.Homotopic.projRight (mk u)).trans (Path.Homotopic.projRight (mk v))).trans
      (Path.Homotopic.projRight (mk u)).symm)
  rw [← h, productPath_map_trans, productPath_map_trans, productPath_map_symm,
    ← mk_map, ← mk_map, hu, hv] at hFiber
  obtain ⟨w, hw, hπw⟩ := hFiber
  refine ⟨w.cast ha.symm ha.symm, ?_, fun t => ?_⟩
  · exact (congrArg (fun l => l.cast ha.symm ha.symm) hw).trans (cast_pathConjugation p r ha hb)
  · exact (hπw t).trans (congrArg π ha)

end

end Uniruledness.AbelianCover
