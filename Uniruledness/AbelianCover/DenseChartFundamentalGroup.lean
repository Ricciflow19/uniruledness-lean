import Uniruledness.AbelianCover.FundamentalGroupPathLabels
import Uniruledness.AbelianCover.GridPathProducts
import Uniruledness.AbelianCover.PerturbedPathGrid
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Local relations for loops in a dense open subset
-/

namespace Uniruledness.AbelianCover

open Set unitInterval Path.Homotopic.Quotient

noncomputable section

variable {X G : Type*} [TopologicalSpace X] [Group G] {o : X}

/-- Consecutive subpaths concatenate to a single subpath in the
fundamental groupoid even after their endpoints have been identified. -/
theorem pathQuotient_cast_subpath_trans {a b x y z : X} (p : Path a b) (s t u : I)
    (hx : x = p s) (hy : y = p t) (hz : z = p u) :
    (mk ((p.subpath s t).cast hx hy)).trans (mk ((p.subpath t u).cast hy hz)) =
      mk ((p.subpath s u).cast hx hz) := by
  subst x y z
  simpa only [Path.cast_rfl_rfl] using Path.Homotopic.mk_subpath_trans_mk_subpath p s t u

theorem gridPathProduct_eq_subpath_label (χ : FundamentalGroup X o →* G)
    (r : ∀ x : X, Path.Homotopic.Quotient o x) {a b : X} (p : Path a b)
    (t : ℕ → I) (v : ℕ → X) (hv : ∀ j, v j = p (t j))
    (e : ∀ j, Path (v j) (v (j + 1)))
    (he : ∀ j s, e j s = p (Icc.convexComb (t j) (t (j + 1)) s)) (n : ℕ) :
    gridPathProduct (fun j => fundamentalGroupPathLabel χ r (mk (e j))) n =
      fundamentalGroupPathLabel χ r (mk ((p.subpath (t 0) (t n)).cast (hv 0) (hv n))) := by
  induction n with
  | zero =>
    have h : (p.subpath (t 0) (t 0)).cast (hv 0) (hv 0) = Path.refl (v 0) := by
      rw [Path.subpath_self]
      ext s
      exact (hv 0).symm
    rw [gridPathProduct, h, mk_refl, fundamentalGroupPathLabel_refl]
  | succ n ih =>
    have h : e n = (p.subpath (t n) (t (n + 1))).cast (hv n) (hv (n + 1)) := by
      ext s
      exact he n s
    rw [gridPathProduct, ih, h, ← fundamentalGroupPathLabel_trans,
      pathQuotient_cast_subpath_trans p (t 0) (t n) (t (n + 1))]

/-- The labels of consecutive subpaths multiply to the label of the
full path when the subdivision starts at zero and ends at one. -/
theorem gridPathProduct_eq_whole_path_label (χ : FundamentalGroup X o →* G)
    (r : ∀ x : X, Path.Homotopic.Quotient o x) {a b : X} (p : Path a b)
    (t : ℕ → I) (v : ℕ → X) (hv : ∀ j, v j = p (t j))
    (e : ∀ j, Path (v j) (v (j + 1)))
    (he : ∀ j s, e j s = p (Icc.convexComb (t j) (t (j + 1)) s))
    (n : ℕ) (h₀ : t 0 = 0) (h₁ : t n = 1) :
    gridPathProduct (fun j => fundamentalGroupPathLabel χ r (mk (e j))) n =
      fundamentalGroupPathLabel χ r
        (mk (p.cast ((hv 0).trans ((congrArg p h₀).trans p.source))
          ((hv n).trans ((congrArg p h₁).trans p.target)))) := by
  rw [gridPathProduct_eq_subpath_label χ r p t v hv e he]
  congr 2
  ext s
  change p (Icc.convexComb (t 0) (t n) s) = p s
  rw [h₀, h₁]
  simp

private theorem pathLabel_eq_one_of_constant (χ : FundamentalGroup X o →* G)
    (r : ∀ x : X, Path.Homotopic.Quotient o x) {a b x : X} (p : Path a b)
    (hp : ∀ s, p s = x) : fundamentalGroupPathLabel χ r (mk p) = 1 := by
  have ha : a = x := p.source.symm.trans (hp 0)
  have hab : a = b := ha.trans ((p.target.symm.trans (hp 1)).symm)
  subst b
  have h : p = Path.refl a := by
    ext s
    exact (hp s).trans ha.symm
  rw [h, mk_refl, fundamentalGroupPathLabel_refl]

private theorem gridPathProduct_eq_one_of_constant (χ : FundamentalGroup X o →* G)
    (r : ∀ x : X, Path.Homotopic.Quotient o x) {x : X}
    (v : ℕ → X) (e : ∀ j, Path (v j) (v (j + 1)))
    (he : ∀ j s, e j s = x) (n : ℕ) :
    gridPathProduct (fun j => fundamentalGroupPathLabel χ r (mk (e j))) n = 1 := by
  induction n with
  | zero => rfl
  | succ j ih =>
    rw [gridPathProduct, ih, pathLabel_eq_one_of_constant χ r (e j) (he j), one_mul]

private theorem path_trans_mem {D S : Set X} {a b c : D} (p : Path a b) (q : Path b c)
    (hp : ∀ s, (p s).val ∈ S) (hq : ∀ s, (q s).val ∈ S) (s : I) :
    ((p.trans q) s).val ∈ S := by
  rw [Path.trans_apply]
  split_ifs <;> first | exact hp _ | exact hq _

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Vanishing of the transported perimeter loop gives the relation
between the two edge routes of a grid cell. -/
theorem perturbedPathGrid_cell_labels_of_perimeter {D : Set X} {ι : Type*} {U : ι → Set X}
    {H : C(I × I, X)} (grid : PerturbedPathGrid D U H) {o : D}
    (χ : FundamentalGroup D o →* G) (r : ∀ x : D, Path o x) (i j : ℕ)
    (hLoop : let a := grid.vertex i j
      let p := (grid.horizontal i j).trans (grid.vertical i (j + 1))
      let q := (grid.vertical i j).trans (grid.horizontal (i + 1) j)
      χ (FundamentalGroup.fromPath (mk (((r a).trans (p.trans q.symm)).trans (r a).symm))) = 1) :
    fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk (grid.horizontal i j)) *
      fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk (grid.vertical i (j + 1))) =
    fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk (grid.vertical i j)) *
      fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk (grid.horizontal (i + 1) j)) := by
  let p := (grid.horizontal i j).trans (grid.vertical i (j + 1))
  let q := (grid.vertical i j).trans (grid.horizontal (i + 1) j)
  change χ (FundamentalGroup.fromPath
    (mk (((r (grid.vertex i j)).trans (p.trans q.symm)).trans (r (grid.vertex i j)).symm))) = 1 at hLoop
  let label {a b : D} (w : Path.Homotopic.Quotient a b) := fundamentalGroupPathLabel χ (fun x => mk (r x)) w
  have h : label ((mk p).trans (mk q).symm) = 1 := by
    simpa only [label, fundamentalGroupPathLabel, ← mk_trans, ← mk_symm, hLoop, MulOpposite.op_one]
  change fundamentalGroupPathLabel χ (fun x => mk (r x)) ((mk p).trans (mk q).symm) = 1 at h
  rw [fundamentalGroupPathLabel_trans, fundamentalGroupPathLabel_symm] at h
  change label (mk p) * (label (mk q))⁻¹ = 1 at h
  have hpq : label (mk p) = label (mk q) := by
    calc
      _ = (label (mk p) * (label (mk q))⁻¹) * label (mk q) := by simp [mul_assoc]
      _ = _ := by rw [h, one_mul]
  simpa only [p, q, label, mk_trans, fundamentalGroupPathLabel_trans] using hpq

set_option maxRecDepth 3072 in
set_option maxHeartbeats 16000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem perturbedPathGrid_cell_labels {D : Set X} {ι : Type*} {U : ι → Set X}
    {H : C(I × I, X)} (grid : PerturbedPathGrid D U H) {o : D}
    (χ : FundamentalGroup D o →* G) (r : ∀ x : D, Path o x)
    (hKill : ∀ i (a : D) (q : Path a a), (∀ s, (q s).val ∈ U i) →
      χ (FundamentalGroup.fromPath (mk (((r a).trans q).trans (r a).symm))) = 1)
    (i j : ℕ) :
    fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk (grid.horizontal i j)) *
      fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk (grid.vertical i (j + 1))) =
    fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk (grid.vertical i j)) *
      fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk (grid.horizontal (i + 1) j)) := by
  let p := (grid.horizontal i j).trans (grid.vertical i (j + 1))
  let q := (grid.vertical i j).trans (grid.horizontal (i + 1) j)
  have hp : ∀ s, (p s).val ∈ U (grid.cell i j) :=
    path_trans_mem _ _ (fun s => (grid.cell_edges i j s).1) (fun s => (grid.cell_edges i j s).2.1)
  have hq : ∀ s, (q s).val ∈ U (grid.cell i j) :=
    path_trans_mem _ _ (fun s => (grid.cell_edges i j s).2.2.2) (fun s => (grid.cell_edges i j s).2.2.1)
  have hLoop := hKill (grid.cell i j) _ (p.trans q.symm)
    (path_trans_mem _ _ hp (fun s => hq (σ s)))
  exact perturbedPathGrid_cell_labels_of_perimeter grid χ r i j hLoop

private theorem pathLabel_cast_based_loop (χ : FundamentalGroup X o →* G)
    (r : ∀ x : X, Path o x) (hr : r o = Path.refl o)
    (p : Path o o) {a b : X} (ha : a = o) (hb : b = o) :
    fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk (p.cast ha hb)) =
      MulOpposite.op (χ (FundamentalGroup.fromPath (mk p))) := by
  subst a b
  rw [Path.cast_rfl_rfl, fundamentalGroupPathLabel, hr, mk_refl]
  have h : (refl o).symm = refl o := by rw [← mk_refl, ← mk_symm, Path.refl_symm]
  simp [h]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A grid whose cells satisfy the path-label relations computes the
trivial label for the boundary of an ambient null homotopy. -/
theorem fundamentalGroup_hom_eq_one_of_nullHomotopyGrid
    {D : Set X} {ι : Type*} {U : ι → Set X} {o : D}
    (χ : FundamentalGroup D o →* G) (r : ∀ a : D, Path o a) (hr : r o = Path.refl o)
    (p : Path o o) (F : (p.map continuous_subtype_val).Homotopy (Path.refl o.val))
    (grid : PerturbedPathGrid D U ⟨fun z => F z, F.continuous⟩)
    (hCells : ∀ i j,
      fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk (grid.horizontal i j)) *
        fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk (grid.vertical i (j + 1))) =
      fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk (grid.vertical i j)) *
        fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk (grid.horizontal (i + 1) j))) :
    χ (FundamentalGroup.fromPath (mk p)) = 1 := by
  let H : C(I × I, X) := ⟨fun u => F u, F.continuous⟩
  have hStart (s : I) : H (0, s) = (p s).val :=
    congrArg (fun q : Path o.val o.val => q s) F.eval_zero
  have hEnd (s : I) : H (1, s) = o.val :=
    congrArg (fun q : Path o.val o.val => q s) F.eval_one
  have hLeft (s : I) : H (s, 0) = o.val := F.source s
  have hRight (s : I) : H (s, 1) = o.val := F.target s
  let L {a b : D} (q : Path a b) := fundamentalGroupPathLabel χ (fun x => mk (r x)) (mk q)
  let h i j := L (grid.horizontal i j)
  let v i j := L (grid.vertical i j)
  let n := grid.lastIndex
  have hFirst : gridPathProduct (h 0) n = MulOpposite.op (χ (FundamentalGroup.fromPath (mk p))) := by
    have hv (j : ℕ) : grid.vertex 0 j = p (grid.t j) := by
      apply Subtype.ext
      rw [grid.vertex_boundary 0 j (.inl (.inl grid.t_zero)), grid.t_zero, hStart]
    have he (j : ℕ) (s : I) : grid.horizontal 0 j s =
        p (Icc.convexComb (grid.t j) (grid.t (j + 1)) s) := by
      apply Subtype.ext
      rw [grid.horizontal_boundary 0 j (.inl grid.t_zero), grid.t_zero, hStart]
    change gridPathProduct (fun j => L (grid.horizontal 0 j)) n = _
    rw [gridPathProduct_eq_whole_path_label χ (fun a => mk (r a)) p grid.t _ hv _ he n
      grid.t_zero grid.t_last]
    exact pathLabel_cast_based_loop χ r hr _ _ _
  have hLast : gridPathProduct (h n) n = 1 := by
    apply gridPathProduct_eq_one_of_constant χ (fun a => mk (r a)) _ _ (x := o)
    intro j s
    apply Subtype.ext
    rw [grid.horizontal_boundary n j (.inr grid.t_last), grid.t_last, hEnd]
  have hLeftProd : gridPathProduct (fun i => v i 0) n = 1 := by
    apply gridPathProduct_eq_one_of_constant χ (fun a => mk (r a)) _ _ (x := o)
    intro i s
    apply Subtype.ext
    rw [grid.vertical_boundary i 0 (.inl grid.t_zero), grid.t_zero, hLeft]
  have hRightProd : gridPathProduct (fun i => v i n) n = 1 := by
    apply gridPathProduct_eq_one_of_constant χ (fun a => mk (r a)) _ _ (x := o)
    intro i s
    apply Subtype.ext
    rw [grid.vertical_boundary i n (.inr grid.t_last), grid.t_last, hRight]
  have hGrid := gridPathProduct_boundary_eq h v n n
    (fun i _ j _ => hCells i j)
  rw [hFirst, hLast, hLeftProd, hRightProd, mul_one, mul_one] at hGrid
  exact congrArg MulOpposite.unop hGrid

set_option maxRecDepth 3072 in
set_option maxHeartbeats 24000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A homomorphism killing transported loops in the chosen open sets
also kills every loop admitting a null homotopy in the ambient space. -/
theorem fundamentalGroup_hom_eq_one_of_nullHomotopic_in_ambient
    [LocallyPathConnectedSpace X] {D : Set X} (hDense : Dense D)
    (hInter : ∀ W : Set X, IsOpen W → IsPathConnected W → IsPathConnected (D ∩ W))
    {ι : Type*} (U : ι → Set X) (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ x : X, ∃ i, x ∈ U i)
    {o : D} (χ : FundamentalGroup D o →* G) (r : ∀ a : D, Path o a) (hr : r o = Path.refl o)
    (hKill : ∀ i (a : D) (q : Path a a), (∀ s, (q s).val ∈ U i) →
      χ (FundamentalGroup.fromPath (mk (((r a).trans q).trans (r a).symm))) = 1)
    (p : Path o o) (hp : (p.map continuous_subtype_val).Homotopic (Path.refl o.val)) :
    χ (FundamentalGroup.fromPath (mk p)) = 1 := by
  obtain ⟨F⟩ := hp
  let H : C(I × I, X) := ⟨fun u => F u, F.continuous⟩
  have hStart (s : I) : H (0, s) = (p s).val :=
    congrArg (fun q : Path o.val o.val => q s) F.eval_zero
  have hEnd (s : I) : H (1, s) = o.val :=
    congrArg (fun q : Path o.val o.val => q s) F.eval_one
  have hLeft (s : I) : H (s, 0) = o.val := F.source s
  have hRight (s : I) : H (s, 1) = o.val := F.target s
  have hBoundary (v : I × I) : squareBoundary v → H v ∈ D := by
    obtain ⟨s, t⟩ := v
    change (s = 0 ∨ s = 1) ∨ (t = 0 ∨ t = 1) → H (s, t) ∈ D
    rintro ((rfl | rfl) | (rfl | rfl))
    · rw [hStart]; exact (p t).property
    · rw [hEnd]; exact o.property
    · rw [hLeft]; exact o.property
    · rw [hRight]; exact o.property
  obtain ⟨grid⟩ := perturbedPathGrid_exists D hDense hInter U hOpen hCover H hBoundary
  exact fundamentalGroup_hom_eq_one_of_nullHomotopyGrid χ r hr p F grid
    (perturbedPathGrid_cell_labels grid χ r hKill)

set_option backward.isDefEq.respectTransparency false in
/-- When the ambient space is simply connected, the transported loops
in the open sets normally generate the fundamental group of the dense subset. -/
theorem fundamentalGroup_hom_eq_one_of_openCover_loops
    [LocallyPathConnectedSpace X] [SimplyConnectedSpace X] {D : Set X} [PathConnectedSpace D]
    (hDense : Dense D) (hInter : ∀ W : Set X, IsOpen W → IsPathConnected W → IsPathConnected (D ∩ W))
    {ι : Type*} (U : ι → Set X) (hOpen : ∀ i, IsOpen (U i)) (hCover : ∀ x : X, ∃ i, x ∈ U i)
    {o : D} (χ : FundamentalGroup D o →* G)
    (hKill : ∀ i (a : D) (r : Path o a) (q : Path a a), (∀ s, (q s).val ∈ U i) →
      χ (FundamentalGroup.fromPath (mk ((r.trans q).trans r.symm))) = 1) :
    χ = 1 := by
  classical
  let r (a : D) : Path o a := if h : a = o then (Path.refl o).cast rfl h
    else (PathConnectedSpace.joined o a).somePath
  have hr : r o = Path.refl o := by simp [r]
  ext g
  obtain ⟨p, hp⟩ := Quotient.exists_rep (FundamentalGroup.toPath g)
  have h : g = FundamentalGroup.fromPath (mk p) := by
    change mk p = FundamentalGroup.toPath g at hp
    exact (congrArg (fun q : Path.Homotopic.Quotient o o => FundamentalGroup.fromPath q) hp).symm
  rw [h]
  exact fundamentalGroup_hom_eq_one_of_nullHomotopic_in_ambient hDense hInter U hOpen hCover χ r hr
    (fun i a q hq => hKill i a (r a) q hq) p (SimplyConnectedSpace.paths_homotopic _ _)

end

end Uniruledness.AbelianCover
