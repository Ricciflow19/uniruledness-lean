import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Stalks
import Uniruledness.AbelianCover.ClosedFiniteFiberNeighborhoods

/-!
# Stalks of direct images under closed maps with finite fibers
-/

namespace Uniruledness.AbelianCover

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped AlgebraicGeometry

universe u

noncomputable section

variable {R : Type u} [Ring R] {X Y : TopCat.{u}}

private abbrev Fiber (f : X ⟶ Y) (y : Y) := (⇑f ⁻¹' ({y} : Set Y))

private theorem moduleSections_subsingleton_of_empty (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    {W : Opens X} (hW : W = ⊥) : Subsingleton (F.obj.obj (op W)) :=
  ModuleCat.subsingleton_of_isZero ((IsZero.iff_id_eq_zero _).mpr
    ((F.isTerminalOfEqEmpty hW).hom_ext (𝟙 _) 0))

/-- Sections on pairwise disjoint opens glue on their union. -/
theorem moduleSections_exists_gluing_of_disjoint (F : TopCat.Sheaf (ModuleCat.{u} R) X)
    {J : Type u} (W : J → Opens X) (hW : Pairwise (fun i j => Disjoint (W i) (W j)))
    (s : ∀ i, F.obj.obj (op (W i))) :
    ∃ a : F.obj.obj (op (iSup W)), ∀ i, F.obj.map (homOfLE (le_iSup W i)).op a = s i := by
  have hC : TopCat.Presheaf.IsCompatible F.obj W s := by
    intro i j
    by_cases h : i = j
    · subst j
      rfl
    · exact @Subsingleton.elim _
        (moduleSections_subsingleton_of_empty F (bot_unique (disjoint_iff_inf_le.mp (hW h)))) _ _
  obtain ⟨a, ha, _⟩ := F.existsUnique_gluing W s hC
  exact ⟨a, ha⟩

private def directImageStalkMap (F : TopCat.Presheaf (ModuleCat.{u} R) X) (f : X ⟶ Y)
    {x : X} {y : Y} (h : f x = y) :
    (f _* F).stalk y ⟶ F.stalk x :=
  eqToHom (congrArg (fun y => (f _* F).stalk y) h.symm) ≫ F.stalkPushforward (ModuleCat.{u} R) f x

private theorem directImageStalkMap_germ (F : TopCat.Presheaf (ModuleCat.{u} R) X) (f : X ⟶ Y)
    {x : X} {y : Y} (h : f x = y) (U : Opens Y) (hy : y ∈ U)
    (s : F.obj (op ((Opens.map f).obj U))) :
    directImageStalkMap F f h ((f _* F).germ U y hy s) =
      F.germ ((Opens.map f).obj U) x (show x ∈ (Opens.map f).obj U by change f x ∈ U; rwa [h]) s := by
  subst y
  have e := F.stalkPushforward_germ (ModuleCat.{u} R) f U x hy
  have he := ConcreteCategory.congr_hom e s
  simpa only [directImageStalkMap, eqToHom_refl, Category.id_comp, ConcreteCategory.comp_apply] using he

/-- Restrict a germ in a direct image to the stalk at every point of
the corresponding fiber. -/
def directImageStalkToFiber (F : TopCat.Presheaf (ModuleCat.{u} R) X) (f : X ⟶ Y) (y : Y) :
    (f _* F).stalk y →ₗ[R] ∀ x : Fiber f y, F.stalk x.val :=
  LinearMap.pi fun x => (directImageStalkMap F f (show f x.val = y from x.property)).hom

theorem directImageStalkToFiber_germ (F : TopCat.Presheaf (ModuleCat.{u} R) X) (f : X ⟶ Y)
    (y : Y) (U : Opens Y) (hy : y ∈ U) (s : F.obj (op ((Opens.map f).obj U))) (x : Fiber f y) :
    directImageStalkToFiber F f y ((f _* F).germ U y hy s) x =
      F.germ ((Opens.map f).obj U) x.val (show x.val ∈ (Opens.map f).obj U by change f x.val ∈ U; rwa [show f x.val = y from x.property]) s :=
  directImageStalkMap_germ F f x.property U hy s


set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- A family of germs over a finite fiber is realized by one germ of
the direct image sheaf. -/
theorem directImageStalkToFiber_surjective [T2Space X] (F : TopCat.Sheaf (ModuleCat.{u} R) X) (f : X ⟶ Y)
    (hClosed : IsClosedMap f) (y : Y) (hFinite : (⇑f ⁻¹' ({y} : Set Y)).Finite) :
    Function.Surjective (directImageStalkToFiber F.obj f y) := by
  classical
  intro v
  choose U hU s hGerm using fun x : Fiber f y => TopCat.Presheaf.exists_germ_eq F.obj (v x)
  obtain ⟨W, hW, hDisjoint, V, hy, hCover⟩ :=
    exists_disjoint_open_neighborhoods_of_finite_fiber (⇑f) hClosed y hFinite U hU
  let t (x : Fiber f y) := F.obj.map (homOfLE (hW x).2).op (s x)
  obtain ⟨b, hb⟩ := moduleSections_exists_gluing_of_disjoint F W hDisjoint t
  let D := (Opens.map f).obj V
  have hD : D ≤ iSup W := hCover
  let a := F.obj.map (homOfLE hD).op b
  refine ⟨(f _* F.obj).germ V y hy a, ?_⟩
  funext x
  have hx : x.val ∈ D := by change f x.val ∈ V; rwa [show f x.val = y from x.property]
  rw [directImageStalkToFiber_germ]
  calc
    TopCat.Presheaf.germ F.obj D x.val hx a = TopCat.Presheaf.germ F.obj (iSup W) x.val (hD hx) b :=
      TopCat.Presheaf.germ_res_apply F.obj (homOfLE hD) x.val hx b
    _ = TopCat.Presheaf.germ F.obj (W x) x.val (hW x).1 (t x) := by
      rw [← hb x]
      exact (TopCat.Presheaf.germ_res_apply F.obj (homOfLE (le_iSup W x)) x.val (hW x).1 b).symm
    _ = TopCat.Presheaf.germ F.obj (U x) x.val (hU x) (s x) :=
      TopCat.Presheaf.germ_res_apply F.obj (homOfLE (hW x).2) x.val (hW x).1 (s x)
    _ = v x := hGerm x


set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A direct image germ is determined by its germ at each point of
the corresponding fiber. -/
theorem directImageStalkToFiber_injective (F : TopCat.Sheaf (ModuleCat.{u} R) X) (f : X ⟶ Y)
    (hClosed : IsClosedMap f) (y : Y) :
    Function.Injective (directImageStalkToFiber F.obj f y) := by
  classical
  let P : TopCat.Presheaf (ModuleCat.{u} R) Y := f _* F.obj
  intro a b h
  obtain ⟨U, hyU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq P a
  obtain ⟨V, hyV, t, rfl⟩ := TopCat.Presheaf.exists_germ_eq P b
  let U' := (Opens.map f).obj U
  let V' := (Opens.map f).obj V
  have hxU (x : Fiber f y) : x.val ∈ U' := by
    change f x.val ∈ U
    rwa [show f x.val = y from x.property]
  have hxV (x : Fiber f y) : x.val ∈ V' := by
    change f x.val ∈ V
    rwa [show f x.val = y from x.property]
  have hAt (x : Fiber f y) : TopCat.Presheaf.germ F.obj U' x.val (hxU x) s = TopCat.Presheaf.germ F.obj V' x.val (hxV x) t := by
    have hx := congrFun h x
    change directImageStalkToFiber F.obj f y ((f _* F.obj).germ U y hyU s) x =
      directImageStalkToFiber F.obj f y ((f _* F.obj).germ V y hyV t) x at hx
    rw [directImageStalkToFiber_germ, directImageStalkToFiber_germ] at hx
    exact hx
  choose W hW iU iV hRes using fun x : Fiber f y =>
    TopCat.Presheaf.germ_eq F.obj x.val (hxU x) (hxV x) s t (hAt x)
  have hCover : ⇑f ⁻¹' ({y} : Set Y) ⊆ (iSup W : Opens X) :=
    fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, hW ⟨x, hx⟩⟩
  obtain ⟨D, hyD, hD⟩ := exists_open_preimage_subset_of_closedMap (⇑f) hClosed y (iSup W) hCover
  let O := D ⊓ U ⊓ V
  let O' := (Opens.map f).obj O
  have hyO : y ∈ O := ⟨⟨hyD, hyU⟩, hyV⟩
  let oU : O ⟶ U := homOfLE (inf_le_left.trans inf_le_right)
  let oV : O ⟶ V := homOfLE inf_le_right
  let oU' : O' ⟶ U' := (Opens.map f).map oU
  let oV' : O' ⟶ V' := (Opens.map f).map oV
  have hRestrict : F.obj.map oU'.op s = F.obj.map oV'.op t := by
    apply TopCat.Presheaf.section_ext F O'
    intro z hz
    have hzD : f z ∈ D := hz.1.1
    obtain ⟨i, hzW⟩ := Opens.mem_iSup.mp (hD hzD)
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
    exact ((TopCat.Presheaf.germ_res_apply F.obj (iU i) z hzW s).symm.trans
      (congrArg (fun v => TopCat.Presheaf.germ F.obj (W i) z hzW v) (hRes i))).trans
        (TopCat.Presheaf.germ_res_apply F.obj (iV i) z hzW t)
  have hP : P.map oU.op s = P.map oV.op t := hRestrict
  exact ((TopCat.Presheaf.germ_res_apply P oU y hyO s).symm.trans
    (congrArg (fun v => P.germ O y hyO v) hP)).trans (TopCat.Presheaf.germ_res_apply P oV y hyO t)


set_option backward.isDefEq.respectTransparency false in
/-- Restriction of direct-image germs to a fiber commutes with
morphisms of module presheaves. -/
theorem directImageStalkToFiber_natural
    {F G : TopCat.Presheaf (ModuleCat.{u} R) X} (g : F ⟶ G) (f : X ⟶ Y)
    (y : Y) (s : (f _* F).stalk y) (x : Fiber f y) :
    directImageStalkToFiber G f y
      ((TopCat.Presheaf.stalkFunctor _ y).map ((TopCat.Presheaf.pushforward _ f).map g) s) x =
      (TopCat.Presheaf.stalkFunctor _ x.val).map g (directImageStalkToFiber F f y s x) := by
  obtain ⟨U, hy, a, rfl⟩ := TopCat.Presheaf.exists_germ_eq (f _* F) s
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply, directImageStalkToFiber_germ,
    directImageStalkToFiber_germ, TopCat.Presheaf.stalkFunctor_map_germ_apply]
  rfl

set_option maxHeartbeats 7400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Direct image along a closed map with finite fibers preserves exact
sequences of module sheaves on Hausdorff spaces. -/
theorem closedFiniteModuleSheafPushforward_exact [T2Space X] (f : X ⟶ Y)
    (hClosed : IsClosedMap f) (hFinite : ∀ y : Y, (⇑f ⁻¹' ({y} : Set Y)).Finite)
    (S : ShortComplex (TopCat.Sheaf (ModuleCat.{u} R) X)) (hS : S.Exact) :
    (S.map (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f)).Exact := by
  classical
  let P := TopCat.Sheaf.pushforward (ModuleCat.{u} R) f
  apply (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact (S.map P)).2
  intro y
  let T := (S.map P).map (TopCat.Sheaf.forget (ModuleCat.{u} R) Y ⋙ TopCat.Presheaf.stalkFunctor _ y)
  apply (ShortComplex.moduleCat_exact_iff T).2
  intro b hb
  have hAt (x : Fiber f y) :
      ∃ a : TopCat.Presheaf.stalk (C := ModuleCat.{u} R) (X := X) S.X₁.obj x.val,
        (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x.val).map S.f.hom a =
          directImageStalkToFiber S.X₂.obj f y b x := by
    let Q := S.map (TopCat.Sheaf.forget (ModuleCat.{u} R) X ⋙ TopCat.Presheaf.stalkFunctor _ x.val)
    have hQ : Q.Exact := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact S).mp hS x.val
    apply (ShortComplex.moduleCat_exact_iff Q).mp hQ _
    change (TopCat.Presheaf.stalkFunctor (ModuleCat.{u} R) x.val).map S.g.hom
      (directImageStalkToFiber S.X₂.obj f y b x) = 0
    rw [← directImageStalkToFiber_natural]
    change directImageStalkToFiber S.X₃.obj f y (T.g b) x = 0
    rw [hb, map_zero]
    rfl
  choose a ha using hAt
  obtain ⟨v, hv⟩ := directImageStalkToFiber_surjective S.X₁ f hClosed y (hFinite y) a
  refine ⟨v, ?_⟩
  apply directImageStalkToFiber_injective S.X₂ f hClosed y
  funext x
  change directImageStalkToFiber S.X₂.obj f y
    ((TopCat.Presheaf.stalkFunctor _ y).map ((TopCat.Presheaf.pushforward _ f).map S.f.hom) v) x = _
  rw [directImageStalkToFiber_natural, hv, ha]

end

end Uniruledness.AbelianCover
