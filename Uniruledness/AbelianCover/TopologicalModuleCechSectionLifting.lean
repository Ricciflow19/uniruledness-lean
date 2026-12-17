import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
import Mathlib.Topology.Sheaves.LocallySurjective
import Uniruledness.AbelianCover.TopologicalModuleCechDerivedComparison

/-!
# Lifting sections using Čech primitives
-/

namespace Uniruledness.AbelianCover

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat.Presheaf
open scoped AlgebraicGeometry

universe u

noncomputable section

variable {K : Type u} [CommRing K] {T : TopCat.{u}}
variable [HasSheafify (Opens.grothendieckTopology T) (ModuleCat.{u} K)]

private abbrev C := TopCat.Sheaf (ModuleCat.{u} K) T

omit [HasSheafify (Opens.grothendieckTopology T) (ModuleCat.{u} K)] in
private theorem restrict_sub {P : TopCat.Presheaf (ModuleCat.{u} K) T} {U V : Opens T}
    (h : U ≤ V) (x y : P.obj (op V)) :
    (x - y) |_ₗ U ⟪h⟫ = (x |_ₗ U ⟪h⟫) - (y |_ₗ U ⟪h⟫) :=
  map_sub (P.map (homOfLE h).op).hom x y

/-- Every degree-one cocycle on a point-indexed cover of the open
set admits a primitive on that cover. -/
def TopologicalModuleHasCechOnePrimitivesOn (F : C (K := K) (T := T)) (W : Opens T) : Prop :=
  ∀ (U : W → Opens T), iSup U = W →
    ∀ (b : ∀ i j, F.obj.obj (op (U i ⊓ U j))),
      (∀ i j k, b i k |_ₗ (U i ⊓ U j ⊓ U k) ⟪le_inf (inf_le_left.trans inf_le_left) inf_le_right⟫ =
        (b i j |_ (U i ⊓ U j ⊓ U k)) + (b j k |_ₗ (U i ⊓ U j ⊓ U k) ⟪le_inf (inf_le_left.trans inf_le_right) inf_le_right⟫)) →
      ∃ a : ∀ i, F.obj.obj (op (U i)), ∀ i j,
        b i j = (a j |_ (U i ⊓ U j)) - (a i |_ (U i ⊓ U j))

/-- Degree-one Čech primitives on the full space. -/
abbrev TopologicalModuleHasCechOnePrimitives (F : C (K := K) (T := T)) : Prop :=
  TopologicalModuleHasCechOnePrimitivesOn F ⊤

set_option maxHeartbeats 10000000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a short exact sequence of sheaves, degree-one Čech primitives
in the kernel let local lifts be corrected and glued over the open set. -/
theorem topologicalModule_sections_surjective_of_cechOnePrimitivesOn
    {W : Opens T} {S : ShortComplex (C (K := K) (T := T))} (hS : S.ShortExact)
    (hPrimitive : TopologicalModuleHasCechOnePrimitivesOn S.X₁ W) :
    Function.Surjective (S.g.hom.app (op W)) := by
  classical
  intro s
  have hEpi : IsLocallySurjective S.g.hom := by
    apply (locally_surjective_iff_surjective_on_stalks S.g.hom).mpr
    intro x
    let E := TopCat.Sheaf.forget (ModuleCat.{u} K) T ⋙ stalkFunctor (ModuleCat.{u} K) x
    have : Epi S.g := hS.epi_g
    exact (ModuleCat.epi_iff_surjective (E.map S.g)).mp (Functor.map_epi E S.g)
  have hLocal (x : W) := (TopCat.Presheaf.isLocallySurjective_iff S.g.hom).mp
    hEpi W s x.val x.property
  choose U hU hL using hLocal
  have hCover : iSup U = W := le_antisymm (iSup_le hU)
    (fun x hx => Opens.mem_iSup.mpr ⟨⟨x, hx⟩, (hL ⟨x, hx⟩).2⟩)
  choose y hy using fun x => (hL x).1
  have hy' (i : W) : S.g.hom.app (op (U i)) (y i) = s |_ₗ (U i) ⟪hU i⟫ := hy i
  let d (i j : W) : S.X₂.obj.obj (op (U i ⊓ U j)) :=
    (y j |_ (U i ⊓ U j)) - (y i |_ (U i ⊓ U j))
  have hd (i j : W) : S.g.hom.app (op (U i ⊓ U j)) (d i j) = 0 := by
    simp only [d, map_sub, map_restrict, hy', restrict_restrict, sub_self]
  choose b hb using fun i j =>
    (topologicalModule_shortExact_sections_kernel hS (U i ⊓ U j)).2 (d i j) |>.mp (hd i j)
  have hCocycle (i j k : W) : b i k |_ₗ (U i ⊓ U j ⊓ U k) ⟪le_inf (inf_le_left.trans inf_le_left) inf_le_right⟫ =
      (b i j |_ (U i ⊓ U j ⊓ U k)) + (b j k |_ₗ (U i ⊓ U j ⊓ U k) ⟪le_inf (inf_le_left.trans inf_le_right) inf_le_right⟫) := by
    apply (topologicalModule_shortExact_sections_kernel hS _).1
    simp only [map_add, map_restrict, hb, d, restrict_sub, restrict_restrict]
    abel
  obtain ⟨a, ha⟩ := hPrimitive U hCover b hCocycle
  let v (i : W) := y i - S.f.hom.app (op (U i)) (a i)
  have hV : TopCat.Presheaf.IsCompatible S.X₂.obj U v := by
    intro i j
    have he := hb i j
    simp only [ha, map_sub, map_restrict] at he
    change (v i |_ (U i ⊓ U j)) = (v j |_ (U i ⊓ U j))
    simp only [v, restrict_sub]
    let yi := y i |_ (U i ⊓ U j)
    let yj := y j |_ (U i ⊓ U j)
    let fi := (S.f.hom.app (op (U i)) (a i)) |_ (U i ⊓ U j)
    let fj := (S.f.hom.app (op (U j)) (a j)) |_ (U i ⊓ U j)
    change fj - fi = yj - yi at he
    change yi - fi = yj - fj
    calc
      yi - fi = yj - fj + ((fj - fi) - (yj - yi)) := by abel
      _ = _ := by rw [he, sub_self, add_zero]
  obtain ⟨t, ht, _⟩ := S.X₂.existsUnique_gluing' U W (fun i => homOfLE (hU i)) hCover.ge v hV
  have hImg (i : W) : (S.g.hom.app (op W) t) |_ₗ (U i) ⟪hU i⟫ =
      s |_ₗ (U i) ⟪hU i⟫ := by
    have ht' : (t |_ₗ (U i) ⟪hU i⟫) = v i := ht i
    have hNat : S.g.hom.app (op (U i)) (t |_ₗ (U i) ⟪hU i⟫) =
        (S.g.hom.app (op W) t) |_ₗ (U i) ⟪hU i⟫ :=
      map_restrict S.g.hom (hU i) t
    rw [← hNat, ht']
    change S.g.hom.app (op (U i)) (y i - S.f.hom.app (op (U i)) (a i)) = _
    have hZero : S.g.hom.app (op (U i)) (S.f.hom.app (op (U i)) (a i)) = 0 :=
      (topologicalModule_shortExact_sections_kernel hS (U i)).2 _ |>.mpr ⟨a i, rfl⟩
    rw [map_sub, hZero, sub_zero, hy']
  refine ⟨t, ?_⟩
  obtain ⟨_, _, hUnique⟩ := S.X₃.existsUnique_gluing' U W (fun i => homOfLE (hU i)) hCover.ge
    (fun i => s |_ₗ (U i) ⟪hU i⟫) (by
      intro i j
      change (s |_ₗ (U i) ⟪hU i⟫ |_ (U i ⊓ U j)) = (s |_ₗ (U j) ⟪hU j⟫ |_ (U i ⊓ U j))
      simp only [restrict_restrict])
  exact (hUnique _ hImg).trans (hUnique s (fun _ => rfl)).symm

set_option maxHeartbeats 10500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A finite splitting defined on every subopen of the given open
transfers degree-one Čech primitives there. -/
theorem topologicalModule_hasCechOnePrimitivesOn_of_local_finite_retract
    {F G : C (K := K) (T := T)} {W : Opens T} {ι : Type*} [Fintype ι]
    (hG : TopologicalModuleHasCechOnePrimitivesOn G W)
    (u : ∀ (r : ι) (U : Opens T), U ≤ W → F.obj.obj (op U) →ₗ[K] G.obj.obj (op U))
    (v : ∀ (r : ι) (U : Opens T), U ≤ W → G.obj.obj (op U) →ₗ[K] F.obj.obj (op U))
    (hu : ∀ (r : ι) {U V : Opens T} (h : U ≤ V) (hV : V ≤ W) (x : F.obj.obj (op V)),
      u r U (h.trans hV) (x |_ₗ U ⟪h⟫) = (u r V hV x) |_ₗ U ⟪h⟫)
    (hv : ∀ (r : ι) {U V : Opens T} (h : U ≤ V) (hV : V ≤ W) (x : G.obj.obj (op V)),
      v r U (h.trans hV) (x |_ₗ U ⟪h⟫) = (v r V hV x) |_ₗ U ⟪h⟫)
    (hSplit : ∀ (U : Opens T) (hU : U ≤ W) (x : F.obj.obj (op U)),
      (∑ j, v j U hU (u j U hU x)) = x) :
    TopologicalModuleHasCechOnePrimitivesOn F W := by
  classical
  intro U hCover b hb
  have hU (i : W) : U i ≤ W := hCover ▸ le_iSup U i
  have hB (i j : W) : U i ⊓ U j ≤ W := inf_le_left.trans (hU i)
  let c (r : ι) (i j : W) := u r (U i ⊓ U j) (hB i j) (b i j)
  have hC (r : ι) (i j k : W) :
      c r i k |_ₗ (U i ⊓ U j ⊓ U k) ⟪le_inf (inf_le_left.trans inf_le_left) inf_le_right⟫ =
        (c r i j |_ (U i ⊓ U j ⊓ U k)) +
        (c r j k |_ₗ (U i ⊓ U j ⊓ U k) ⟪le_inf (inf_le_left.trans inf_le_right) inf_le_right⟫) := by
    let D := U i ⊓ U j ⊓ U k
    have hik : D ≤ U i ⊓ U k := le_inf (inf_le_left.trans inf_le_left) inf_le_right
    have hij : D ≤ U i ⊓ U j := inf_le_left
    have hjk : D ≤ U j ⊓ U k := le_inf (inf_le_left.trans inf_le_right) inf_le_right
    change (c r i k |_ₗ D ⟪hik⟫) = (c r i j |_ₗ D ⟪hij⟫) + (c r j k |_ₗ D ⟪hjk⟫)
    rw [← hu r hik (hB i k), ← hu r hij (hB i j), ← hu r hjk (hB j k), ← map_add]
    exact congrArg (u r D (hik.trans (hB i k))) (hb i j k)
  choose a ha using fun r => hG U hCover (c r) (hC r)
  let t (i : W) := ∑ r, v r (U i) (hU i) (a r i)
  refine ⟨t, fun i j => ?_⟩
  let D := U i ⊓ U j
  have hR (i₀ : W) (h : D ≤ U i₀) :
      t i₀ |_ₗ D ⟪h⟫ = ∑ r, v r D (hB i j) (a r i₀ |_ₗ D ⟪h⟫) := by
    change (F.obj.map (homOfLE h).op).hom (t i₀) = _
    rw [show t i₀ = _ from rfl, map_sum]
    exact Finset.sum_congr rfl (fun r _ => (hv r h (hU i₀) (a r i₀)).symm)
  change b i j = (t j |_ₗ D ⟪inf_le_right⟫) - (t i |_ₗ D ⟪inf_le_left⟫)
  rw [hR j inf_le_right, hR i inf_le_left, ← Finset.sum_sub_distrib]
  calc
    b i j = ∑ r, v r D (hB i j) (c r i j) := (hSplit D (hB i j) (b i j)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      rw [ha, map_sub]

/-- Degree-one primitives pass to a sheaf whose identity is a finite
sum of maps factoring through a sheaf with degree-one primitives. -/
theorem topologicalModule_hasCechOnePrimitivesOn_of_finite_retract
    {F G : C (K := K) (T := T)} {W : Opens T} {ι : Type*} [Fintype ι]
    (hG : TopologicalModuleHasCechOnePrimitivesOn G W)
    (u : ι → (F ⟶ G)) (v : ι → (G ⟶ F))
    (hSplit : ∀ (U : Opens T), U ≤ W → ∀ x : F.obj.obj (op U),
      (∑ j, (v j).hom.app (op U) ((u j).hom.app (op U) x)) = x) :
    TopologicalModuleHasCechOnePrimitivesOn F W :=
  topologicalModule_hasCechOnePrimitivesOn_of_local_finite_retract hG
    (fun r U _ => ((u r).hom.app (op U)).hom) (fun r U _ => ((v r).hom.app (op U)).hom)
    (fun r _ _ h _ x => map_restrict (u r).hom h x)
    (fun r _ _ h _ x => map_restrict (v r).hom h x) hSplit

variable [HasExt.{u} (C (K := K) (T := T))] [EnoughInjectives (C (K := K) (T := T))]

/-- Degree-one Čech primitives on every point-indexed cover imply
vanishing of first derived global sections. -/
theorem topologicalModuleHOne_subsingleton_of_cechOnePrimitives
    (F : C (K := K) (T := T)) (hPrimitive : TopologicalModuleHasCechOnePrimitives F) :
    Subsingleton (topologicalModuleHOne F) := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  have hs := topologicalModule_sections_surjective_of_cechOnePrimitivesOn hS hPrimitive
  let e := topologicalModuleHOneCokernelEquiv hS
  have hAll (x : topologicalModuleHOne F) : x = 0 := by
    obtain ⟨y, hy⟩ := (S.g.hom.app (op ⊤)).hom.range.mkQ_surjective (e.symm x)
    obtain ⟨z, hz⟩ := hs y
    have hZero : (S.g.hom.app (op ⊤)).hom.range.mkQ y = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr ⟨z, hz⟩
    apply e.symm.injective
    rw [← hy, hZero, map_zero]
  exact ⟨fun x y => (hAll x).trans (hAll y).symm⟩

end

end Uniruledness.AbelianCover
