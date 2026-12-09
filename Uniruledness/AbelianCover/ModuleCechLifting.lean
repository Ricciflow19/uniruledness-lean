import Mathlib.Tactic.Abel
import Uniruledness.AppendixA.ModuleCoverSections

/-!
# Gluing section lifts by eliminating their Čech obstruction
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

variable {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens)

/-- Restriction along inclusion of open subsets. -/
noncomputable abbrev moduleRes (M : X.Modules) {V W : X.Opens} (h : V ≤ W) : Γ(M, W) ⟶ Γ(M, V) :=
  M.presheaf.map (homOfLE h).op

private theorem moduleRes_comp (M : X.Modules) {V W T : X.Opens} (h : V ≤ W) (g : W ≤ T)
    (x : Γ(M, T)) : moduleRes M h (moduleRes M g x) = moduleRes M (h.trans g) x := by
  change (M.presheaf.map (homOfLE h).op) ((M.presheaf.map (homOfLE g).op) x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem moduleRes_hom {M N : X.Modules} (f : M ⟶ N) {V W : X.Opens}
    (h : V ≤ W) (x : Γ(M, W)) :
    f.app V (moduleRes M h x) = moduleRes N h (f.app W x) :=
  ConcreteCategory.congr_hom (f.mapPresheaf.naturality (homOfLE h).op) x

private abbrev pairOpen (i j : ι) : X.Opens := U i ⊓ U j

private abbrev tripleOpen (i j k : ι) : X.Opens := U i ⊓ U j ⊓ U k

private theorem tripleToLeft (i j k : ι) : tripleOpen U i j k ≤ pairOpen U i j := inf_le_left

private theorem tripleToRight (i j k : ι) : tripleOpen U i j k ≤ pairOpen U j k :=
  le_inf (inf_le_left.trans inf_le_right) inf_le_right

private theorem tripleToEnds (i j k : ι) : tripleOpen U i j k ≤ pairOpen U i k :=
  le_inf (inf_le_left.trans inf_le_left) inf_le_right

/-- A section-valued one-cocycle is a difference of restrictions of local sections. -/
def ModuleCechOneExact (M : X.Modules) : Prop :=
  ∀ b : ∀ i j, Γ(M, U i ⊓ U j),
    (∀ i j k,
      moduleRes M (tripleToEnds U i j k) (b i k) =
        moduleRes M (tripleToLeft U i j k) (b i j) + moduleRes M (tripleToRight U i j k) (b j k)) →
    ∃ a : ∀ i, Γ(M, U i), ∀ i j,
      b i j = moduleRes M inf_le_right (a j) - moduleRes M inf_le_left (a i)

set_option maxHeartbeats 2200000 in
/-- A specified Čech primitive for the differences of local lifts produces a
global lift of the chosen section. -/
theorem globalSection_lift_of_cechBoundary {M N P : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (fg : f ≫ g = 0) (hU : iSup U = ⊤)
    (z : Γ(P, ⊤)) (y : ∀ i, Γ(N, U i)) (hy : ∀ i, g.app (U i) (y i) = restrictGlobalSection P U z i)
    (b : ∀ i j, Γ(M, U i ⊓ U j))
    (hb : ∀ i j, f.app (U i ⊓ U j) (b i j) =
      moduleRes N inf_le_right (y j) - moduleRes N inf_le_left (y i))
    (a : ∀ i, Γ(M, U i))
    (ha : ∀ i j, b i j = moduleRes M inf_le_right (a j) - moduleRes M inf_le_left (a i)) :
    ∃ Y : Γ(N, ⊤), g.app ⊤ Y = z := by
  let d (i j : ι) : Γ(N, pairOpen U i j) :=
    moduleRes N inf_le_right (y j) - moduleRes N inf_le_left (y i)
  have hb' (i j : ι) : f.app (pairOpen U i j) (b i j) = d i j := hb i j
  let y' (i : ι) : Γ(N, U i) := y i - f.app (U i) (a i)
  have hy' : TopCat.Presheaf.IsCompatible N.presheaf U y' := by
    intro i j
    have h := congrArg (fun t : Γ(M, pairOpen U i j) => f.app (pairOpen U i j) t) (ha i j)
    simp only [hb', map_sub, moduleRes_hom] at h
    change moduleRes N inf_le_left (y' i) = moduleRes N inf_le_right (y' j)
    unfold y'
    rw [map_sub, map_sub]
    calc
      _ = moduleRes N inf_le_right (y j) - moduleRes N inf_le_right (f.app (U j) (a j)) -
          (d i j - (moduleRes N inf_le_right (f.app (U j) (a j)) -
            moduleRes N inf_le_left (f.app (U i) (a i)))) := by dsimp only [d]; abel
      _ = _ := by rw [h, sub_self, sub_zero]
  let Y := (globalSectionsEquivCover N U hU).symm ⟨y', hy'⟩
  have hY (i : ι) : restrictGlobalSection N U Y i = y' i :=
    congrArg (fun t => t.val i) ((globalSectionsEquivCover N U hU).apply_symm_apply ⟨y', hy'⟩)
  refine ⟨Y, ?_⟩
  apply (globalSectionsEquivCover P U hU).injective
  apply Subtype.ext
  funext i
  change moduleRes P le_top (g.app ⊤ Y) = restrictGlobalSection P U z i
  rw [← moduleRes_hom]
  change g.app (U i) (restrictGlobalSection N U Y i) = _
  rw [hY]
  change g.app (U i) (y i - f.app (U i) (a i)) = _
  rw [map_sub, hy]
  have hzero : g.app (U i) (f.app (U i) (a i)) = 0 := by
    change ((f ≫ g).app (U i)) (a i) = 0
    rw [fg] <;> rfl
  rw [hzero, sub_zero]

set_option maxHeartbeats 1800000 in
/-- If a section lifts on the opens of a cover and the kernel is Čech exact
in degree one, then the section lifts globally. -/
theorem globalSection_lifts_of_cechOne {M N P : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (fg : f ≫ g = 0) (hU : iSup U = ⊤)
    (hInj : ∀ W, Function.Injective (f.app W))
    (hExact : ∀ (W : X.Opens) (x : Γ(N, W)), g.app W x = 0 → ∃ y, f.app W y = x)
    (hCech : ModuleCechOneExact U M) (z : Γ(P, ⊤))
    (hLift : ∀ i, ∃ y : Γ(N, U i), g.app (U i) y = restrictGlobalSection P U z i) :
    ∃ y : Γ(N, ⊤), g.app ⊤ y = z := by
  classical
  choose y hy using hLift
  let d (i j : ι) : Γ(N, pairOpen U i j) :=
    moduleRes N inf_le_right (y j) - moduleRes N inf_le_left (y i)
  have hd (i j : ι) : g.app (pairOpen U i j) (d i j) = 0 := by
    simp only [d, map_sub, moduleRes_hom, hy, restrictGlobalSection, moduleRes_comp, sub_self]
  choose b hb using fun i j => hExact (pairOpen U i j) (d i j) (hd i j)
  have hCocycle (i j k : ι) :
      moduleRes M (tripleToEnds U i j k) (b i k) =
        moduleRes M (tripleToLeft U i j k) (b i j) + moduleRes M (tripleToRight U i j k) (b j k) := by
    apply hInj (tripleOpen U i j k)
    simp only [map_add, moduleRes_hom, hb, d, map_sub, moduleRes_comp]
    abel
  obtain ⟨a, ha⟩ := hCech b hCocycle
  exact globalSection_lift_of_cechBoundary U f g fg hU z y hy b hb a ha

set_option maxHeartbeats 3000000 in
/-- For any chosen family of local lifts, its difference cocycle is a
coboundary exactly when the section admits a global lift. -/
theorem globalSection_lift_iff_cechBoundary {M N P : X.Modules}
    (f : M ⟶ N) (g : N ⟶ P) (fg : f ≫ g = 0) (hU : iSup U = ⊤)
    (hInj : ∀ W, Function.Injective (f.app W))
    (hExact : ∀ (W : X.Opens) (x : Γ(N, W)), g.app W x = 0 → ∃ y, f.app W y = x)
    (z : Γ(P, ⊤)) (y : ∀ i, Γ(N, U i)) (hy : ∀ i, g.app (U i) (y i) = restrictGlobalSection P U z i)
    (b : ∀ i j, Γ(M, U i ⊓ U j))
    (hb : ∀ i j, f.app (U i ⊓ U j) (b i j) =
      moduleRes N inf_le_right (y j) - moduleRes N inf_le_left (y i)) :
    (∃ Y : Γ(N, ⊤), g.app ⊤ Y = z) ↔
      ∃ a : ∀ i, Γ(M, U i), ∀ i j,
        b i j = moduleRes M inf_le_right (a j) - moduleRes M inf_le_left (a i) := by
  constructor
  · rintro ⟨Y, hY⟩
    let v (i : ι) := y i - restrictGlobalSection N U Y i
    have hv (i : ι) : g.app (U i) (v i) = 0 := by
      change g.app (U i) (y i - moduleRes N le_top Y) = 0
      rw [map_sub, hy, moduleRes_hom, hY]
      simp only [restrictGlobalSection, sub_self]
    choose a ha using fun i => hExact (U i) (v i) (hv i)
    refine ⟨a, fun i j => ?_⟩
    apply hInj (U i ⊓ U j)
    rw [hb, map_sub, moduleRes_hom, moduleRes_hom, ha, ha]
    simp only [v, map_sub, restrictGlobalSection, moduleRes_comp]
    abel
  · rintro ⟨a, ha⟩
    exact globalSection_lift_of_cechBoundary U f g fg hU z y hy b hb a ha

end Uniruledness.AbelianCover
