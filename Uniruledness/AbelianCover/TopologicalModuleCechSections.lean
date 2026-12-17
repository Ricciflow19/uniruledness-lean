import Uniruledness.AbelianCover.CotangentCechCoverRefinement
import Uniruledness.AbelianCover.FlasqueModuleCechVanishing
import Uniruledness.AbelianCover.InjectiveTopologicalModuleRestrictions

/-!
# Čech sections of a sheaf of modules on a topological space
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite TopologicalSpace

universe u

noncomputable section

variable {K L : Type u} [CommRing K] [PartialOrder L]

/-- Equality of opens gives the corresponding linear identification
of section modules. -/
def modulePresheafSectionCongr (P : Lᵒᵖ ⥤ ModuleCat.{u} K) {U W : L} (h : U = W) :
    P.obj (op U) ≃ₗ[K] P.obj (op W) := by
  subst W
  exact LinearEquiv.refl K _

theorem modulePresheafSectionCongr_restrict (P : Lᵒᵖ ⥤ ModuleCat.{u} K) {U W U' W' : L}
    (hU : U = U') (hW : W = W') (h : W ≤ U) (h' : W' ≤ U') (x : P.obj (op U)) :
    modulePresheafSectionCongr P hW ((P.map (homOfLE h).op) x) =
      (P.map (homOfLE h').op) (modulePresheafSectionCongr P hU x) := by
  subst U'
  subst W'
  rfl

variable {T : TopCat.{u}} {I : Type} [DecidableEq I] (U : I → Opens T)
variable (P : TopCat.Presheaf (ModuleCat.{u} K) T)

private def singleSection (i : I) :
    ModulePresheafCechSection P U {i} ≃ₗ[K] P.obj (op (U i)) :=
  modulePresheafSectionCongr P (Finset.inf_singleton (f := U) (b := i))

private def pairSection (i j : I) :
    ModulePresheafCechSection P U {i, j} ≃ₗ[K] P.obj (op (U i ⊓ U j)) :=
  modulePresheafSectionCongr P (by simp)

private def tripleSection (i j k : I) :
    ModulePresheafCechSection P U {i, j, k} ≃ₗ[K] P.obj (op (U i ⊓ U j ⊓ U k)) :=
  modulePresheafSectionCongr P (by simp [inf_assoc])

private abbrev restrict {V W : Opens T} (h : V ≤ W) :=
  (P.map (homOfLE h).op).hom

private theorem zeroth_eq_difference (a : ModulePresheafCechZero P U) (i j : I) :
    pairSection U P i j (modulePresheafCechDifferentialZero P U a i j) =
      restrict P inf_le_right (singleSection U P j (a j)) -
        restrict P inf_le_left (singleSection U P i (a i)) := by
  change pairSection U P i j
    (modulePresheafCechRes P U (show ({j} : Finset I) ⊆ {i, j} by simp) (a j) -
      modulePresheafCechRes P U (show ({i} : Finset I) ⊆ {i, j} by simp) (a i)) = _
  rw [map_sub]
  apply congrArg₂ (· - ·) <;> apply modulePresheafSectionCongr_restrict

private theorem first_eq_alternating_sum (b : ModulePresheafCechOne P U) (i j k : I) :
    tripleSection U P i j k (modulePresheafCechDifferentialOne P U b i j k) =
      restrict P (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (pairSection U P j k (b j k)) -
        restrict P (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (pairSection U P i k (b i k)) +
        restrict P inf_le_left (pairSection U P i j (b i j)) := by
  change tripleSection U P i j k
    (modulePresheafCechRes P U (show ({j, k} : Finset I) ⊆ {i, j, k} by simp) (b j k) -
      modulePresheafCechRes P U (show ({i, k} : Finset I) ⊆ {i, j, k} by simp) (b i k) +
        modulePresheafCechRes P U (show ({i, j} : Finset I) ⊆ {i, j, k} by simp) (b i j)) = _
  rw [map_add, map_sub]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· - ·) <;> apply modulePresheafSectionCongr_restrict
  · apply modulePresheafSectionCongr_restrict


/-- Intrinsic holomorphic cocycles on pairwise overlaps define cycles
in the finite-intersection Čech complex. -/
def topologicalModuleCechOneCycle
    (v : ∀ i j, P.obj (op (U i ⊓ U j)))
    (hv : ∀ i j k,
      restrict P (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (v i k) =
        (restrict P inf_le_left (v i j) +
          restrict P (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (v j k) :
            P.obj (op (U i ⊓ U j ⊓ U k)))) :
    (modulePresheafCechDifferentialOne P U).ker := by
  let b (i j : I) := (pairSection U P i j).symm (v i j)
  refine ⟨b, ?_⟩
  funext i j k
  apply (tripleSection U P i j k).injective
  change tripleSection U P i j k (modulePresheafCechDifferentialOne P U b i j k) =
    tripleSection U P i j k 0
  rw [first_eq_alternating_sum, map_zero]
  simp only [b, LinearEquiv.apply_symm_apply]
  rw [hv]
  abel

/-- Interpret a first Čech cocycle as sections on pairwise overlaps. -/
def topologicalModuleCechCycleToOverlaps :
    (modulePresheafCechDifferentialOne P U).ker →ₗ[K] (∀ i j, P.obj (op (U i ⊓ U j))) :=
  LinearMap.pi fun i => LinearMap.pi fun j =>
    (pairSection U P i j).toLinearMap.comp
      ((LinearMap.proj j).comp ((LinearMap.proj i).comp (modulePresheafCechDifferentialOne P U).ker.subtype))

theorem topologicalModuleCechCycleToOverlaps_injective :
    Function.Injective (topologicalModuleCechCycleToOverlaps U P) := by
  intro b d h
  apply Subtype.ext
  funext i j
  apply (pairSection U P i j).injective
  exact congrFun (congrFun h i) j

theorem topologicalModuleCechCycleToOverlaps_apply
    (v : ∀ i j, P.obj (op (U i ⊓ U j)))
    (hv : ∀ i j k,
      restrict P (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (v i k) =
        (restrict P inf_le_left (v i j) +
          restrict P (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (v j k) :
            P.obj (op (U i ⊓ U j ⊓ U k)))) :
    topologicalModuleCechCycleToOverlaps U P (topologicalModuleCechOneCycle U P v hv) = v := by
  funext i j
  exact (pairSection U P i j).apply_symm_apply (v i j)

set_option backward.isDefEq.respectTransparency false in
/-- A Čech cocycle whose class is zero is the difference of sections
on the covering opens. -/
theorem topologicalModuleCechCycle_exists_boundary
    (b : (modulePresheafCechDifferentialOne P U).ker)
    (hb : (Submodule.Quotient.mk b : ModulePresheafCechHOne P U) = 0) :
    ∃ a : ∀ i, P.obj (op (U i)), ∀ i j,
      topologicalModuleCechCycleToOverlaps U P b i j =
        restrict P inf_le_right (a j) - restrict P inf_le_left (a i) := by
  let d := cechOneBoundaries (modulePresheafCechDifferentialZero P U)
    (modulePresheafCechDifferentialOne P U) (modulePresheafCech_square P U)
  obtain ⟨u, hu⟩ := (Submodule.Quotient.mk_eq_zero d.range).mp hb
  refine ⟨fun i => singleSection U P i (u i), ?_⟩
  intro i j
  have h := congrFun (congrFun (congrArg Subtype.val hu) i) j
  change modulePresheafCechDifferentialZero P U u i j = b.val i j at h
  change pairSection U P i j (b.val i j) = _
  rw [← h, zeroth_eq_difference]

set_option backward.isDefEq.respectTransparency false in
/-- Adding the differences of restrictions of a zero-cochain leaves
the first Čech class unchanged. -/
theorem topologicalModuleCechOneCycle_class_eq_of_boundary
    (v w : ∀ i j, P.obj (op (U i ⊓ U j)))
    (hv : ∀ i j k,
      restrict P (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (v i k) =
        (restrict P inf_le_left (v i j) +
          restrict P (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (v j k) :
            P.obj (op (U i ⊓ U j ⊓ U k))))
    (hw : ∀ i j k,
      restrict P (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (w i k) =
        (restrict P inf_le_left (w i j) +
          restrict P (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (w j k) :
            P.obj (op (U i ⊓ U j ⊓ U k))))
    (a : ∀ i, P.obj (op (U i)))
    (ha : ∀ i j, w i j - v i j = restrict P inf_le_right (a j) - restrict P inf_le_left (a i)) :
    (Submodule.Quotient.mk (topologicalModuleCechOneCycle U P w hw) : ModulePresheafCechHOne P U) =
      Submodule.Quotient.mk (topologicalModuleCechOneCycle U P v hv) := by
  let b := topologicalModuleCechOneCycle U P v hv
  let b' := topologicalModuleCechOneCycle U P w hw
  let u (i : I) := (singleSection U P i).symm (a i)
  let d := cechOneBoundaries (modulePresheafCechDifferentialZero P U)
    (modulePresheafCechDifferentialOne P U) (modulePresheafCech_square P U)
  have hDiff : d u = b' - b := by
    apply Subtype.ext
    funext i j
    apply (pairSection U P i j).injective
    change pairSection U P i j (modulePresheafCechDifferentialZero P U u i j) =
      pairSection U P i j ((pairSection U P i j).symm (w i j) - (pairSection U P i j).symm (v i j))
    rw [zeroth_eq_difference, map_sub]
    simpa only [u, LinearEquiv.apply_symm_apply] using (ha i j).symm
  change d.range.mkQ b' = d.range.mkQ b
  apply sub_eq_zero.mp
  rw [← map_sub, ← hDiff]
  exact (Submodule.Quotient.mk_eq_zero d.range).mpr ⟨u, rfl⟩


set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting intrinsic overlap cocycles agrees with the refinement
map on finite-intersection Čech cocycles. -/
theorem topologicalModuleCechOneCycle_refinement
    {J : Type} [DecidableEq J] (V : J → Opens T) (ρ : J → I) (hρ : ∀ j, V j ≤ U (ρ j))
    (v : ∀ i j, P.obj (op (U i ⊓ U j))) (w : ∀ i j, P.obj (op (V i ⊓ V j)))
    (hv : ∀ i j k,
      restrict P (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (v i k) =
        (restrict P inf_le_left (v i j) +
          restrict P (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (v j k) :
            P.obj (op (U i ⊓ U j ⊓ U k))))
    (hw : ∀ i j k,
      restrict P (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (w i k) =
        (restrict P inf_le_left (w i j) +
          restrict P (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (w j k) :
            P.obj (op (V i ⊓ V j ⊓ V k))))
    (h : ∀ j k, w j k = restrict P (inf_le_inf (hρ j) (hρ k)) (v (ρ j) (ρ k))) :
    modulePresheafCechRefinementCyclesOne P U V ρ hρ (topologicalModuleCechOneCycle U P v hv) =
      topologicalModuleCechOneCycle V P w hw := by
  apply Subtype.ext
  funext j k
  let d : ({j, k} : Finset J).inf V ≤ ({ρ j, ρ k} : Finset I).inf U := by
    simpa only [Finset.inf_insert, Finset.inf_singleton] using inf_le_inf (hρ j) (hρ k)
  let b := (pairSection U P (ρ j) (ρ k)).symm (v (ρ j) (ρ k))
  change P.map (homOfLE d).op b = (pairSection V P j k).symm (w j k)
  apply (pairSection V P j k).injective
  rw [LinearEquiv.apply_symm_apply]
  have ht := modulePresheafSectionCongr_restrict P
    (show ({ρ j, ρ k} : Finset I).inf U = U (ρ j) ⊓ U (ρ k) by simp)
    (show ({j, k} : Finset J).inf V = V j ⊓ V k by simp)
    d (inf_le_inf (hρ j) (hρ k)) b
  change pairSection V P j k (P.map (homOfLE d).op b) =
    restrict P (inf_le_inf (hρ j) (hρ k)) (pairSection U P (ρ j) (ρ k) b) at ht
  rw [ht, show pairSection U P (ρ j) (ρ k) b = v (ρ j) (ρ k) from LinearEquiv.apply_symm_apply _ _, h]

private theorem restrict_comp {U V W : Opens T} (h : U ≤ V) (g : V ≤ W) (x : P.obj (op W)) :
    restrict P h (restrict P g x) = restrict P (h.trans g) x := by
  change P.map (homOfLE h).op (P.map (homOfLE g).op x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private def cochainGlobalRestriction : P.obj (op (⊤ : Opens T)) →ₗ[K] ModulePresheafCechZero P U :=
  LinearMap.pi fun i => (singleSection U P i).symm.toLinearMap.comp (restrict P le_top)

private theorem cochainGlobalRestriction_ker (x : P.obj (op (⊤ : Opens T))) :
    cochainGlobalRestriction U P x ∈ (modulePresheafCechDifferentialZero P U).ker := by
  change modulePresheafCechDifferentialZero P U (cochainGlobalRestriction U P x) = 0
  funext i j
  apply (pairSection U P i j).injective
  change pairSection U P i j (modulePresheafCechDifferentialZero P U (cochainGlobalRestriction U P x) i j) =
    pairSection U P i j 0
  rw [zeroth_eq_difference, map_zero]
  simp only [cochainGlobalRestriction, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply, restrict_comp, sub_self]

variable (F : TopCat.Sheaf (ModuleCat.{u} K) T)

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- For an open cover, global sections are the zero-cocycles of the
Čech complex of the sheaf. -/
def topologicalModuleCechGlobalSectionsEquiv (hU : iSup U = ⊤) :
    F.obj.obj (op (⊤ : Opens T)) ≃ₗ[K] (modulePresheafCechDifferentialZero F.obj U).ker := by
  let q := cochainGlobalRestriction U F.obj
  let l := q.codRestrict _ (cochainGlobalRestriction_ker U F.obj)
  have glue (x : (modulePresheafCechDifferentialZero F.obj U).ker) :
      ∃! z : F.obj.obj (op ⊤), ∀ i, restrict F.obj le_top z = singleSection U F.obj i (x.val i) := by
    let v (i : I) := singleSection U F.obj i (x.val i)
    have hv : TopCat.Presheaf.IsCompatible F.obj U v := by
      intro i j
      have h := congrArg (fun b : ModulePresheafCechOne F.obj U => b i j) x.property
      have h' := zeroth_eq_difference U F.obj x.val i j
      rw [show modulePresheafCechDifferentialZero F.obj U x.val i j = 0 from h, map_zero] at h'
      exact (sub_eq_zero.mp h'.symm).symm
    exact F.existsUnique_gluing' U ⊤ (fun _ => homOfLE le_top) hU.ge v hv
  refine LinearEquiv.ofBijective l ⟨?_, ?_⟩
  · intro x y h
    let v := l x
    obtain ⟨z, hz, hUnique⟩ := glue v
    have hx (i : I) : restrict F.obj le_top x = singleSection U F.obj i (v.val i) :=
      ((singleSection U F.obj i).apply_symm_apply _).symm
    have hy (i : I) : restrict F.obj le_top y = singleSection U F.obj i (v.val i) := by
      have hy' : restrict F.obj le_top y = singleSection U F.obj i ((l y).val i) :=
        ((singleSection U F.obj i).apply_symm_apply _).symm
      rw [← h] at hy'
      exact hy'
    exact (hUnique x hx).trans (hUnique y hy).symm
  · intro x
    obtain ⟨z, hz, _⟩ := glue x
    refine ⟨z, Subtype.ext ?_⟩
    funext i
    exact (singleSection U F.obj i).injective
      (((singleSection U F.obj i).apply_symm_apply _).trans (hz i))

set_option backward.isDefEq.respectTransparency false in
/-- The global-section equivalence restricts the section to each
single-chart term. -/
theorem topologicalModuleCechGlobalSectionsEquiv_apply (hU : iSup U = ⊤)
    (x : F.obj.obj (op (⊤ : Opens T))) (i : I) :
    (topologicalModuleCechGlobalSectionsEquiv U F hU x).val i =
      F.obj.map (homOfLE (le_top : ({i} : Finset I).inf U ≤ ⊤)).op x := by
  let W := ({i} : Finset I).inf U
  change cochainGlobalRestriction U F.obj x i = _
  apply (singleSection U F.obj i).injective
  rw [show cochainGlobalRestriction U F.obj x i =
    (singleSection U F.obj i).symm (restrict F.obj le_top x) from rfl, LinearEquiv.apply_symm_apply]
  exact (modulePresheafSectionCongr_restrict F.obj rfl
    (Finset.inf_singleton (f := U) (b := i)) (le_top : W ≤ ⊤) le_top x).symm

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The identification with zero-cocycles is natural in the sheaf. -/
theorem topologicalModuleCechGlobalSectionsEquiv_naturality
    {G : TopCat.Sheaf (ModuleCat.{u} K) T} (f : F ⟶ G) (hU : iSup U = ⊤)
    (x : F.obj.obj (op (⊤ : Opens T))) :
    (topologicalModuleCechGlobalSectionsEquiv U G hU (f.hom.app (op ⊤) x)).val =
      (modulePresheafCechMap f.hom U).τ₁ (topologicalModuleCechGlobalSectionsEquiv U F hU x).val := by
  funext i
  let W := ({i} : Finset I).inf U
  have h₀ (F' : TopCat.Presheaf (ModuleCat.{u} K) T) (y : F'.obj (op (⊤ : Opens T))) :
      cochainGlobalRestriction U F' y i = F'.map (homOfLE (show W ≤ ⊤ from le_top)).op y := by
    apply (singleSection U F' i).injective
    rw [show cochainGlobalRestriction U F' y i =
      (singleSection U F' i).symm (restrict F' le_top y) from rfl, LinearEquiv.apply_symm_apply]
    exact (modulePresheafSectionCongr_restrict F' rfl (Finset.inf_singleton (f := U) (b := i)) le_top le_top y).symm
  change cochainGlobalRestriction U G.obj (f.hom.app (op ⊤) x) i =
    f.hom.app (op W) (cochainGlobalRestriction U F.obj x i)
  rw [h₀, h₀]
  exact (ConcreteCategory.congr_hom (f.hom.naturality (homOfLE (show W ≤ ⊤ from le_top)).op) x).symm

set_option maxHeartbeats 5000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A topological sheaf of modules with surjective restrictions has an
exact first Čech differential over every finite open family. -/
theorem topologicalModuleCech_exact_of_surjective_restrictions [Fintype I]
    (hSurj : ∀ {V W : Opens T} (h : V ≤ W), Function.Surjective (restrict F.obj h)) :
    Function.Exact (modulePresheafCechDifferentialZero F.obj U) (modulePresheafCechDifferentialOne F.obj U) := by
  let G := (sheafCompose (Opens.grothendieckTopology T) (forget₂ (ModuleCat.{u} K) AddCommGrpCat.{u})).obj F
  have hExact : AdditivePresheafCechOneExact U G.obj :=
    additivePresheafCechOneExact_of_surjective_restrictions U G hSurj
  intro b
  constructor
  · intro hb
    let v (i j : I) := pairSection U F.obj i j (b i j)
    have hv (i j k : I) :
        restrict F.obj (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (v i k) =
          (restrict F.obj inf_le_left (v i j) +
            restrict F.obj (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (v j k) :
              F.obj.obj (op (U i ⊓ U j ⊓ U k))) := by
      have h := congrArg (fun p : ModulePresheafCechTwo F.obj U => p i j k) hb
      have h' := first_eq_alternating_sum U F.obj b i j k
      rw [show modulePresheafCechDifferentialOne F.obj U b i j k = 0 from h, map_zero] at h'
      let c₀ : F.obj.obj (op (U i ⊓ U j ⊓ U k)) := restrict F.obj inf_le_left (v i j)
      let c₁ : F.obj.obj (op (U i ⊓ U j ⊓ U k)) := restrict F.obj (le_inf (inf_le_left.trans inf_le_left) inf_le_right) (v i k)
      let c₂ : F.obj.obj (op (U i ⊓ U j ⊓ U k)) := restrict F.obj (le_inf (inf_le_left.trans inf_le_right) inf_le_right) (v j k)
      change 0 = c₂ - c₁ + c₀ at h'
      change c₁ = c₀ + c₂
      calc
        c₁ = c₀ + c₂ - (c₂ - c₁ + c₀) := by abel
        _ = c₀ + c₂ := by rw [← h', sub_zero]
    obtain ⟨a, ha⟩ := hExact v hv
    have ha' (i j : I) : v i j =
        restrict F.obj inf_le_right (a j) - restrict F.obj inf_le_left (a i) := ha i j
    let u (i : I) := (singleSection U F.obj i).symm (a i)
    refine ⟨u, ?_⟩
    funext i j
    apply (pairSection U F.obj i j).injective
    rw [zeroth_eq_difference]
    simpa only [u, LinearEquiv.apply_symm_apply] using (ha' i j).symm
  · rintro ⟨a, rfl⟩
    exact modulePresheafCech_square F.obj U a

end

end Uniruledness.AbelianCover
