import Uniruledness.AbelianCover.ModuleCechLifting

/-!
# First Čech vanishing for surjective module restriction maps
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable {X : Scheme.{u}} {ι : Type*} (U : ι → X.Opens) (M : X.Modules)

private theorem res_comp {T V W : X.Opens} (h : T ≤ V) (g : V ≤ W) (x : Γ(M, W)) :
    moduleRes M h (moduleRes M g x) = moduleRes M (h.trans g) x := by
  change M.presheaf.map (homOfLE h).op (M.presheaf.map (homOfLE g).op x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

private theorem res_self {T : X.Opens} (x : Γ(M, T)) :
    moduleRes M (le_rfl : T ≤ T) x = x := by
  have h : (homOfLE (le_rfl : T ≤ T)).op = 𝟙 (op T) := Subsingleton.elim _ _
  change M.presheaf.map _ x = x
  rw [h]
  exact ConcreteCategory.congr_hom (M.presheaf.map_id (op T)) x

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
/-- A sheaf of modules with surjective restrictions has trivial first
Čech cohomology for a finite family of opens. The finite induction
extends a partial primitive from the union of the previous overlaps. -/
theorem moduleCechOneExact_of_surjective_restrictions [Fintype ι]
    (hExt : ∀ {V W : X.Opens} (h : V ≤ W), Function.Surjective (moduleRes M h)) :
    ModuleCechOneExact U M := by
  classical
  intro b hb
  have hRestrict {W : X.Opens} (i j k : ι) (hi : W ≤ U i) (hj : W ≤ U j) (hk : W ≤ U k) :
      moduleRes M (le_inf hi hk) (b i k) =
        moduleRes M (le_inf hi hj) (b i j) + moduleRes M (le_inf hj hk) (b j k) := by
    have h := congrArg (fun x => moduleRes M (le_inf (le_inf hi hj) hk) x) (hb i j k)
    simpa only [map_add, res_comp] using h
  have hDiagonal (i : ι) : b i i = 0 := by
    have h := hRestrict i i i (W := U i ⊓ U i) inf_le_left inf_le_left inf_le_left
    simp only [res_self] at h
    exact (add_left_cancel ((add_zero (b i i)).trans h)).symm
  have hPartial (S : Finset ι) :
      ∃ a : ∀ i, Γ(M, U i), ∀ i ∈ S, ∀ j ∈ S,
        b i j = moduleRes M inf_le_right (a j) - moduleRes M inf_le_left (a i) := by
    induction S using Finset.induction_on with
    | empty =>
      exact ⟨0, fun i hi => (Finset.notMem_empty i hi).elim⟩
    | insert p S hp ih =>
      obtain ⟨a, ha⟩ := ih
      let W (i : S) : X.Opens := U i.val ⊓ U p
      let P := iSup W
      let y (i : S) : Γ(M, W i) := b i.val p + moduleRes M inf_le_left (a i.val)
      have hY : TopCat.Presheaf.IsCompatible M.presheaf W y := by
        intro i j
        let T := W i ⊓ W j
        have hi : T ≤ U i.val := inf_le_left.trans inf_le_left
        have hj : T ≤ U j.val := inf_le_right.trans inf_le_left
        have hP : T ≤ U p := inf_le_left.trans inf_le_right
        have hB := hRestrict i.val j.val p hi hj hP
        have hA := congrArg (fun x => moduleRes M (le_inf hi hj) x) (ha i.val i.property j.val j.property)
        simp only [map_sub, res_comp] at hA
        change moduleRes M inf_le_left (y i) = moduleRes M inf_le_right (y j)
        simp only [y, map_add]
        have hRi := res_comp M (inf_le_left : T ≤ W i) (inf_le_left : W i ≤ U i.val) (a i.val)
        have hRj := res_comp M (inf_le_right : T ≤ W j) (inf_le_left : W j ≤ U j.val) (a j.val)
        rw [hRi, hRj]
        rw [show moduleRes M (inf_le_left : T ≤ W i) (b i.val p) =
          moduleRes M (le_inf hi hj) (b i.val j.val) + moduleRes M (inf_le_right : T ≤ W j) (b j.val p)
          from hB, hA]
        abel
      let F : TopCat.Sheaf AddCommGrpCat (TopCat.of X) := ⟨M.presheaf, M.isSheaf⟩
      have hP : P ≤ U p := iSup_le fun _ => inf_le_right
      let ρ (i : S) : W i ⟶ P := homOfLE (le_iSup W i)
      obtain ⟨z, hz, _⟩ := F.existsUnique_gluing' W P ρ le_rfl y hY
      obtain ⟨v, hv⟩ := hExt hP z
      have hv' (i : ι) (hi : i ∈ S) :
          moduleRes M (inf_le_right : U i ⊓ U p ≤ U p) v = y ⟨i, hi⟩ := by
        have h := hz ⟨i, hi⟩
        change moduleRes M (le_iSup W ⟨i, hi⟩) z = y ⟨i, hi⟩ at h
        rw [← hv, res_comp] at h
        exact h
      have hvLeft (i : ι) (hi : i ∈ S) :
          b i p = moduleRes M inf_le_right v - moduleRes M inf_le_left (a i) := by
        rw [hv' i hi]
        exact (add_sub_cancel_right (b i p) _).symm
      have hvRight (i : ι) (hi : i ∈ S) :
          b p i = moduleRes M inf_le_right (a i) - moduleRes M inf_le_left v := by
        let T := U p ⊓ U i
        let q : T ≤ U i ⊓ U p := le_inf inf_le_right inf_le_left
        have h := congrArg (fun x => moduleRes M q x) (hvLeft i hi)
        simp only [map_sub, res_comp] at h
        have hOpp := hRestrict i p i (W := T) inf_le_right inf_le_left inf_le_right
        rw [hDiagonal, map_zero, res_self] at hOpp
        have hsum : (moduleRes M inf_le_left v - moduleRes M inf_le_right (a i)) + b p i = 0 := by
          rw [← h]
          exact hOpp.symm
        exact (eq_neg_of_add_eq_zero_right hsum).trans (by abel)
      let a' (i : ι) : Γ(M, U i) := if e : p = i then e ▸ v else a i
      refine ⟨a', ?_⟩
      intro i hi j hj
      by_cases hiEq : p = i
      · subst i
        by_cases hjEq : p = j
        · subst j
          rw [hDiagonal, sub_self]
        · have hjS := (Finset.mem_insert.mp hj).resolve_left (Ne.symm hjEq)
          simpa only [a', dif_pos rfl, dif_neg hjEq] using hvRight j hjS
      · have hiS := (Finset.mem_insert.mp hi).resolve_left (Ne.symm hiEq)
        by_cases hjEq : p = j
        · subst j
          simpa only [a', dif_pos rfl, dif_neg hiEq] using hvLeft i hiS
        · have hjS := (Finset.mem_insert.mp hj).resolve_left (Ne.symm hjEq)
          simpa only [a', dif_neg hiEq, dif_neg hjEq] using ha i hiS j hjS
  obtain ⟨a, ha⟩ := hPartial Finset.univ
  exact ⟨a, fun i j => ha i (Finset.mem_univ i) j (Finset.mem_univ j)⟩

end

end Uniruledness.AbelianCover
