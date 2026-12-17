import Uniruledness.AbelianCover.CotangentCechFamilyDecomposition
import Uniruledness.AbelianCover.CotangentCechHOneMap

/-!
# Splitting degree-one cocycles into a finite family of summands
-/

namespace Uniruledness.AbelianCover

open CategoryTheory Opposite

universe u

noncomputable section

variable {K L : Type u} [CommRing K] [CompleteLattice L] {ι : Type*} {I : Type}
  [Fintype ι] [DecidableEq I]
variable (P : Lᵒᵖ ⥤ ModuleCat.{u} K) (Q : ι → Lᵒᵖ ⥤ ModuleCat.{u} K)
  (j : ∀ a, Q a ⟶ P) (U : I → L)

set_option maxHeartbeats 4600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A closed cochain decomposes into closed components when the finite
family of summands assembles bijectively on the intersections. -/
theorem modulePresheafCechOne_exists_closed_family
    (h : ∀ J : Finset I, Function.Bijective (modulePresheafFamilyAssembly P Q j (op (J.inf U))))
    (x : ModulePresheafCechOne P U) (hx : modulePresheafCechDifferentialOne P U x = 0) :
    ∃ y : ∀ a : ι, ModulePresheafCechOne (Q a) U,
      x = ∑ a, (modulePresheafCechMap (j a) U).τ₂ (y a) ∧
      ∀ a, modulePresheafCechDifferentialOne (Q a) U (y a) = 0 := by
  classical
  let A (J : Finset I) := modulePresheafFamilyAssembly P Q j (op (J.inf U))
  choose q hq using fun i k => (h ({i, k} : Finset I)).surjective (x i k)
  let y (a : ι) : ModulePresheafCechOne (Q a) U := fun i k => q i k a
  let M (a : ι) := modulePresheafCechMap (j a) U
  let s (a : ι) : ModulePresheafCechOne P U := (M a).τ₂ (y a)
  have hSum : x = ∑ a, s a := by
    funext i k
    rw [Finset.sum_apply, Finset.sum_apply]
    have hh := hq i k
    unfold modulePresheafFamilyAssembly at hh
    rw [linearFamilyAssembly_apply] at hh
    exact hh.symm
  have hD :
      (∑ a : ι, (M a).τ₃ (modulePresheafCechDifferentialOne (Q a) U (y a))) = 0 := by
    calc
      _ = ∑ a, modulePresheafCechDifferentialOne P U (s a) :=
        Finset.sum_congr rfl (fun a _ => (ConcreteCategory.congr_hom (M a).comm₂₃ (y a)).symm)
      _ = modulePresheafCechDifferentialOne P U (∑ a, s a) := (map_sum _ _ _).symm
      _ = 0 := by rw [← hSum, hx]
  have hTriple (i k l : I) :
      A {i, k, l} (fun a => modulePresheafCechDifferentialOne (Q a) U (y a) i k l) = 0 := by
    have he := congrFun (congrFun (congrFun hD i) k) l
    rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply, Pi.zero_apply, Pi.zero_apply, Pi.zero_apply] at he
    unfold A modulePresheafFamilyAssembly
    rw [linearFamilyAssembly_apply]
    exact he
  refine ⟨y, hSum, fun a => ?_⟩
  funext i k l
  have he := hTriple i k l
  rw [← (A {i, k, l}).map_zero] at he
  exact congrFun ((h {i, k, l}).injective he) a

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- To represent all first Čech classes it suffices to represent
the closed cochains of each member of a finite direct sum. -/
theorem modulePresheafCechHOneMap_surjective_of_closed_family
    {L' : Type u} [CompleteLattice L'] {B : L'ᵒᵖ ⥤ ModuleCat.{u} K} {V : I → L'}
    (F : modulePresheafCechComplex B V ⟶ modulePresheafCechComplex P U)
    (h : ∀ J : Finset I, Function.Bijective (modulePresheafFamilyAssembly P Q j (op (J.inf U))))
    (represent : ∀ a (w : ModulePresheafCechOne (Q a) U),
      modulePresheafCechDifferentialOne (Q a) U w = 0 →
      ∃ (v : ModulePresheafCechOne B V) (τ : ModulePresheafCechZero P U),
        modulePresheafCechDifferentialOne B V v = 0 ∧
        (modulePresheafCechMap (j a) U).τ₂ w =
          (show ModulePresheafCechOne P U from F.τ₂ v) + modulePresheafCechDifferentialZero P U τ) :
    Function.Surjective (modulePresheafCechHOneMap F) := by
  classical
  let d₀ := modulePresheafCechDifferentialZero P U
  let d₁ := modulePresheafCechDifferentialOne P U
  let boundaries := cechOneBoundaries d₀ d₁ (modulePresheafCech_square P U)
  intro α
  obtain ⟨x, rfl⟩ := boundaries.range.mkQ_surjective α
  obtain ⟨w, hw, hClosed⟩ := modulePresheafCechOne_exists_closed_family P Q j U h x.val x.property
  choose v τ hv hRep using fun a => represent a (w a) (hClosed a)
  let b := ∑ a, v a
  let t := ∑ a, τ a
  have hb : modulePresheafCechDifferentialOne B V b = 0 := by
    rw [show b = ∑ a, v a from rfl, map_sum]
    simp only [hv, Finset.sum_const_zero]
  let G : ModulePresheafCechOne B V →ₗ[K] ModulePresheafCechOne P U := F.τ₂.hom
  have he : x.val = G b + d₀ t := by
    rw [hw]
    change _ = G (∑ a, v a) + d₀ (∑ a, τ a)
    rw [map_sum G, map_sum d₀, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun a _ => hRep a)
  let y : (modulePresheafCechDifferentialOne B V).ker := ⟨b, hb⟩
  let z := modulePresheafCechCyclesOneMap F y
  refine ⟨Submodule.Quotient.mk y, ?_⟩
  rw [modulePresheafCechHOneMap_apply_mk]
  have hx : x = z + boundaries t := Subtype.ext he
  change boundaries.range.mkQ z = boundaries.range.mkQ x
  rw [hx, map_add,
    show boundaries.range.mkQ (boundaries t) = 0 from (Submodule.Quotient.mk_eq_zero _).mpr ⟨t, rfl⟩,
    add_zero]

end

end Uniruledness.AbelianCover
