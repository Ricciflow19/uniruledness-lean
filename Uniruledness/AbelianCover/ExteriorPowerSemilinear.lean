import Mathlib.LinearAlgebra.ExteriorPower.Basic

/-!
# Exterior powers of semilinear maps
-/

namespace Uniruledness.AbelianCover

open Function

noncomputable section

variable {R S T M N P : Type*} [CommRing R] [CommRing S] [CommRing T]
variable [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
variable [Module R M] [Module S N] [Module T P]

variable {σ : R →+* S} {τ : S →+* T}

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A semilinear map induces the same change of scalars on exterior powers. -/
def exteriorPowerSemilinearMap (n : ℕ) (f : M →ₛₗ[σ] N) :
    (⋀[R]^n M) →ₛₗ[σ] (⋀[S]^n N) := by
  classical
  let W := ⋀[S]^n N
  letI : Module R W := Module.compHom W σ
  let v := exteriorPower.ιMulti S n (M := N)
  have hUpdate (x : Fin n → M) (i : Fin n) (a : M) :
      (fun j => f (update x i a j)) = update (fun j => f (x j)) i (f a) := by
    funext j
    by_cases h : j = i
    · subst j
      simp only [update_self]
    · simp only [update_of_ne h]
  let a : M [⋀^Fin n]→ₗ[R] W :=
    { toFun := fun x => v (f ∘ x)
      map_update_add' := fun x i p q => by
        change v (fun j => f (update x i (p + q) j)) =
          v (fun j => f (update x i p j)) + v (fun j => f (update x i q j))
        rw [hUpdate, hUpdate, hUpdate, map_add, v.map_update_add]
      map_update_smul' := fun x i r p => by
        change v (fun j => f (update x i (r • p) j)) =
          σ r • v (fun j => f (update x i p j))
        rw [hUpdate, hUpdate, map_smulₛₗ, v.map_update_smul]
      map_eq_zero_of_eq' := fun x i j h hne => v.map_eq_zero_of_eq (f ∘ x) (congrArg f h) hne }
  let g := exteriorPower.alternatingMapLinearEquiv a
  exact
    { toFun := g
      map_add' := g.map_add
      map_smul' := fun r p => g.map_smul r p }

@[simp]
theorem exteriorPowerSemilinearMap_wedge (n : ℕ) (f : M →ₛₗ[σ] N) (x : Fin n → M) :
    exteriorPowerSemilinearMap n f (exteriorPower.ιMulti R n x) =
      exteriorPower.ιMulti S n (f ∘ x) := by
  unfold exteriorPowerSemilinearMap
  exact exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ _

private theorem exteriorPowerSemilinearMap_ext (n : ℕ)
    {f g : (⋀[R]^n M) →ₛₗ[σ] (⋀[S]^n N)}
    (h : ∀ x : Fin n → M, f (exteriorPower.ιMulti R n x) = g (exteriorPower.ιMulti R n x)) :
    f = g := by
  ext x
  have hx : x ∈ Submodule.span R (Set.range (exteriorPower.ιMulti R n (M := M))) := by
    rw [exteriorPower.ιMulti_span]
    exact Submodule.mem_top
  refine Submodule.span_induction (p := fun x _ => f x = g x) ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨x, rfl⟩
    exact h x
  · simp only [map_zero]
  · intro x y _ _ hx hy
    simp only [map_add, hx, hy]
  · intro r x _ hx
    simp only [map_smulₛₗ, hx]

@[simp]
theorem exteriorPowerSemilinearMap_id (n : ℕ) :
    exteriorPowerSemilinearMap n (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  apply exteriorPowerSemilinearMap_ext
  intro x
  rw [exteriorPowerSemilinearMap_wedge]
  rfl

theorem exteriorPowerSemilinearMap_comp (n : ℕ) (f : M →ₛₗ[σ] N) (g : N →ₛₗ[τ] P) :
    exteriorPowerSemilinearMap n (g.comp f : M →ₛₗ[τ.comp σ] P) =
      (exteriorPowerSemilinearMap n g).comp (exteriorPowerSemilinearMap n f) := by
  apply exteriorPowerSemilinearMap_ext
  intro x
  simp only [LinearMap.comp_apply, exteriorPowerSemilinearMap_wedge]
  rfl

end

end Uniruledness.AbelianCover
