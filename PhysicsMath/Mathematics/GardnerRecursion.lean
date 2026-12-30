module

public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# Gardner's recursion in a ring with two commuting derivations

If `u_t + 6 u u_x + u_xxx = 0`, the formal power series `w` with `u = w + ε w_x - ε² w²` obeys
`w_t + (3 w² - 2 ε² w³ + w_xx)_x = 0`, so that each of its coefficients is the density of a
conservation law. Here `u` is an element of a commutative ring, and the derivatives are two
derivations that commute. Pure algebra; no physical assumption is used.

## Main definitions
- `gardnerDensity D u n`, `gardnerFlux D u n`

## Main results
- `gardnerDensity_conserved`: `D_t wₙ + D_x jₙ = 0`
-/

@[expose] public section

open PowerSeries Finset

namespace PhysicsMath.Mathematics

variable {K R : Type*} [CommRing K] [CommRing R] [Algebra K R]

/-- The densities `w₀ = u`, `w₁ = -u_x`, `wₙ = -(wₙ₋₁)_x + ∑_{i+j=n-2} wᵢ wⱼ`. -/
def gardnerDensity (D : Derivation K R R) (u : R) : ℕ → R
  | 0 => u
  | 1 => -D u
  | n + 2 => -D (gardnerDensity D u (n + 1))
      + ∑ i : Fin (n + 1), gardnerDensity D u i * gardnerDensity D u (n - i)

/-- The flux `jₙ = 3 ∑_{i+j=n} wᵢ wⱼ - 2 ∑_{i+j+k=n-2} wᵢ wⱼ wₖ + (wₙ)_xx`. -/
def gardnerFlux (D : Derivation K R R) (u : R) (n : ℕ) : R :=
  3 * ∑ a ∈ antidiagonal n, gardnerDensity D u a.1 * gardnerDensity D u a.2
    - 2 * (if 2 ≤ n then ∑ a ∈ antidiagonal (n - 2),
        (∑ b ∈ antidiagonal a.1, gardnerDensity D u b.1 * gardnerDensity D u b.2)
          * gardnerDensity D u a.2 else 0)
    + D (D (gardnerDensity D u n))

/-- A derivation applied to each coefficient of a power series. -/
private noncomputable def mapDeriv (D : Derivation K R R) : Derivation K R⟦X⟧ R⟦X⟧ :=
  Derivation.mk'
    { toFun := fun f => PowerSeries.mk fun n => D (coeff n f)
      map_add' := fun f g => by
        ext n
        simp
      map_smul' := fun c f => by
        ext n
        simp }
    fun f g => by
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, coeff_mk, coeff_mul, map_sum,
        Derivation.leibniz, map_add, sum_add_distrib]
      congr 1
      rw [← Finset.Nat.sum_antidiagonal_swap]
      rfl

private theorem coeff_mapDeriv (D : Derivation K R R) (f : R⟦X⟧) (n : ℕ) :
    coeff n (mapDeriv D f) = D (coeff n f) := by
  change coeff n (PowerSeries.mk fun m => D (coeff m f)) = D (coeff n f)
  rw [coeff_mk]

private theorem mapDeriv_X (D : Derivation K R R) : mapDeriv D (X : R⟦X⟧) = 0 := by
  ext n
  rw [coeff_mapDeriv, coeff_X, map_zero]
  split_ifs <;> simp

private theorem mapDeriv_C (D : Derivation K R R) (a : R) : mapDeriv D (C a) = C (D a) := by
  ext n
  rw [coeff_mapDeriv, coeff_C, coeff_C]
  split_ifs <;> simp

private theorem mapDeriv_comm {D E : Derivation K R R} (h : ∀ a, D (E a) = E (D a)) (f : R⟦X⟧) :
    mapDeriv D (mapDeriv E f) = mapDeriv E (mapDeriv D f) := by
  ext n
  simp only [coeff_mapDeriv, h]

/-- **Gardner's conservation laws**: if `D_t u + 6 u D_x u + D_x³ u = 0`, then
`D_t wₙ + D_x jₙ = 0` for every `n`. -/
theorem gardnerDensity_conserved {Dx Dt : Derivation K R R} (hc : ∀ a, Dt (Dx a) = Dx (Dt a))
    {u : R} (hu : Dt u + 6 * u * Dx u + Dx (Dx (Dx u)) = 0) (n : ℕ) :
    Dt (gardnerDensity Dx u n) + Dx (gardnerFlux Dx u n) = 0 := by
  set W : R⟦X⟧ := PowerSeries.mk (gardnerDensity Dx u) with hW
  set x := mapDeriv Dx with hx
  set t := mapDeriv Dt with ht
  have rec' : C u = W + X * x W - X ^ 2 * W ^ 2 := by
    ext m
    rcases m with _ | _ | m
    · simp [hW, gardnerDensity, hx, sq]
    · simp [hW, gardnerDensity, hx, coeff_mapDeriv, PowerSeries.coeff_X_pow_mul']
    · have h2 : coeff (m + 2) (X ^ 2 * W ^ 2) = coeff m (W ^ 2) := coeff_X_pow_mul _ _ _
      have e : coeff m (W ^ 2)
          = ∑ i : Fin (m + 1), gardnerDensity Dx u i * gardnerDensity Dx u (m - i) := by
        rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          ← Fin.sum_univ_eq_sum_range]
        simp [hW]
      rw [map_sub, map_add, h2, e, coeff_succ_X_mul, hx, coeff_mapDeriv, hW, coeff_mk, coeff_mk,
        coeff_C, ite_eq_right (by omega), gardnerDensity]
      ring
  set G : R⟦X⟧ := t W + x (3 * W ^ 2 - 2 * X ^ 2 * W ^ 3 + x (x W)) with hG
  -- the equation of `u`, written with `w`
  have factor : G + X * x G - 2 * X ^ 2 * W * G = 0 := by
    have h0 : t (C u) + 6 * C u * x (C u) + x (x (x (C u))) = 0 := by
      have h := congrArg (C : R →+* R⟦X⟧) hu
      simpa only [map_add, map_mul, map_zero, map_ofNat, hx, ht, mapDeriv_C] using h
    have comm : ∀ f, t (x f) = x (t f) := mapDeriv_comm hc
    rw [rec'] at h0
    rw [hG]
    have hX : x X = 0 := mapDeriv_X Dx
    have hX' : t X = 0 := mapDeriv_X Dt
    have three : x 3 = 0 := Derivation.map_natCast x 3
    have two : x 2 = 0 := Derivation.map_natCast x 2
    simp only [map_add, map_sub, Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul,
      nsmul_eq_mul, hX, hX', comm, three, two, mul_zero, add_zero, smul_zero] at h0 ⊢
    push_cast at h0 ⊢
    simp only [three, two, map_zero, Derivation.map_one_eq_zero, pow_one, pow_zero, one_mul,
      mul_zero, zero_mul, add_zero] at h0 ⊢
    linear_combination h0
  have zero : G = 0 := by
    have key : ∀ m, (X : R⟦X⟧) ^ m ∣ G := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hx' : (X : R⟦X⟧) ^ m ∣ x G := by
          rw [X_pow_dvd_iff] at ih ⊢
          intro d hd
          rw [hx, coeff_mapDeriv, ih d hd, map_zero]
        have e : G = X * (2 * X * W * G - x G) := by linear_combination factor
        rw [e, pow_succ']
        exact mul_dvd_mul_left X (dvd_sub (dvd_mul_of_dvd_right ih _) hx')
    ext m
    exact (X_pow_dvd_iff.1 (key (m + 1))) m (Nat.lt_succ_self m)
  have h := congrArg (coeff n) zero
  rw [map_zero, hG, map_add, ht, hx, coeff_mapDeriv, coeff_mapDeriv, hW, coeff_mk, ← hW] at h
  have flux : coeff n (3 * W ^ 2 - 2 * X ^ 2 * W ^ 3 + mapDeriv Dx (mapDeriv Dx W))
      = gardnerFlux Dx u n := by
    have h3 : (3 : R⟦X⟧) = C 3 := (map_ofNat C 3).symm
    have h2 : (2 : R⟦X⟧) = C 2 := (map_ofNat C 2).symm
    have sq' : ∀ m, coeff m (W ^ 2)
        = ∑ a ∈ antidiagonal m, gardnerDensity Dx u a.1 * gardnerDensity Dx u a.2 := fun m => by
      rw [sq, coeff_mul]
      simp [hW]
    have cube : ∀ m, coeff m (W ^ 3) = ∑ a ∈ antidiagonal m,
        (∑ b ∈ antidiagonal a.1, gardnerDensity Dx u b.1 * gardnerDensity Dx u b.2)
          * gardnerDensity Dx u a.2 := fun m => by
      rw [pow_succ, coeff_mul]
      exact sum_congr rfl fun a _ => by rw [sq', hW, coeff_mk]
    rw [map_add, map_sub, h3, h2, mul_assoc, coeff_C_mul, coeff_C_mul, sq', coeff_X_pow_mul',
      coeff_mapDeriv, coeff_mapDeriv, hW, coeff_mk, ← hW, cube, gardnerFlux]
  rwa [flux] at h

end PhysicsMath.Mathematics
