module

public import Mathlib.Algebra.MvPolynomial.Funext
public import PhysicsMath.Mathematics.Laguerre
public import PhysicsMath.Mathematics.SolidHarmonics
public import PhysicsMath.QuantumMechanics.Hydrogen.GroundState

/-!
# The excited states of the hydrogen atom

For an attractive Coulomb potential and every `n ≥ 1` the number `E_n = E₁/n²` is an eigenvalue of
`H`, with the eigenfunctions `P(x) L(‖x‖) e^{-‖x‖/(n a₀)}`, where `P` is a solid harmonic of degree
`l < n` and `L(r) = M(2r/(n a₀))` with the Laguerre polynomial `M` of degree `n - l - 1` and index
`2l + 1`. The multiplicity of `E_n` is at least `n²`. The assumptions are those of
`Hamiltonian.lean`.

## Main definitions
- `HydrogenAtom.energyLevel n`: `E_n = E₁/n²`
- `HydrogenAtom.radialProfile n l`: the radial factor
- `HydrogenAtom.eigenstate`: `P(x) L(‖x‖) e^{-‖x‖/(n a₀)}` as a vector of `L²(ℝ³)`, not normalized

## Main results
- `HydrogenAtom.hamiltonian_eigenstate`: `H ψ = E_n ψ`
- `HydrogenAtom.isEigenvalue_energyLevel`: **every `E_n` is an eigenvalue**
- `HydrogenAtom.exists_linearIndependent_eigenvectors`: **the multiplicity of `E_n` is at least
  `n²`**

## Not covered
It is not proved here that the `E_n` are the only eigenvalues, nor that the multiplicity is exactly
`n²`.

## References
- E. Schrödinger, *Quantisierung als Eigenwertproblem*, Ann. Phys. **384**, 361 (1926)
- L. D. Landau, E. M. Lifshitz, *Quantum Mechanics*, §36
-/

@[expose] public section

open MeasureTheory Polynomial
open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Hydrogen

open Mathematics Unbounded

namespace HydrogenAtom

variable (o : HydrogenAtom)

/-- The `n`-th energy level `E_n = E₁/n²`, `n ≥ 1`. -/
noncomputable def energyLevel (n : ℕ) : ℝ := o.groundStateEnergy / n ^ 2

/-- The polynomial `L(r) = M(2 r/(n a₀))` with the Laguerre polynomial `M` of degree `n - l - 1` and
index `2l + 1`. -/
noncomputable def radialPolynomial (n l : ℕ) : ℝ[X] :=
  (laguerre (n - l - 1) (2 * l + 1)).comp (C (2 * (o.inverseRadius / n)) * X)

/-- The radial factor `L(r) e^{-r/(n a₀)}`. -/
noncomputable def radialProfile (n l : ℕ) (r : ℝ) : ℝ :=
  (o.radialPolynomial n l).eval r * Real.exp (-(o.inverseRadius / n) * r)

theorem radialPolynomial_eval_zero (n l : ℕ) : (o.radialPolynomial n l).eval 0 = 1 := by
  rw [radialPolynomial, eval_comp, eval_mul, eval_X, mul_zero, eval_zero_laguerre]

theorem continuous_radialProfile (n l : ℕ) : Continuous (o.radialProfile n l) :=
  (Polynomial.continuous _).mul (by fun_prop)

private theorem rate_pos (hκ : 0 < o.coupling) {n : ℕ} (hn : 0 < n) :
    0 < o.inverseRadius / n :=
  div_pos (o.inverseRadius_pos hκ) (Nat.cast_pos.mpr hn)

/-- The radial polynomial solves `r L'' + (2l + 2 - 2βr) L' + 2β (n - l - 1) L = 0` with
`β = 1/(n a₀)`. -/
private theorem radialPolynomial_equation {n l : ℕ} (hl : l < n) (r : ℝ) :
    r * (derivative (derivative (o.radialPolynomial n l))).eval r
      + (2 * (l : ℝ) + 2 - 2 * (o.inverseRadius / n) * r)
        * (derivative (o.radialPolynomial n l)).eval r
      + 2 * (o.inverseRadius / n) * ((n : ℝ) - l - 1) * (o.radialPolynomial n l).eval r = 0 := by
  set β := o.inverseRadius / n with hβ
  have h := congrArg (eval (2 * β * r)) (laguerre_equation (n - l - 1) (2 * l + 1))
  simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, eval_zero] at h
  have hN : ((n - l - 1 : ℕ) : ℝ) = (n : ℝ) - l - 1 := by
    rw [Nat.sub_sub, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [hN] at h
  have hd : derivative (o.radialPolynomial n l)
      = C (2 * β) * (derivative (laguerre (n - l - 1) (2 * l + 1))).comp (C (2 * β) * X) := by
    rw [radialPolynomial, ← hβ, derivative_comp, derivative_C_mul, derivative_X, mul_one]
  have hdd : derivative (derivative (o.radialPolynomial n l))
      = C (2 * β) * (C (2 * β)
        * (derivative (derivative (laguerre (n - l - 1) (2 * l + 1)))).comp (C (2 * β) * X)) := by
    rw [hd, derivative_C_mul, derivative_comp, derivative_C_mul, derivative_X, mul_one]
  rw [hdd, hd, radialPolynomial, ← hβ]
  simp only [eval_mul, eval_comp, eval_C, eval_X]
  push_cast at h
  linear_combination 2 * β * h

private theorem exists_isDecayingProfile (hκ : 0 < o.coupling) {n : ℕ} (hn : 0 < n) (l : ℕ) :
    ∃ A, IsDecayingProfile (o.radialProfile n l)
      (fun r => (derivative (o.radialPolynomial n l)
          - C (o.inverseRadius / n) * o.radialPolynomial n l).eval r
        * Real.exp (-(o.inverseRadius / n) * r))
      (fun r => (derivative (derivative (o.radialPolynomial n l)
          - C (o.inverseRadius / n) * o.radialPolynomial n l)
          - C (o.inverseRadius / n) * (derivative (o.radialPolynomial n l)
            - C (o.inverseRadius / n) * o.radialPolynomial n l)).eval r
        * Real.exp (-(o.inverseRadius / n) * r)) A (o.inverseRadius / n / 2) :=
  exists_isDecayingProfile_polynomial_mul_exp _ (o.rate_pos hκ hn)

/-- `P(x) L(‖x‖) e^{-‖x‖/(n a₀)}` is square integrable. -/
theorem memLp_eigenstate (hκ : 0 < o.coupling) {n l : ℕ} (hn : 0 < n)
    {p : MvPolynomial (Fin 3) ℂ} (hp : p.IsHomogeneous l) :
    MemLp (radialFun p (o.radialProfile n l)) 2 := by
  obtain ⟨A, hg⟩ := o.exists_isDecayingProfile hκ hn l
  exact memLp_radialFun hp hg

/-- **The eigenfunction** `P(x) L(‖x‖) e^{-‖x‖/(n a₀)}`, not normalized. -/
noncomputable def eigenstate (hκ : 0 < o.coupling) {n l : ℕ} (hn : 0 < n)
    {p : MvPolynomial (Fin 3) ℂ} (hp : p.IsHomogeneous l) : L²(ℝ³) :=
  (o.memLp_eigenstate hκ hn hp).toLp _

theorem eigenstate_ae (hκ : 0 < o.coupling) {n l : ℕ} (hn : 0 < n)
    {p : MvPolynomial (Fin 3) ℂ} (hp : p.IsHomogeneous l) :
    o.eigenstate hκ hn hp =ᵐ[volume] radialFun p (o.radialProfile n l) :=
  (o.memLp_eigenstate hκ hn hp).coeFn_toLp

/-- **`H ψ = E_n ψ`** for `ψ = P(x) L(‖x‖) e^{-‖x‖/(n a₀)}` with a solid harmonic `P` of degree
`l < n`. -/
theorem hamiltonian_eigenstate (hκ : 0 < o.coupling) {n l : ℕ} (hn : 0 < n) (hl : l < n)
    {p : MvPolynomial (Fin 3) ℂ} (hp : IsSolidHarmonic l p) :
    ∃ h : o.eigenstate hκ hn hp.isHomogeneous ∈ o.hamiltonian.1.domain,
      o.hamiltonian.1 ⟨_, h⟩
        = (o.energyLevel n : ℂ) • o.eigenstate hκ hn hp.isHomogeneous := by
  obtain ⟨A, hg⟩ := o.exists_isDecayingProfile hκ hn l
  refine o.hamiltonian_radial hp hg (E := o.energyLevel n) fun r hr => ?_
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  set β := o.inverseRadius / n with hβ
  have hE : o.energyLevel n = -(o.kineticCoeff * β ^ 2) := by
    have h1 := o.kineticCoeff_mul_inverseRadius_sq
    have e : o.groundStateEnergy = -(o.kineticCoeff * o.inverseRadius ^ 2) := by
      rw [h1, neg_neg]
    rw [energyLevel, e, hβ, div_pow, neg_div, mul_div_assoc]
  have hC : o.coupling = o.kineticCoeff * (2 * (β * n)) := by
    rw [hβ, div_mul_cancel₀ _ hn0, o.kineticCoeff_mul_inverseRadius]
  have hode := o.radialPolynomial_equation hl r
  rw [← hβ] at hode
  simp only [eval_sub, eval_mul, eval_C, derivative_sub, derivative_C_mul, radialProfile, ← hβ]
  rw [hE, hC]
  field_simp
  linear_combination -o.kineticCoeff * hode

/-- The functions `P_l(x) L_l(‖x‖) e^{-‖x‖/(n a₀)}`, `l < n`, are linearly independent: their sum
vanishes only if every `P_l` vanishes. -/
private theorem eq_zero_of_sum_radialFun_eq_zero {n : ℕ}
    (P : Fin n → MvPolynomial (Fin 3) ℂ) (hP : ∀ l : Fin n, (P l).IsHomogeneous l)
    (h : ∀ x : ℝ³, ∑ l, radialFun (P l) (o.radialProfile n l) x = 0) (l : Fin n) : P l = 0 := by
  have hval : ∀ (x : ℝ³) (l : Fin n), polyFun (P l) x = 0 := by
    intro x
    -- along the ray through `x` the sum is `e^{-t‖x‖/(n a₀)}` times a polynomial in `t`
    set Q : ℂ[X] := ∑ l : Fin n, C (polyFun (P l) x) * (X ^ (l : ℕ)
      * ((o.radialPolynomial n l).comp (C ‖x‖ * X)).map Complex.ofRealHom) with hQ
    have hhom : ∀ (l : Fin n) (t : ℝ), polyFun (P l) (t • x)
        = (t : ℂ) ^ (l : ℕ) * polyFun (P l) x := by
      intro l t
      rw [polyFun, polyFun, MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdeg : ∑ j, d j = (l : ℕ) := by
        have h1 := hP l (MvPolynomial.mem_support_iff.mp hd)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
        simpa using h1
      have e : ∏ j, (((t • x) j : ℝ) : ℂ) ^ d j
          = (t : ℂ) ^ (l : ℕ) * ∏ j, ((x j : ℝ) : ℂ) ^ d j := by
        simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_pow]
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
      rw [e]
      ring
    have hroot : ∀ t : ℝ, 0 < t → Q.eval (t : ℂ) = 0 := by
      intro t ht
      have h1 := h (t • x)
      have h2 : ∀ l : Fin n, radialFun (P l) (o.radialProfile n l) (t • x)
          = (t : ℂ) ^ (l : ℕ) * polyFun (P l) x * ((o.radialPolynomial n l).eval (‖x‖ * t) : ℝ)
            * (Real.exp (-(o.inverseRadius / n) * (‖x‖ * t)) : ℂ) := by
        intro l
        rw [radialFun, hhom, norm_smul, Real.norm_of_nonneg ht.le, mul_comm t, radialProfile]
        push_cast
        ring
      simp only [h2] at h1
      rw [← Finset.sum_mul] at h1
      have h3 := (mul_eq_zero.mp h1).resolve_right
        (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      rw [hQ, eval_finsetSum, ← h3]
      refine Finset.sum_congr rfl fun l _ => ?_
      have e : (((o.radialPolynomial n l).comp (C ‖x‖ * X)).map Complex.ofRealHom).eval (t : ℂ)
          = (((o.radialPolynomial n l).eval (‖x‖ * t) : ℝ) : ℂ) := by
        rw [show (t : ℂ) = Complex.ofRealHom t from rfl, eval_map_apply, eval_comp, eval_mul,
          eval_C, eval_X]
        rfl
      rw [eval_mul, eval_mul, eval_C, eval_pow, eval_X, e]
      ring
    have hQ0 : Q = 0 := by
      refine eq_zero_of_infinite_isRoot Q (Set.Infinite.mono (s := Complex.ofReal '' Set.Ioi 0) ?_
        ((Set.Ioi_infinite (0 : ℝ)).image Complex.ofReal_injective.injOn))
      rintro z ⟨t, ht, rfl⟩
      exact hroot t ht
    -- compare the coefficients from the lowest degree on
    have key : ∀ (m : ℕ) (l : Fin n), (l : ℕ) = m → polyFun (P l) x = 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro l hl
        have hc := congrArg (fun q : ℂ[X] => q.coeff m) hQ0
        simp only [hQ, finsetSum_coeff, coeff_C_mul, coeff_zero] at hc
        rw [Finset.sum_eq_single l] at hc
        · have h1 : (X ^ (l : ℕ) * ((o.radialPolynomial n l).comp (C ‖x‖ * X)).map
              Complex.ofRealHom).coeff m = 1 := by
            rw [hl, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, coeff_map,
              coeff_zero_eq_eval_zero, eval_comp, eval_mul, eval_X, mul_zero,
              radialPolynomial_eval_zero, map_one]
          rwa [h1, mul_one] at hc
        · intro j _ hj
          have hjm : (j : ℕ) ≠ m := fun h => hj (Fin.ext (h.trans hl.symm))
          rcases lt_or_gt_of_ne hjm with h | h
          · rw [ih _ h j rfl, zero_mul]
          · rw [coeff_X_pow_mul', ite_eq_right (not_le.mpr h), mul_zero]
        · exact fun h => absurd (Finset.mem_univ l) h
    exact fun l => key _ l rfl
  have hz : P l = 0 := by
    refine MvPolynomial.funext_set (fun _ => Set.range Complex.ofReal)
      (fun _ => Set.infinite_range_of_injective Complex.ofReal_injective) fun y hy => ?_
    have hy' : ∀ j, ∃ r : ℝ, (r : ℂ) = y j := fun j => hy j (Set.mem_univ j)
    choose r hr using hy'
    have h1 := hval (WithLp.toLp 2 r) l
    rw [polyFun] at h1
    rw [map_zero, ← h1]
    exact congrArg (fun z => MvPolynomial.eval z (P l)) (funext fun j => (hr j).symm)
  exact hz

/-- **The multiplicity of `E_n` is at least `n²`**: there are `n²` linearly independent
eigenvectors with the energy `E_n`. -/
theorem exists_linearIndependent_eigenvectors (hκ : 0 < o.coupling) {n : ℕ} (hn : 0 < n) :
    ∃ v : Fin (n ^ 2) → L²(ℝ³), LinearIndependent ℂ v ∧
      ∀ k, ∃ h : v k ∈ o.hamiltonian.1.domain,
        o.hamiltonian.1 ⟨v k, h⟩ = (o.energyLevel n : ℂ) • v k := by
  -- `2l + 1` independent solid harmonics of each degree `l < n`
  have hb : ∀ l : Fin n, ∃ b : Fin (2 * (l : ℕ) + 1) → solidHarmonics l,
      LinearIndependent ℂ b := fun l =>
    exists_linearIndependent_of_le_finrank (two_mul_add_one_le_finrank_solidHarmonics l)
  choose b hb using hb
  have hp : ∀ (l : Fin n) k, IsSolidHarmonic l (b l k : MvPolynomial (Fin 3) ℂ) := fun l k =>
    mem_solidHarmonics.mp (b l k).2
  set w : (Σ l : Fin n, Fin (2 * (l : ℕ) + 1)) → L²(ℝ³) := fun i =>
    o.eigenstate hκ hn (hp i.1 i.2).isHomogeneous with hw
  have hli : LinearIndependent ℂ w := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    set P : (l : Fin n) → solidHarmonics (l : ℕ) := fun l => ∑ k, a ⟨l, k⟩ • b l k with hPdef
    have hP0 : ∀ l : Fin n, (P l : MvPolynomial (Fin 3) ℂ) = 0 := by
      refine o.eq_zero_of_sum_radialFun_eq_zero (n := n) (fun l => (P l : MvPolynomial (Fin 3) ℂ))
        (fun l => (mem_solidHarmonics.mp (P l).2).isHomogeneous) ?_
      set F : ℝ³ → ℂ := fun x => ∑ l : Fin n,
        radialFun (P l : MvPolynomial (Fin 3) ℂ) (o.radialProfile n l) x with hF
      have hFc : Continuous F := continuous_finsetSum _ fun l _ =>
        (continuous_polyFun _).mul (Complex.continuous_ofReal.comp
          ((o.continuous_radialProfile n l).comp continuous_norm))
      have hFae : F =ᵐ[volume] 0 := by
        have h1 : ∀ᵐ x : ℝ³, ∀ i, w i x
            = radialFun (b i.1 i.2 : MvPolynomial (Fin 3) ℂ) (o.radialProfile n i.1) x :=
          ae_all_iff.mpr fun i => o.eigenstate_ae hκ hn (hp i.1 i.2).isHomogeneous
        have h2 : ∀ᵐ x : ℝ³, (∑ i, a i • w i : L²(ℝ³)) x = ∑ i, a i * w i x := by
          have key : ∀ s : Finset (Σ l : Fin n, Fin (2 * (l : ℕ) + 1)),
              ∀ᵐ x : ℝ³, (∑ i ∈ s, a i • w i : L²(ℝ³)) x = ∑ i ∈ s, a i * w i x := by
            intro s
            classical
            induction s using Finset.induction with
            | empty =>
              simp only [Finset.sum_empty]
              filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure ℝ³)] with x hx
              rw [hx, Pi.zero_apply]
            | insert i s hi ih =>
              simp only [Finset.sum_insert hi]
              filter_upwards [ih, Lp.coeFn_add (a i • w i) (∑ j ∈ s, a j • w j),
                Lp.coeFn_smul (a i) (w i)] with x h1 h2 h3
              rw [h2, Pi.add_apply, h3, Pi.smul_apply, smul_eq_mul, h1]
          exact key _
        rw [ha] at h2
        filter_upwards [h1, h2, Lp.coeFn_zero ℂ 2 (volume : Measure ℝ³)] with x h1 h2 h3
        rw [h3, Pi.zero_apply] at h2
        rw [Pi.zero_apply, h2, Fintype.sum_sigma, hF]
        refine Finset.sum_congr rfl fun l _ => ?_
        simp only [h1, radialFun, hPdef, polyFun, Submodule.coe_sum, Submodule.coe_smul, map_sum,
          MvPolynomial.smul_eval, Finset.sum_mul, mul_assoc]
      have hF0 := (hFc.ae_eq_iff_eq volume continuous_const).mp hFae
      exact fun x => congrFun hF0 x
    rintro ⟨l, k⟩
    have h1 : ∑ k, a ⟨l, k⟩ • b l k = 0 := Subtype.ext (hP0 l)
    exact Fintype.linearIndependent_iff.mp (hb l) (fun k => a ⟨l, k⟩) h1 k
  have hcard : Fintype.card (Σ l : Fin n, Fin (2 * (l : ℕ) + 1)) = n ^ 2 := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun l => 2 * l + 1)]
    clear hb hp hw hli w b
    induction n with
    | zero => rfl
    | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · rfl
      rw [Finset.sum_range_succ, ih hm]
      ring
  set e := Fintype.equivFinOfCardEq hcard
  refine ⟨w ∘ e.symm, hli.comp _ e.symm.injective, fun k => ?_⟩
  exact o.hamiltonian_eigenstate hκ hn (e.symm k).1.2 (hp (e.symm k).1 (e.symm k).2)

/-- **Every `E_n = E₁/n²`, `n ≥ 1`, is an eigenvalue** of the Hamiltonian. -/
theorem isEigenvalue_energyLevel (hκ : 0 < o.coupling) {n : ℕ} (hn : 0 < n) :
    IsEigenvalue o.hamiltonian.1 (o.energyLevel n) := by
  obtain ⟨v, hv, h⟩ := o.exists_linearIndependent_eigenvectors hκ hn
  have hk : 0 < n ^ 2 := pow_pos hn 2
  obtain ⟨hd, he⟩ := h ⟨0, hk⟩
  exact ⟨⟨_, hd⟩, hv.ne_zero _, he⟩

end HydrogenAtom

end PhysicsMath.QuantumMechanics.Hydrogen
