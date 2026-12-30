module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PhysicsMath.ParticlePhysics.Partons.PartonScattering
public import PhysicsMath.ParticlePhysics.Partons.Splitting

/-!
# The rate of the branching from the amplitude

A quark (or electron) without mass of momentum `(0, 0, P)` goes over into a quark of momentum
`(k_T, 0, zP)` and a photon (gluon) of momentum `(-k_T, 0, (1-z)P)`. The three-momentum is
conserved, the energy is not. With `W = ½ ∑ e² |ū(p') ε̸ u(p)|²`, summed over the spins and the two
physical polarizations, first order perturbation theory gives the probability
`W / (8 E E' ω (E' + ω - E)²)` per `d³k/(2π)³`. Per `dz` and `dk_T²/k_T²` (`d²k_T = π dk_T²`)
its limit for small transverse momenta is

`(α/2π) (1 + z²)/(1 - z)`,

the rate `P(z)` of `Splitting.lean` without the colour factor. The logarithm `∫ dk_T²/k_T²` is the
reason for the dependence of the densities on `Q²`.

## Physical assumptions
The amplitude `e ū(p') ε̸ u(p)` of the emission and the formula of first order perturbation theory
for its probability (inputs); the free Dirac equation. The mass of the quark is neglected.

## Main definitions
- `emissionSquare`: `W`
- `emissionProbability`: the probability per `dz dk_T²`

## Main results
- `emissionSquare_eq`: the sum over the spins and polarizations
- `tendsto_emissionProbability`: **`k_T² · probability → (α/2π) (1+z²)/(1-z)`**

## Not covered
Loop corrections, the branchings of gluons (their rates are inputs, `QuarksGluons.lean`).

## References
- G. Altarelli, G. Parisi, *Asymptotic freedom in parton language*, Nucl. Phys. B 126, 298 (1977)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.Partons

open Matrix Complex Set Filter Real PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
open scoped Topology RealInnerProductSpace

variable {m : Type*} [Fintype m] [DecidableEq m] {γ : Fin 4 → Matrix m m ℂ}

/-- The four-vector `(0, ε)` of a polarization without time component. -/
def polarizationFour (ε : Momentum) : FourVector := ![0, ε 0, ε 1, ε 2]

/-- `W = ½ ∑ e² |ū(p') ε̸ u(p)|²`: summed over both spins of both quarks and the two
polarizations of the photon, averaged over the initial spin. -/
noncomputable def emissionSquare (γ : Fin 4 → Matrix m m ℂ) (e : ℝ) (ε : Fin 2 → Momentum)
    (u u' : Fin 2 → m → ℂ) : ℝ :=
  2⁻¹ * ∑ l, ∑ a, ∑ c,
    normSq ((e : ℂ) * diracBar γ (u' c) (slash γ (polarizationFour (ε l))) (u a))

/-- Two orthonormal vectors orthogonal to `k ≠ 0` sum up to the transverse projector. -/
private theorem sum_inner_transverse {k : Momentum} (hk : k ≠ 0) {ε : Fin 2 → Momentum}
    (hε : Orthonormal ℝ ε) (htr : ∀ l, ⟪ε l, k⟫ = 0) (a b : Momentum) :
    ∑ l, ⟪ε l, a⟫ * ⟪ε l, b⟫ = ⟪a, b⟫ - ⟪k, a⟫ * ⟪k, b⟫ / ‖k‖ ^ 2 := by
  have hk0 : ‖k‖ ≠ 0 := norm_ne_zero_iff.2 hk
  set v : Fin 3 → Momentum := ![ε 0, ε 1, ‖k‖⁻¹ • k] with hv
  have hn : ‖‖k‖⁻¹ • k‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hk
  have hon : Orthonormal ℝ v := by
    have h0 : ∀ l, ⟪ε l, ‖k‖⁻¹ • k⟫ = 0 := fun l => by rw [real_inner_smul_right, htr, mul_zero]
    have h0' : ∀ l, ⟪‖k‖⁻¹ • k, ε l⟫ = 0 := fun l => by rw [real_inner_comm, h0]
    have h1 := orthonormal_iff_ite.1 hε
    refine orthonormal_iff_ite.2 fun i j => ?_
    fin_cases i <;> fin_cases j <;>
      simp [hv, h0, h0', h1, inner_self_eq_norm_sq_to_K, hn, hε.norm_eq_one]
  have hcard : Fintype.card (Fin 3) = Module.finrank ℝ Momentum := by simp
  set β := (basisOfOrthonormalOfCardEqFinrank hon hcard).toOrthonormalBasis
    (by rwa [coe_basisOfOrthonormalOfCardEqFinrank]) with hβ
  have hβv : ∀ i, β i = v i := fun i => by
    rw [hβ, Module.Basis.coe_toOrthonormalBasis, coe_basisOfOrthonormalOfCardEqFinrank]
  have h := β.sum_inner_mul_inner a b
  rw [Fin.sum_univ_three, hβv, hβv, hβv] at h
  simp only [hv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    real_inner_smul_left, real_inner_smul_right] at h
  rw [Fin.sum_univ_two, ← h, real_inner_comm (ε 0) a, real_inner_comm (ε 1) a,
    real_inner_comm k a]
  field_simp
  ring

/-- **The sum over the spins and polarizations**, for quarks of momenta `p`, `p'` and a photon of
momentum `k ≠ 0` with two orthonormal polarizations transverse to it:
`W = 4 e² (p·p' - (k̂·p)(k̂·p') + |p| |p'| - p·p')`, the first two terms being the scalar product of
the parts of `p` and `p'` transverse to `k`. -/
theorem emissionSquare_eq (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (e : ℝ)
    {p p' k : Momentum} (hk : k ≠ 0) {ε : Fin 2 → Momentum} (hε : Orthonormal ℝ ε)
    (htr : ∀ l, ⟪ε l, k⟫ = 0) {u u' : Fin 2 → m → ℂ}
    (hu : IsSpinorPair γ 0 (fourMomentum 0 p) u)
    (hu' : IsSpinorPair γ 0 (fourMomentum 0 p') u') :
    emissionSquare γ e ε u u'
      = 4 * e ^ 2 * ((⟪p, p'⟫ - ⟪k, p⟫ * ⟪k, p'⟫ / ‖k‖ ^ 2) + (‖p‖ * ‖p'‖ - ⟪p, p'⟫)) := by
  have hpol : ∀ (l : Fin 2) (q : Momentum),
      minkowski (polarizationFour (ε l)) (fourMomentum 0 q) = -⟪ε l, q⟫ := by
    intro l q
    rw [minkowski_apply, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [polarizationFour, fourMomentum, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, RCLike.inner_apply, conj_trivial]
    ring
  have hself : ∀ l, minkowski (polarizationFour (ε l)) (polarizationFour (ε l)) = -1 := by
    intro l
    have h1 : ⟪ε l, ε l⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, hε.norm_eq_one, one_pow]
    rw [PiLp.inner_apply, Fin.sum_univ_three] at h1
    simp only [RCLike.inner_apply, conj_trivial] at h1
    rw [minkowski_apply]
    simp only [polarizationFour, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    linear_combination -h1
  have hsum : ∀ l, ∑ a, ∑ c,
      normSq ((e : ℂ) * diracBar γ (u' c) (slash γ (polarizationFour (ε l))) (u a))
      = e ^ 2 * (4 * (2 * (⟪ε l, p⟫ * ⟪ε l, p'⟫) + (‖p‖ * ‖p'‖ - ⟪p, p'⟫))) := by
    intro l
    simp only [normSq_mul, normSq_ofReal, ← Finset.mul_sum]
    rw [sum_normSq_slashCurrent h hcard _ hu hu', hpol, hpol, hself, minkowski_massless]
    ring
  rw [emissionSquare, Finset.sum_congr rfl fun l _ => hsum l,
    ← sum_inner_transverse hk hε htr, Fin.sum_univ_two, Fin.sum_univ_two]
  ring

/-- The probability per `dz dk_T²`: `d³k = π P dz dk_T²` times `W/(8 E E' ω (E' + ω - E)²)`
per `d³k/(2π)³`. -/
noncomputable def emissionProbability (P W E E' ω : ℝ) : ℝ :=
  π * P / (2 * π) ^ 3 * (W / (8 * E * E' * ω * (E' + ω - E) ^ 2))

private theorem norm_vec_xz (a b : ℝ) : ‖(!₂[a, 0, b] : Momentum)‖ = √(a ^ 2 + b ^ 2) := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  simp [sq_abs]

/-- The sum over the spins and polarizations at the momenta of the branching: it vanishes like
`k_T²`. -/
private theorem emissionSquare_branching (h : IsGammaFamily γ) (hcard : Fintype.card m = 4)
    (e : ℝ) {P z : ℝ} (hP : 0 < P) (hz : z ∈ Ioo (0 : ℝ) 1) (kT : ℝ) {ε : Fin 2 → Momentum}
    (hε : Orthonormal ℝ ε) (htr : ∀ l, ⟪ε l, !₂[-kT, 0, (1 - z) * P]⟫ = 0)
    {u u' : Fin 2 → m → ℂ} (hu : IsSpinorPair γ 0 (fourMomentum 0 !₂[0, 0, P]) u)
    (hu' : IsSpinorPair γ 0 (fourMomentum 0 !₂[kT, 0, z * P]) u') :
    emissionSquare γ e ε u u'
      = 4 * e ^ 2 * (kT ^ 2 * (P ^ 2 / √(kT ^ 2 + ((1 - z) * P) ^ 2) ^ 2
          + P / (√(kT ^ 2 + (z * P) ^ 2) + z * P))) := by
  obtain ⟨hz0, hz1⟩ := hz
  have h1P : 0 < (1 - z) * P := mul_pos (sub_pos.2 hz1) hP
  have hzP : 0 < z * P := mul_pos hz0 hP
  set E' : ℝ := √(kT ^ 2 + (z * P) ^ 2) with hE'
  set ω : ℝ := √(kT ^ 2 + ((1 - z) * P) ^ 2) with hω
  have hE'0 : 0 < E' := sqrt_pos.2 (by positivity)
  have hω0 : 0 < ω := sqrt_pos.2 (by positivity)
  have hE : ‖(!₂[0, 0, P] : Momentum)‖ = P := by
    rw [norm_vec_xz, zero_pow two_ne_zero, zero_add, sqrt_sq hP.le]
  have hE1 : ‖(!₂[kT, 0, z * P] : Momentum)‖ = E' := norm_vec_xz _ _
  have hω1 : ‖(!₂[-kT, 0, (1 - z) * P] : Momentum)‖ = ω := by rw [norm_vec_xz, neg_sq]
  have hk : (!₂[-kT, 0, (1 - z) * P] : Momentum) ≠ 0 := by
    rw [← norm_ne_zero_iff, hω1]
    exact hω0.ne'
  have hin : ∀ a b c d : ℝ, ⟪(!₂[a, 0, b] : Momentum), !₂[c, 0, d]⟫ = a * c + b * d :=
    fun a b c d => by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [mul_comm]
  have hE'2 : E' ^ 2 = kT ^ 2 + (z * P) ^ 2 := sq_sqrt (by positivity)
  have hω2 : ω ^ 2 = kT ^ 2 + ((1 - z) * P) ^ 2 := sq_sqrt (by positivity)
  have eE : P * E' - z * P * P = P * (kT ^ 2 / (E' + z * P)) := by
    rw [mul_div_assoc', eq_div_iff (add_pos hE'0 hzP).ne']
    linear_combination P * hE'2
  have eT : z * P * P - (1 - z) * P * P * ((1 - z) * P * (z * P) - kT ^ 2) / ω ^ 2
      = P ^ 2 * kT ^ 2 / ω ^ 2 := by
    have := hω0.ne'
    field_simp
    rw [hω2]
    ring
  rw [emissionSquare_eq h hcard e hk hε htr hu hu', hin, hin, hin, hE, hE1, hω1]
  have e3 : (0 : ℝ) * kT + P * (z * P) = z * P * P := by ring
  have e4 : -kT * 0 + (1 - z) * P * P = (1 - z) * P * P := by ring
  have e5 : -kT * kT + (1 - z) * P * (z * P) = (1 - z) * P * (z * P) - kT ^ 2 := by ring
  rw [e3, e4, e5, eT, eE]
  ring

/-- **The rate of the branching**: a quark of momentum `(0, 0, P)` goes over into a quark of
momentum `(k_T, 0, zP)` and a photon of momentum `(-k_T, 0, (1-z)P)`. Then
`k_T² · probability → (α/2π) (1 + z²)/(1 - z)` for `k_T → 0`, `α = e²/(4π)`. -/
theorem tendsto_emissionProbability (h : IsGammaFamily γ) (hcard : Fintype.card m = 4) (e : ℝ)
    {P z : ℝ} (hP : 0 < P) (hz : z ∈ Ioo (0 : ℝ) 1) {ε : ℝ → Fin 2 → Momentum}
    (hε : ∀ kT, Orthonormal ℝ (ε kT))
    (htr : ∀ kT l, ⟪ε kT l, !₂[-kT, 0, (1 - z) * P]⟫ = 0) {u : Fin 2 → m → ℂ}
    {u' : ℝ → Fin 2 → m → ℂ} (hu : IsSpinorPair γ 0 (fourMomentum 0 !₂[0, 0, P]) u)
    (hu' : ∀ kT, IsSpinorPair γ 0 (fourMomentum 0 !₂[kT, 0, z * P]) (u' kT)) :
    Tendsto (fun kT => kT ^ 2 * emissionProbability P (emissionSquare γ e (ε kT) u (u' kT))
        ‖(!₂[0, 0, P] : Momentum)‖ ‖(!₂[kT, 0, z * P] : Momentum)‖
        ‖(!₂[-kT, 0, (1 - z) * P] : Momentum)‖) (𝓝[≠] 0)
      (𝓝 (e ^ 2 / (4 * π) / (2 * π) * ((1 + z ^ 2) / (1 - z)))) := by
  obtain ⟨hz0, hz1⟩ := hz
  have h1z : 0 < 1 - z := sub_pos.2 hz1
  have hzP : 0 < z * P := mul_pos hz0 hP
  have h1P : 0 < (1 - z) * P := mul_pos h1z hP
  set E' : ℝ → ℝ := fun kT => √(kT ^ 2 + (z * P) ^ 2) with hE'
  set ω : ℝ → ℝ := fun kT => √(kT ^ 2 + ((1 - z) * P) ^ 2) with hω
  have hE'0 : ∀ kT, 0 < E' kT := fun kT => sqrt_pos.2 (by positivity)
  have hω0 : ∀ kT, 0 < ω kT := fun kT => sqrt_pos.2 (by positivity)
  set A : ℝ → ℝ := fun kT => 1 / (E' kT + z * P) + 1 / (ω kT + (1 - z) * P) with hA
  have hA0 : ∀ kT, 0 < A kT := fun kT => by
    have := hE'0 kT
    have := hω0 kT
    exact add_pos (by positivity) (by positivity)
  set G : ℝ → ℝ := fun kT => π * P / (2 * π) ^ 3 * (4 * e ^ 2 * (P ^ 2 / ω kT ^ 2
      + P / (E' kT + z * P)) / (8 * P * E' kT * ω kT * A kT ^ 2)) with hG
  have hGc : Continuous G := by
    have hE'c : Continuous E' := by
      simp only [hE']
      fun_prop
    have hωc : Continuous ω := by
      simp only [hω]
      fun_prop
    have h1 : ∀ kT, E' kT + z * P ≠ 0 := fun kT => (add_pos (hE'0 kT) hzP).ne'
    have h2 : ∀ kT, ω kT + (1 - z) * P ≠ 0 := fun kT => (add_pos (hω0 kT) h1P).ne'
    have hAc : Continuous A :=
      (continuous_const.div (hE'c.add continuous_const) h1).add
        (continuous_const.div (hωc.add continuous_const) h2)
    refine continuous_const.mul (Continuous.div (continuous_const.mul
      ((continuous_const.div (hωc.pow 2) fun kT => (pow_pos (hω0 kT) 2).ne').add
        (continuous_const.div (hE'c.add continuous_const) h1)))
      (((continuous_const.mul hE'c).mul hωc).mul (hAc.pow 2)) fun kT => ?_)
    have := hE'0 kT
    have := hω0 kT
    have := hA0 kT
    positivity
  have hG0 : G 0 = e ^ 2 / (4 * π) / (2 * π) * ((1 + z ^ 2) / (1 - z)) := by
    have e1 : E' 0 = z * P := by
      simp only [hE']
      rw [zero_pow two_ne_zero, zero_add, sqrt_sq hzP.le]
    have e2 : ω 0 = (1 - z) * P := by
      simp only [hω]
      rw [zero_pow two_ne_zero, zero_add, sqrt_sq h1P.le]
    simp only [hG, hA, e1, e2]
    have := pi_ne_zero
    have := hP.ne'
    have := hz0.ne'
    have := h1z.ne'
    field_simp
    ring
  rw [← hG0]
  refine (hGc.tendsto 0).mono_left nhdsWithin_le_nhds |>.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with kT (hkT : kT ≠ 0)
  have hE : ‖(!₂[0, 0, P] : Momentum)‖ = P := by
    rw [norm_vec_xz, zero_pow two_ne_zero, zero_add, sqrt_sq hP.le]
  have hE1 : ‖(!₂[kT, 0, z * P] : Momentum)‖ = E' kT := norm_vec_xz _ _
  have hω1 : ‖(!₂[-kT, 0, (1 - z) * P] : Momentum)‖ = ω kT := by rw [norm_vec_xz, neg_sq]
  have hE'2 : E' kT ^ 2 = kT ^ 2 + (z * P) ^ 2 := sq_sqrt (by positivity)
  have hω2 : ω kT ^ 2 = kT ^ 2 + ((1 - z) * P) ^ 2 := sq_sqrt (by positivity)
  have hW : emissionSquare γ e (ε kT) u (u' kT)
      = 4 * e ^ 2 * (kT ^ 2 * (P ^ 2 / ω kT ^ 2 + P / (E' kT + z * P))) :=
    emissionSquare_branching h hcard e hP ⟨hz0, hz1⟩ kT (hε kT) (htr kT) hu (hu' kT)
  have hΔ : E' kT + ω kT - P = kT ^ 2 * A kT := by
    have h1 := (add_pos (hE'0 kT) hzP).ne'
    have h2 := (add_pos (hω0 kT) h1P).ne'
    have e1 : E' kT - z * P = kT ^ 2 / (E' kT + z * P) := by
      rw [eq_div_iff h1]
      linear_combination hE'2
    have e2 : ω kT - (1 - z) * P = kT ^ 2 / (ω kT + (1 - z) * P) := by
      rw [eq_div_iff h2]
      linear_combination hω2
    simp only [hA, mul_add, mul_one_div, ← e1, ← e2]
    ring
  rw [emissionProbability, hE, hE1, hω1, hW, hΔ]
  simp only [hG]
  have := (hE'0 kT).ne'
  have := (hω0 kT).ne'
  have := (hA0 kT).ne'
  have := hP.ne'
  field_simp

end PhysicsMath.ParticlePhysics.Partons
