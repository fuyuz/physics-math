module

public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.RingSpectrum
public import PhysicsMath.Mathematics.AntiperiodicCharacters
public import PhysicsMath.Mathematics.HermitianEvolution
public import PhysicsMath.QuantumMechanics.LandauZener.Sweep

/-!
# The Ising ring in a field that depends on time: the modes

The ring of `N` spins with the coupling `J` in a field `h(t)`, in the sector that is even under
the reversal of all spins, where it is `fockHamiltonian J h(t) 1`. A linear combination
`γ(w) = ∑ w_x γ_x` of Majorana operators with `iħ w' = M(t) w`, `M = modeMap`, maps solutions of
the Schrödinger equation to solutions: this is the Heisenberg equation of the Majorana operators.
For a plane wave of the momentum `q` it is an equation for two amplitudes, and for the ramp
`h(t) = -J t / τ` it is the linear sweep of Landau and Zener with the coupling `-2 i J sin q` and
the speed `-4 J / τ`.

## Physical assumptions
The Schrödinger equation with a time-dependent Hamiltonian; the Hamiltonian is that of
`Chain.lean` with a field that depends on time, an input.

## Main definitions
- `rampField J τ t = -J t / τ`
- `IsFockFlight ħ J h Φ`: the Schrödinger equation of the even sector
- `IsModeFlight ħ J h w`: the equation of the amplitudes of the Majorana operators
- `momentumWave N k x y`: the plane wave of the momentum `(2k+1)π/N`
- `IsRampMode ħ J τ q b a`: the two amplitudes of a plane wave during the ramp
- `rampProbability ħ J τ q = e^(-2πJτ sin² q / ħ)`

## Main results
- `IsFockFlight.majorana`: **the Heisenberg equation of the Majorana operators**
- `modeMap_momentumWave`, `IsRampMode.isModeFlight`: the reduction to two amplitudes
- `IsRampMode.isLinearSweep`, `IsRampMode.tendsto`: **each pair of momenta is a Landau–Zener
  problem**, and the amplitude `b` keeps its modulus with the probability `p_q`

## References
- J. Dziarmaga, *Dynamics of a Quantum Phase Transition: Exact Solution of the Quantum Ising
  Model*, Phys. Rev. Lett. 95, 245701 (2005)
- R. W. Cherng, L. S. Levitov, *Entropy and correlation functions of a driven quantum spin chain*,
  Phys. Rev. A 73, 043614 (2006)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Matrix Finset Complex Filter PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.StatisticalMechanics.IsingModel
open PhysicsMath.QuantumMechanics.LandauZener
open scoped ComplexConjugate Topology

variable {N : ℕ} [NeZero N] {ħ J τ q : ℝ} {h : ℝ → ℝ}

/-- The field `h(t) = -J t / τ`: it reverses its direction in the course of time, and passes the
critical values `±J` at `t = ∓τ`. -/
noncomputable def rampField (J τ t : ℝ) : ℝ := -J * t / τ

/-- The Schrödinger equation of the ring in the even sector, with the field `h t`. -/
def IsFockFlight (ħ J : ℝ) (h : ℝ → ℝ) (Φ : ℝ → Finset (Fin N) → ℂ) : Prop :=
  ∀ t T, HasDerivAt (fun t => Φ t T)
    (-(I / ħ) * (fockHamiltonian (fun _ => J) (fun _ => h t) 1 *ᵥ Φ t) T) t

/-- The equation `iħ w' = M(t) w` of the coefficients of `γ(w)`, with `M = modeMap`. -/
def IsModeFlight (ħ J : ℝ) (h : ℝ → ℝ) (w : ℝ → Fin N ⊕ Fin N → ℂ) : Prop :=
  ∀ t x, HasDerivAt (fun t => w t x)
    (-(I / ħ) * modeMap (fun _ => J) (fun _ => h t) 1 (w t) x) t

/-- **The Heisenberg equation of the Majorana operators**: if `w` solves the mode equation and `Φ`
the Schrödinger equation, then `γ(w) Φ` solves the Schrödinger equation. -/
theorem IsFockFlight.majorana {Φ : ℝ → Finset (Fin N) → ℂ} {w : ℝ → Fin N ⊕ Fin N → ℂ}
    (hΦ : IsFockFlight ħ J h Φ) (hw : IsModeFlight ħ J h w) :
    IsFockFlight ħ J h fun t => majoranaLin PhysicsMath.CondensedMatter.TopologicalChains.majorana
      (w t) *ᵥ Φ t := by
  intro t T
  set γ := PhysicsMath.CondensedMatter.TopologicalChains.majorana (N := N)
  set H := fockHamiltonian (fun _ : Fin N => J) (fun _ => h t) 1 with hH
  set M := modeMap (fun _ : Fin N => J) (fun _ => h t) 1 (w t) with hM
  have hd : HasDerivAt (fun t => (majoranaLin γ (w t) *ᵥ Φ t) T)
      (∑ U, ∑ x, ((-(I / ħ) * M x) * γ x T U * Φ t U
        + w t x * γ x T U * (-(I / ħ) * (H *ᵥ Φ t) U))) t := by
    have e : (fun t => (majoranaLin γ (w t) *ᵥ Φ t) T)
        = fun t => ∑ U, ∑ x, w t x * γ x T U * Φ t U := by
      funext t
      simp only [majoranaLin, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, sum_mul]
    rw [e]
    exact HasDerivAt.fun_sum fun U _ => HasDerivAt.fun_sum fun x _ =>
      ((hw t x).mul_const _).mul (hΦ t U)
  refine hd.congr_deriv ?_
  have hsplit : (∑ U, ∑ x, ((-(I / ħ) * M x) * γ x T U * Φ t U
        + w t x * γ x T U * (-(I / ħ) * (H *ᵥ Φ t) U)))
      = -(I / ħ) * ((majoranaLin γ M *ᵥ Φ t) T + (majoranaLin γ (w t) *ᵥ (H *ᵥ Φ t)) T) := by
    have e : ∀ (v : Fin N ⊕ Fin N → ℂ) (f : Finset (Fin N) → ℂ),
        (majoranaLin γ v *ᵥ f) T = ∑ U, ∑ x, v x * γ x T U * f U := fun v f => by
      simp only [majoranaLin, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, sum_mul]
    rw [e, e, mul_add, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun U _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  have hcomm := fockHamiltonian_commutator (J := fun _ : Fin N => J) (h := fun _ => h t) 1 (w t)
  rw [← hH, ← hM] at hcomm
  rw [hsplit, ← hcomm, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, Pi.sub_apply,
    sub_add_cancel]

/-- Solutions of the Schrödinger equation have a constant inner product. -/
theorem IsFockFlight.inner_eq {Φ Ψ : ℝ → Finset (Fin N) → ℂ} (hΦ : IsFockFlight ħ J h Φ)
    (hΨ : IsFockFlight ħ J h Ψ) (t u : ℝ) : star (Φ t) ⬝ᵥ Ψ t = star (Φ u) ⬝ᵥ Ψ u := by
  have e : ∀ f : ℝ → Finset (Fin N) → ℂ, IsFockFlight ħ J h f → ∀ t T,
      HasDerivAt (fun t => f t T) (-(I * (ħ⁻¹ : ℝ))
        * (fockHamiltonian (fun _ => J) (fun _ => h t) 1 *ᵥ f t) T) t := fun f hf t T =>
    (hf t T).congr_deriv (by rw [ofReal_inv, ← div_eq_mul_inv])
  exact star_dotProduct_eq_of_hermitian_flow
    (fun t => isHermitian_fockHamiltonian (J := fun _ : Fin N => J) (h := fun _ => h t) 1)
    _ (e Φ hΦ) (e Ψ hΨ) t u

/-! ### Plane waves -/

/-- The plane wave with the amplitude `x` on the operators `a_l` and `y` on `b_l`, of the momentum
`q_k = (2k+1)π/N` of the even sector. -/
noncomputable def momentumWave (N : ℕ) (k : Fin N) (x y : ℂ) : Fin N ⊕ Fin N → ℂ :=
  Sum.elim (fun l => x * antiperiodicRoot N k ^ (l : ℕ))
    (fun l => y * antiperiodicRoot N k ^ (l : ℕ))

omit [NeZero N] in
theorem antiperiodicRoot_eq_exp (k : Fin N) :
    antiperiodicRoot N k = cexp (closingMomentum 1 N k * I) := by
  rw [antiperiodicRoot, ← Complex.exp_natCast_mul, closingMomentum]
  push_cast
  congr 1
  ring

/-- The bond from `l` to `l + 1` shifts the phase of a plane wave, also on the bond that closes
the ring. -/
private theorem closingSign_mul_pow (k : Fin N) (l : Fin N) :
    (closingSign 1 l : ℂ) * antiperiodicRoot N k ^ ((l + 1 : Fin N) : ℕ)
      = antiperiodicRoot N k * antiperiodicRoot N k ^ (l : ℕ) := by
  have hN := NeZero.pos N
  have hmod : ((l + 1 : Fin N) : ℕ) = ((l : ℕ) + 1) % N := by
    rw [Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  rw [← pow_succ']
  have hl := l.isLt
  by_cases hw : l + 1 = 0
  · have h0 : ((l : ℕ) + 1) % N = 0 := by rw [← hmod, hw, Fin.val_zero]
    have h1 : (l : ℕ) + 1 = N :=
      le_antisymm hl (Nat.le_of_dvd (Nat.succ_pos _) (Nat.dvd_of_mod_eq_zero h0))
    rw [closingSign, ite_eq_left hw, hw, Fin.val_zero, pow_zero, mul_one, h1,
      antiperiodicRoot_pow]
    push_cast
    ring
  · have h1 : (l : ℕ) + 1 < N := by
      refine lt_of_le_of_ne hl fun e => hw (Fin.ext ?_)
      exact (hmod.trans ((congrArg (· % N) e).trans (Nat.mod_self N))).trans (Fin.val_zero N).symm
    rw [closingSign, ite_eq_right hw, ofReal_one, one_mul, hmod, Nat.mod_eq_of_lt h1]

/-- **The mode equation for a plane wave** involves its two amplitudes only. -/
theorem modeMap_momentumWave (J h₀ : ℝ) (k : Fin N) (x y : ℂ) :
    modeMap (fun _ => J) (fun _ => h₀) 1 (momentumWave N k x y)
      = momentumWave N k (2 * I * (h₀ - J * conj (antiperiodicRoot N k)) * y)
          (2 * I * (J * antiperiodicRoot N k - h₀) * x) := by
  set z := antiperiodicRoot N k with hz
  have hzc : z * conj z = 1 := antiperiodicRoot_mul_conj N k
  funext s
  rcases s with l | l
  · have h1 := closingSign_mul_pow k (l - 1)
    rw [sub_add_cancel, ← hz] at h1
    have h2 : (closingSign 1 (l - 1) : ℂ) * closingSign 1 (l - 1) = 1 := by
      exact_mod_cast closingSign_mul_self 1 (l - 1)
    have h3 : (closingSign 1 (l - 1) : ℂ) * z ^ ((l - 1 : Fin N) : ℕ)
        = conj z * z ^ (l : ℕ) := by
      linear_combination (-(conj z) * closingSign 1 (l - 1)) * h1
        + (conj z * z ^ (l : ℕ)) * h2 - (closingSign 1 (l - 1) * z ^ ((l - 1 : Fin N) : ℕ)) * hzc
    simp only [modeMap, momentumWave, Sum.elim_inl, Sum.elim_inr, ← hz]
    linear_combination (-(2 * I * J * y)) * h3
  · have h1 := closingSign_mul_pow k l
    rw [← hz] at h1
    simp only [modeMap, momentumWave, Sum.elim_inl, Sum.elim_inr, ← hz]
    linear_combination (2 * I * J * x) * h1

/-! ### The two amplitudes during the ramp -/

/-- The equations of the two amplitudes `b = x + i y` and `a = x - i y` of a plane wave of the
momentum `q` during the ramp. -/
structure IsRampMode (ħ J τ q : ℝ) (b a : ℝ → ℂ) : Prop where
  /-- The equation of `b`. -/
  first : ∀ t, HasDerivAt b (-(I / ħ) * (2 * (rampField J τ t - J * Real.cos q) * b t
    - 2 * I * J * Real.sin q * a t)) t
  /-- The equation of `a`. -/
  second : ∀ t, HasDerivAt a (-(I / ħ) * (2 * I * J * Real.sin q * b t
    - 2 * (rampField J τ t - J * Real.cos q) * a t)) t

/-- The amplitudes of a plane wave that obey `IsRampMode` solve the mode equation. -/
theorem IsRampMode.isModeFlight (k : Fin N) {b a : ℝ → ℂ}
    (hm : IsRampMode ħ J τ (closingMomentum 1 N k) b a) :
    IsModeFlight ħ J (rampField J τ) fun t =>
      momentumWave N k ((b t + a t) / 2) ((b t - a t) / (2 * I)) := by
  set q := closingMomentum 1 N k with hq
  have hz : antiperiodicRoot N k = Real.cos q + Real.sin q * I := by
    rw [antiperiodicRoot_eq_exp, ← hq, exp_mul_I, ofReal_cos, ofReal_sin]
  have hzc : conj (antiperiodicRoot N k) = Real.cos q - Real.sin q * I := by
    rw [hz, map_add, map_mul, conj_ofReal, conj_ofReal, conj_I, mul_neg, ← sub_eq_add_neg]
  intro t s
  rw [modeMap_momentumWave, hzc, hz]
  have hx : HasDerivAt (fun t => (b t + a t) / 2)
      (-(I / ħ) * (2 * I * (rampField J τ t - J * (Real.cos q - Real.sin q * I))
        * ((b t - a t) / (2 * I)))) t := by
    refine (((hm.first t).add (hm.second t)).div_const 2).congr_deriv ?_
    field_simp
    ring
  have hy : HasDerivAt (fun t => (b t - a t) / (2 * I))
      (-(I / ħ) * (2 * I * (J * (Real.cos q + Real.sin q * I) - rampField J τ t)
        * ((b t + a t) / 2))) t := by
    refine (((hm.first t).sub (hm.second t)).div_const (2 * I)).congr_deriv ?_
    field_simp
    ring_nf
    simp only [I_sq, I_pow_three]
    ring
  rcases s with l | l
  · simp only [momentumWave, Sum.elim_inl]
    exact (hx.mul_const _).congr_deriv (by ring)
  · simp only [momentumWave, Sum.elim_inr]
    exact (hy.mul_const _).congr_deriv (by ring)

/-- The total probability of the two amplitudes is conserved. -/
theorem IsRampMode.norm_eq {b a : ℝ → ℂ} (hm : IsRampMode ħ J τ q b a) (t u : ℝ) :
    ‖b t‖ ^ 2 + ‖a t‖ ^ 2 = ‖b u‖ ^ 2 + ‖a u‖ ^ 2 := by
  have h : ∀ x, HasDerivAt (fun t => conj (b t) * b t + conj (a t) * a t) 0 x := fun x => by
    refine (((hm.first x).star.mul (hm.first x)).add
      ((hm.second x).star.mul (hm.second x))).congr_deriv ?_
    simp only [star_def, map_mul, map_neg, map_sub, map_div₀, map_ofNat, conj_I, conj_ofReal]
    ring
  have hc := is_const_of_deriv_eq_zero (fun x => (h x).differentiableAt) (fun x => (h x).deriv) t u
  simp only [conj_mul'] at hc
  exact_mod_cast hc

/-- The solution `α (b, a) + β (-ā, b̄)`. -/
theorem IsRampMode.combine {b a : ℝ → ℂ} (hm : IsRampMode ħ J τ q b a) (α β : ℂ) :
    IsRampMode ħ J τ q (fun s => α * b s - β * conj (a s))
      (fun s => α * a s + β * conj (b s)) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine (((hm.first t).const_mul α).sub ((hm.second t).star.const_mul β)).congr_deriv ?_
    simp only [star_def, map_mul, map_neg, map_sub, map_div₀, map_ofNat, conj_I, conj_ofReal]
    ring
  · refine (((hm.second t).const_mul α).add ((hm.first t).star.const_mul β)).congr_deriv ?_
    simp only [star_def, map_mul, map_neg, map_sub, map_div₀, map_ofNat, conj_I, conj_ofReal]
    ring

/-- **The probability** `p_q = e^(-2πJτ sin² q / ħ)`. -/
noncomputable def rampProbability (ħ J τ q : ℝ) : ℝ :=
  Real.exp (-(2 * Real.pi * J * τ * Real.sin q ^ 2 / ħ))

theorem sweepProbability_eq_rampProbability (hJ : 0 < J) (hτ : 0 < τ) :
    sweepProbability ħ (-(4 * J / τ)) (-(2 * I * J * Real.sin q))
      = rampProbability ħ J τ q := by
  have hn : ‖-(2 * I * J * Real.sin q)‖ ^ 2 = (2 * J * Real.sin q) ^ 2 := by
    have e : (2 * I * J * Real.sin q : ℂ) = ((2 * J * Real.sin q : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [norm_neg, e, norm_mul, norm_I, mul_one, norm_real, Real.norm_eq_abs, sq_abs]
  rw [sweepProbability, rampProbability, hn, abs_neg,
    abs_of_pos (div_pos (mul_pos four_pos hJ) hτ)]
  congr 1
  field_simp
  ring

/-- **The ramp is a linear sweep** in the time measured from `-τ cos q`, where the field equals
`J cos q`. -/
theorem IsRampMode.isLinearSweep {b a : ℝ → ℂ} (hm : IsRampMode ħ J τ q b a) (hτ : τ ≠ 0) :
    IsLinearSweep ħ (-(4 * J / τ)) (-(2 * I * J * Real.sin q)) (fun _ => 0)
      (fun t => b (t - τ * Real.cos q)) (fun t => a (t - τ * Real.cos q)) := by
  have hτC : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine ((hm.first _).comp_sub_const t _).congr_deriv ?_
    simp only [rampField]
    push_cast
    field_simp
    ring
  · refine ((hm.second _).comp_sub_const t _).congr_deriv ?_
    simp only [rampField, map_neg, map_mul, map_ofNat, conj_I, conj_ofReal]
    push_cast
    field_simp
    ring

/-- A linear sweep in the shifted time gives amplitudes of the ramp. -/
theorem isRampMode_of_isLinearSweep {χ₁ χ₂ : ℝ → ℂ} (hτ : τ ≠ 0)
    (hχ : IsLinearSweep ħ (-(4 * J / τ)) (-(2 * I * J * Real.sin q)) (fun _ => 0) χ₁ χ₂) :
    IsRampMode ħ J τ q (fun t => χ₁ (t + τ * Real.cos q)) (fun t => χ₂ (t + τ * Real.cos q)) := by
  have hτC : (τ : ℂ) ≠ 0 := ofReal_ne_zero.2 hτ
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine ((hχ.first _).comp_add_const t _).congr_deriv ?_
    simp only [rampField]
    push_cast
    field_simp
    ring
  · refine ((hχ.second _).comp_add_const t _).congr_deriv ?_
    simp only [rampField, map_neg, map_mul, map_ofNat, conj_I, conj_ofReal]
    push_cast
    field_simp
    ring

/-- **Each pair of momenta `±q` is a Landau–Zener problem**: the amplitudes that are purely `b`
before the ramp are still `b` after it with the probability `p_q = e^(-2πJτ sin² q / ħ)`. -/
theorem IsRampMode.tendsto {b a : ℝ → ℂ} (hm : IsRampMode ħ J τ q b a) (hħ : 0 < ħ)
    (hJ : 0 < J) (hτ : 0 < τ) (h0 : Tendsto a atBot (𝓝 0)) (hn : ‖b 0‖ ^ 2 + ‖a 0‖ ^ 2 = 1) :
    Tendsto (fun t => ‖b t‖ ^ 2) atTop (𝓝 (rampProbability ħ J τ q)) ∧
      Tendsto (fun t => ‖a t‖ ^ 2) atTop (𝓝 (1 - rampProbability ħ J τ q)) := by
  have hs := hm.isLinearSweep hτ.ne'
  have hv : -(4 * J / τ) ≠ 0 := neg_ne_zero.2 (div_pos (mul_pos four_pos hJ) hτ).ne'
  have hn' : ‖b (0 - τ * Real.cos q)‖ ^ 2 + ‖a (0 - τ * Real.cos q)‖ ^ 2 = 1 := by
    rw [hm.norm_eq _ 0, hn]
  have h := hs.tendsto_of_start_first hħ hv continuous_const
    (h0.comp (tendsto_atBot_add_const_right _ (-(τ * Real.cos q)) tendsto_id)) hn'
  rw [sweepProbability_eq_rampProbability hJ hτ] at h
  have hback : ∀ (f : ℝ → ℂ) (p : ℝ),
      Tendsto (fun t => ‖f (t - τ * Real.cos q)‖ ^ 2) atTop (𝓝 p) →
      Tendsto (fun t => ‖f t‖ ^ 2) atTop (𝓝 p) := fun f p hf =>
    (hf.comp (tendsto_atTop_add_const_right _ (τ * Real.cos q) tendsto_id)).congr fun t => by
      rw [Function.comp_apply, id_eq, add_sub_cancel_right]
  exact ⟨hback _ _ h.1, hback _ _ h.2⟩

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
