module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import PhysicsMath.Optics.DickeModel.GroundState

/-!
# The photons of the superradiant phase, and the term quadratic in the vector potential

**The number of photons.** In states with `⟨H⟩ ≤ N e(λ) + o(N)`, for instance in ground states,

`⟨a†a⟩/N → (λ²/ω²)(1 - μ²)` for `|λ| > λ_c`, `μ = λ_c²/λ²`, and `→ 0` for `|λ| ≤ λ_c`.

This is the derivative of `e` with respect to `ω`, and the proof compares with the lower bound at a
slightly different frequency.

**The term `A²`** (Rzażewski, Wódkiewicz and Żakowicz). With the additional energy `κ(a + a†)²`
the lower bound holds with `λ²/(ω + 4κ)` in place of `λ²/ω`. For atoms at rest that couple to
the field by their dipoles the sum rule of Thomas, Reiche and Kuhn gives `κ ≥ λ²/ω₀`, and then
there is no transition for any `λ`: `E_N/N → -ω₀/2`. Whether this argument applies depends on the
system (on the gauge, on the two-level truncation and on what drives the atoms); the transition of
the Dicke model was observed with driven atoms in a cavity (Baumann et al.).

## Physical assumptions
- Those of `GroundState.lean`.
- Input: the term `κ(a + a†)²` and the sum rule `κ ≥ λ²/ω₀`.

## Not covered
The derivation of the sum rule, the dipole gauge, driven and open systems.

## Main definitions
- `dickeEnergyWithSquare`, `dickeHamiltonianWithSquare`

## Main results
- `tendsto_photons_per_atom`
- `le_dickeEnergyWithSquare`, `tendsto_dickeGroundEnergyWithSquare_div`: **no transition**

## References
- K. Rzażewski, K. Wódkiewicz, W. Żakowicz, *Phase Transitions, Two-Level Atoms, and the A²
  Term*, Phys. Rev. Lett. **35**, 432 (1975)
- K. Baumann, C. Guerlin, F. Brennecke, T. Esslinger, *Dicke quantum phase transition with a
  superfluid gas in an optical cavity*, Nature **464**, 1301 (2010)
-/

@[expose] public section

open Set Filter
open scoped InnerProductSpace Topology

namespace PhysicsMath.Optics.DickeModel

open Mathematics CondensedMatter.ElectronPhonon

variable {N : ℕ} {ω ω₀ l κ : ℝ}

/-! ### The photons -/

/-- The derivative of the energy per atom with respect to `ω`. -/
theorem hasDerivAt_dickePerAtom_frequency (hω : ω ≠ 0) (h₀ : 0 < ω₀) :
    HasDerivAt (fun w => dickePerAtom ω₀ (l ^ 2 / w))
      (dickePerAtomSlope ω₀ (l ^ 2 / ω) * (-(l ^ 2) / ω ^ 2)) ω := by
  have h : HasDerivAt (fun w : ℝ => l ^ 2 / w) (-(l ^ 2) / ω ^ 2) ω := by
    refine ((hasDerivAt_const ω (l ^ 2)).div (hasDerivAt_id ω) hω).congr_deriv ?_
    simp
  exact (hasDerivAt_dickePerAtom h₀ _).comp ω h

/-- Above the critical coupling this derivative is `(λ²/ω²)(1 - μ²)`, `μ = ωω₀/(4λ²)`, below it
is zero. -/
theorem dickePerAtomSlope_mul_eq (hω : 0 < ω) (h₀ : 0 < ω₀) :
    dickePerAtomSlope ω₀ (l ^ 2 / ω) * (-(l ^ 2) / ω ^ 2)
      = if l ^ 2 ≤ ω * ω₀ / 4 then 0
        else l ^ 2 / ω ^ 2 * (1 - (ω * ω₀ / (4 * l ^ 2)) ^ 2) := by
  have h : l ^ 2 / ω ≤ ω₀ / 4 ↔ l ^ 2 ≤ ω * ω₀ / 4 := by
    rw [div_le_iff₀ hω]
    constructor <;> intro h <;> linarith
  unfold dickePerAtomSlope
  by_cases hc : l ^ 2 ≤ ω * ω₀ / 4
  · rw [ite_eq_left (h.2 hc), ite_eq_left hc, zero_mul]
  · rw [ite_eq_right (mt h.1 hc), ite_eq_right hc]
    have hl : l ^ 2 ≠ 0 := fun h0 => hc (h0.le.trans (by positivity))
    have hl0 : l ≠ 0 := fun h0 => hl (by rw [h0]; ring)
    have := hω.ne'
    field_simp
    ring

/-- **The number of photons per atom** of states whose energy is the ground state energy up to
`o(N)`. -/
theorem tendsto_photons_per_atom (hω : 0 < ω) (h₀ : 0 < ω₀) {ψ : (N : ℕ) → DickeStates N}
    {δ : ℕ → ℝ} (hψ : ∀ N, ‖ψ N‖ = 1)
    (hE : ∀ N, dickeEnergy ω ω₀ l (ψ N) ≤ N * dickePerAtom ω₀ (l ^ 2 / ω) + δ N)
    (hδ : Tendsto (fun N => δ N / N) atTop (𝓝 0)) :
    Tendsto (fun N => ‖lower (ψ N)‖ ^ 2 / N) atTop
      (𝓝 (if l ^ 2 ≤ ω * ω₀ / 4 then 0
        else l ^ 2 / ω ^ 2 * (1 - (ω * ω₀ / (4 * l ^ 2)) ^ 2))) := by
  rw [← dickePerAtomSlope_mul_eq hω h₀]
  set d := dickePerAtomSlope ω₀ (l ^ 2 / ω) * (-(l ^ 2) / ω ^ 2) with hd
  set e : ℝ → ℝ := fun w => dickePerAtom ω₀ (l ^ 2 / w) with he
  have hder : HasDerivAt e d ω := hasDerivAt_dickePerAtom_frequency hω.ne' h₀
  set n : ℕ → ℝ := fun N => ‖lower (ψ N)‖ ^ 2 / N with hn
  -- comparison with the lower bound at the frequency `w`
  set r : ℝ → ℕ → ℝ := fun w N => 2 * (l ^ 2 / w) / N + δ N / N with hr
  have hr0 : ∀ w, Tendsto (r w) atTop (𝓝 0) := fun w => by
    simpa [hr] using (tendsto_const_div_atTop_nhds_zero_nat (2 * (l ^ 2 / w))).add hδ
  have compare : ∀ w, 0 < w → ∀ᶠ N in atTop, e w - e ω - r w N ≤ (w - ω) * n N := by
    intro w hw
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
    have low := le_dickeEnergy (l := l) hw h₀.le hN (ψ N)
    rw [hψ, one_pow, mul_one] at low
    have shift : dickeEnergy w ω₀ l (ψ N)
        = dickeEnergy ω ω₀ l (ψ N) + (w - ω) * ‖lower (ψ N)‖ ^ 2 := by
      unfold dickeEnergy
      ring
    have key : (N : ℝ) * (e w - e ω - r w N)
        ≤ (w - ω) * ‖lower (ψ N)‖ ^ 2 := by
      have e1 : (N : ℝ) * (e w - e ω - r w N)
          = N * e w - 2 * (l ^ 2 / w) - (N * e ω + δ N) := by
        simp only [hr]
        field_simp
        ring
      rw [e1]
      simp only [he]
      linarith [hE N]
    have e2 : (w - ω) * n N = (w - ω) * ‖lower (ψ N)‖ ^ 2 / N := by
      simp only [hn]
      ring
    rw [e2, le_div_iff₀ hN0, mul_comm]
    exact key
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hslope := (hasDerivAt_iff_tendsto_slope.1 hder).eventually (Metric.ball_mem_nhds d
    (half_pos hε))
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhdsWithin_iff.1 hslope
  set h := min (η / 2) (ω / 2) with hh
  have h0 : 0 < h := lt_min (half_pos hη) (half_pos hω)
  have hhη : h < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hhω : h < ω := (min_le_right _ _).trans_lt (half_lt_self hω)
  have near : ∀ t : ℝ, |t| = h → |slope e ω (ω + t) - d| < ε / 2 := by
    intro t ht
    have ht0 : t ≠ 0 := abs_pos.1 (ht ▸ h0)
    have := hball (show ω + t ∈ Metric.ball ω η ∩ {ω}ᶜ from
      ⟨by rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, ht]; exact hhη,
        fun hc => ht0 (by simpa using hc)⟩)
    change dist (slope e ω (ω + t)) d < ε / 2 at this
    rwa [Real.dist_eq] at this
  have hp := near h (abs_of_pos h0)
  have hm := near (-h) (by rw [abs_neg, abs_of_pos h0])
  rw [slope_def_field, add_sub_cancel_left] at hp hm
  have small : ∀ w, ∀ᶠ N in atTop, r w N < h * (ε / 2) := fun w =>
    (hr0 w).eventually_lt_const (mul_pos h0 (half_pos hε))
  filter_upwards [compare (ω + h) (by linarith), compare (ω + -h) (by linarith),
    small (ω + h), small (ω + -h)] with N c1 c2 s1 s2
  rw [add_sub_cancel_left] at c1 c2
  have a1 : d - ε / 2 < (e (ω + h) - e ω) / h := by linarith [(abs_lt.1 hp).1]
  have a2 : (e (ω + -h) - e ω) / -h < d + ε / 2 := by linarith [(abs_lt.1 hm).2]
  rw [lt_div_iff₀ h0] at a1
  rw [div_neg, neg_lt, lt_div_iff₀ h0] at a2
  rw [Real.dist_eq, abs_lt]
  constructor
  · have : h * (d - ε) < h * n N := by linarith
    have := lt_of_mul_lt_mul_left this h0.le
    change -ε < n N - d
    linarith
  · have : h * n N < h * (d + ε) := by linarith
    have := lt_of_mul_lt_mul_left this h0.le
    change n N - d < ε
    linarith

/-! ### The term `A²` -/

/-- The energy with the additional term `κ‖(a + a†)ψ‖²`. -/
noncomputable def dickeEnergyWithSquare (ω ω₀ l κ : ℝ) (ψ : DickeStates N) : ℝ :=
  dickeEnergy ω ω₀ l ψ + κ * ‖lower ψ + raise ψ‖ ^ 2

/-- The Hamiltonian `H + κ(a + a†)²`. -/
noncomputable def dickeHamiltonianWithSquare (N : ℕ) (ω ω₀ l κ : ℝ) :
    DickeStates N →ₗ[ℂ] DickeStates N :=
  dickeHamiltonian N ω ω₀ l + (κ : ℂ) • ((lower + raise) ∘ₗ (lower + raise))

theorem inner_dickeHamiltonianWithSquare (ψ : DickeStates N) :
    (⟪ψ, dickeHamiltonianWithSquare N ω ω₀ l κ ψ⟫_ℂ).re = dickeEnergyWithSquare ω ω₀ l κ ψ := by
  set F : DickeStates N →ₗ[ℂ] DickeStates N := lower + raise with hF
  have h : ⟪ψ, F (F ψ)⟫_ℂ = ⟪F ψ, F ψ⟫_ℂ := by
    set X := F ψ
    rw [hF, LinearMap.add_apply, inner_add_right, ← inner_raise, ← inner_lower, ← inner_add_left,
      add_comm (raise ψ)]
    rfl
  unfold dickeHamiltonianWithSquare dickeEnergyWithSquare
  rw [LinearMap.add_apply, inner_add_right, Complex.add_re, inner_dickeHamiltonian,
    LinearMap.smul_apply, LinearMap.comp_apply, inner_smul_states, Complex.re_ofReal_mul, h]
  exact congrArg (dickeEnergy ω ω₀ l ψ + κ * ·)
    (@norm_sq_eq_re_inner ℂ _ _ _ _ (lower ψ + raise ψ)).symm

private theorem norm_sq_raise (ψ : DickeStates N) :
    ‖raise ψ‖ ^ 2 = ‖lower ψ‖ ^ 2 + ‖ψ‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun s _ => (numberModes Unit).norm_sq_adag () (ψ s)

/-- `‖(a + a†)ψ‖² ≤ 4‖aψ‖² + 2‖ψ‖²`. -/
private theorem norm_sq_field_le (ψ : DickeStates N) :
    ‖lower ψ + raise ψ‖ ^ 2 ≤ 4 * ‖lower ψ‖ ^ 2 + 2 * ‖ψ‖ ^ 2 := by
  have h := parallelogram_law_with_norm ℂ (lower ψ) (raise ψ)
  have h2 := norm_sq_raise ψ
  linarith [sq_nonneg ‖lower ψ - raise ψ‖]

/-- **The lower bound with the term `A²`**: `λ²/(ω + 4κ)` takes the place of `λ²/ω`, and the error
does not grow with `N`. -/
theorem le_dickeEnergyWithSquare (hω : 0 < ω) (h₀ : 0 ≤ ω₀) (hκ : 0 ≤ κ) (hN : N ≠ 0)
    (ψ : DickeStates N) :
    (N * dickePerAtom ω₀ (l ^ 2 / (ω + 4 * κ)) - 2 * (l ^ 2 / (ω + 4 * κ)) - ω / 2) * ‖ψ‖ ^ 2
      ≤ dickeEnergyWithSquare ω ω₀ l κ ψ := by
  have hw : 0 < ω + 4 * κ := by positivity
  set X := lower ψ + raise ψ with hX
  -- the coupling in terms of `a + a†`
  have cross : (⟪totalSpinAt 0 ψ, X⟫_ℂ).re = 2 * (⟪totalSpinAt 0 ψ, lower ψ⟫_ℂ).re := by
    have h : ⟪totalSpinAt 0 ψ, raise ψ⟫_ℂ
        = starRingEnd ℂ ⟪totalSpinAt 0 ψ, lower ψ⟫_ℂ := by
      rw [← inner_lower, lower_totalSpin, inner_totalSpinAt, inner_conj_symm]
    rw [hX, inner_add_right, Complex.add_re, h, Complex.conj_re]
    ring
  -- the same bound as without the square, for the frequency `ω + 4κ` and the field `X / 2`
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  set w := ω + 4 * κ with hwdef
  have key : (N * dickePerAtom ω₀ (l ^ 2 / w) - 2 * (l ^ 2 / w)) * ‖ψ‖ ^ 2
      ≤ w / 4 * ‖X‖ ^ 2 + ω₀ * (⟪ψ, totalSpinAt 2 ψ⟫_ℂ).re
        + 2 * l / √N * (⟪totalSpinAt 0 ψ, X⟫_ℂ).re :=
    le_dickeEnergy_of_field hw h₀ hN ψ X
  have field := mul_le_mul_of_nonneg_left (norm_sq_field_le ψ) (show 0 ≤ ω / 4 by linarith)
  rw [← hX] at field
  have e : 2 * l / √N * (⟪totalSpinAt 0 ψ, X⟫_ℂ).re
      = 4 * l / √N * (⟪totalSpinAt 0 ψ, lower ψ⟫_ℂ).re := by
    rw [cross]
    ring
  unfold dickeEnergyWithSquare dickeEnergy
  rw [← hX]
  have e2 : w / 4 * ‖X‖ ^ 2 = ω / 4 * ‖X‖ ^ 2 + κ * ‖X‖ ^ 2 := by
    rw [hwdef]
    ring
  linarith

/-- The energies of the normalized states with the term `A²`. -/
noncomputable def dickeGroundEnergyWithSquare (N : ℕ) (ω ω₀ l κ : ℝ) : ℝ :=
  sInf ((fun ψ : DickeStates N => dickeEnergyWithSquare ω ω₀ l κ ψ) '' {ψ | ‖ψ‖ = 1})

/-- **No transition**: if `κ ≥ λ²/ω₀` then `E_N/N → -ω₀/2` for every coupling. -/
theorem tendsto_dickeGroundEnergyWithSquare_div (hω : 0 < ω) (h₀ : 0 < ω₀)
    (hκ : l ^ 2 / ω₀ ≤ κ) :
    Tendsto (fun N : ℕ => dickeGroundEnergyWithSquare N ω ω₀ l κ / N) atTop (𝓝 (-(ω₀ / 2))) := by
  have hκ0 : 0 ≤ κ := le_trans (by positivity) hκ
  have hw : 0 < ω + 4 * κ := by positivity
  set g := l ^ 2 / (ω + 4 * κ) with hg
  have hgle : g ≤ ω₀ / 4 := by
    rw [hg, div_le_iff₀ hw]
    rw [div_le_iff₀ h₀] at hκ
    have := mul_pos hω h₀
    linarith
  have he : dickePerAtom ω₀ g = -(ω₀ / 2) := ite_eq_left hgle
  have bounds : ∀ N : ℕ, N ≠ 0 →
      N * -(ω₀ / 2) - 2 * g - ω / 2 ≤ dickeGroundEnergyWithSquare N ω ω₀ l κ ∧
        dickeGroundEnergyWithSquare N ω ω₀ l κ ≤ N * -(ω₀ / 2) + κ := by
    intro N hN
    have low : N * -(ω₀ / 2) - 2 * g - ω / 2 ∈ lowerBounds
        ((fun ψ : DickeStates N => dickeEnergyWithSquare ω ω₀ l κ ψ) '' {ψ | ‖ψ‖ = 1}) := by
      rintro _ ⟨ψ, hψ, rfl⟩
      have h := le_dickeEnergyWithSquare (l := l) hω h₀.le hκ0 hN ψ
      rwa [show ‖ψ‖ = 1 from hψ, one_pow, mul_one, ← hg, he] at h
    -- the state without photons with all spins down
    obtain ⟨ψ, hψ, hl, hz⟩ := exists_vacuum_down N
    have val : dickeEnergyWithSquare ω ω₀ l κ ψ = N * -(ω₀ / 2) + κ := by
      have hX : ‖lower ψ + raise ψ‖ ^ 2 = 1 := by
        rw [hl, zero_add, norm_sq_raise, hl, hψ]
        simp
      have h1 : (⟪ψ, ψ⟫_ℂ).re = 1 := by
        have h := (@norm_sq_eq_re_inner ℂ _ _ _ _ ψ).symm
        rw [hψ, one_pow] at h
        exact h
      unfold dickeEnergyWithSquare dickeEnergy
      rw [hX, hl, hz, inner_zero_right, norm_zero, inner_smul_states, Complex.re_ofReal_mul,
        h1]
      simp only [Complex.zero_re]
      ring
    have mem : N * -(ω₀ / 2) + κ ∈ (fun ψ : DickeStates N => dickeEnergyWithSquare ω ω₀ l κ ψ)
        '' {ψ | ‖ψ‖ = 1} := ⟨ψ, hψ, val⟩
    exact ⟨le_csInf ⟨_, mem⟩ low, csInf_le ⟨_, low⟩ mem⟩
  have lim : ∀ C : ℝ, Tendsto (fun N : ℕ => -(ω₀ / 2) + C / N) atTop (𝓝 (-(ω₀ / 2))) := by
    intro C
    simpa using (tendsto_const_div_atTop_nhds_zero_nat C).const_add (-(ω₀ / 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (lim (-(2 * g) - ω / 2)) (lim κ) ?_ ?_
  all_goals
    filter_upwards [eventually_ne_atTop 0] with N hN
    have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (Nat.pos_of_ne_zero hN)
  · have e : (-(ω₀ / 2) + (-(2 * g) - ω / 2) / N) * N = N * -(ω₀ / 2) - 2 * g - ω / 2 := by
      field_simp
      ring
    rw [le_div_iff₀ hN0, e]
    exact (bounds N hN).1
  · have e : (-(ω₀ / 2) + κ / N) * N = N * -(ω₀ / 2) + κ := by
      field_simp
    rw [div_le_iff₀ hN0, e]
    exact (bounds N hN).2

end PhysicsMath.Optics.DickeModel
