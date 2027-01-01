module

public import PhysicsMath.CondensedMatter.FermiLiquids.Thermodynamics

/-!
# Galilei invariance, the effective mass and first sound

Boost the whole liquid by the momentum `q` per particle. The energy of an excitation of momentum
`p` changes by `p·q/m`, with the mass `m` of the *particles*. Seen from the other side, the
excitation has the momentum `p + q` and the Fermi surface is displaced by the energy
`u(n) = v_F q·n`, with `v_F = p_F/m*`. Its energy changes by `v_F n·q` and by the interaction with
the displaced surface, `⟨F(n·n') u(n')⟩ = (F₁/3) v_F n·q`. Equality of the two is

`m*/m = 1 + F₁ˢ/3`.

So the mass is positive iff Pomeranchuk's condition for `l = 1` holds, and the current of an
excitation, which is its velocity `v_F n` together with the drag of the others, is `p/m`, not
`p/m*`. With the compressibility, the hydrodynamic (first) sound has the velocity
`c₁² = (v_F²/3)(1 + F₀ˢ)(1 + F₁ˢ/3)`.

## Physical assumptions
- Those of `Thermodynamics.lean`.
- **Galilei invariance** (`IsGalileiInvariant`): a boost by `q` changes the energy of an
  excitation of momentum `p = p_F n` by `p·q/m`, and this is the sum of the change of its energy
  `v_F n·q` at the shifted momentum and of the interaction with the displaced Fermi surface.
- For first sound: collisions keep the liquid in local equilibrium (low frequencies), and the
  linearized equations of continuity and of Euler hold, with the mass density `n m` and the
  pressure gradient `n ∇μ` (`IsSoundWave`).

## Main definitions
- `quasiparticleCurrent c v_F q n`: the current of an excitation along `q`
- `IsGalileiInvariant c p_F m m*`
- `IsSoundWave n m κ k ω a b`

## Main results
- `quasiparticleCurrent_eq`: `J = (1 + F₁/3) v_F n`
- `isGalileiInvariant_iff`: **`m*/m = 1 + F₁/3`**
- `mass_pos_iff`: `m* > 0` iff `F₁ > -3`
- `quasiparticleCurrent_eq_div_mass`: **the current is `p/m`**
- `exists_isSoundWave_iff`: the dispersion relation of sound
- `firstSoundSq_eq`: **`c₁² = (v_F²/3)(1 + F₀)(1 + F₁/3)`**
- `exists_isSoundWave_real_iff`: the frequencies are real iff the compressibility is positive

## Not covered
Liquids in a crystal, where there is no Galilei invariance; relativistic liquids; viscosity.

## References
- L. D. Landau, *The theory of a Fermi liquid*, Sov. Phys. JETP **3**, 920 (1957)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.FermiLiquids

open Real MeasureTheory Set Matrix Filter
open PhysicsMath.Mathematics
open scoped Real Topology

/-- The current along `q` of an excitation in the direction `n`: its velocity `v_F q·n` plus the
drag of the other excitations, `⟨F(n·n') v_F q·n'⟩`. -/
noncomputable def quasiparticleCurrent (c : ℕ → ℝ) (vF : ℝ) (q n : Space3) : ℝ :=
  vF * (q ⬝ᵥ n) + interaction (legendreKernel c) (fun n' => vF * (q ⬝ᵥ n')) n

/-- **Galilei invariance**: a boost by `q` changes the energy of an excitation of momentum `p_F n`
by `p_F (q·n)/m`, with the mass `m` of the particles. On the side of the quasiparticles the change
is `quasiparticleCurrent` with the velocity `v_F = p_F/m*`. -/
def IsGalileiInvariant (c : ℕ → ℝ) (pF m mstar : ℝ) : Prop :=
  ∀ q n : Space3, n ⬝ᵥ n = 1 → quasiparticleCurrent c (pF / mstar) q n = pF * (q ⬝ᵥ n) / m

/-- `n ↦ q·n` is a spherical harmonic of degree one. -/
theorem isSphericalHarmonic_dotProduct (q : Space3) : IsSphericalHarmonic 1 fun n => q ⬝ᵥ n := by
  refine ⟨∑ i, MvPolynomial.C (q i : ℂ) * MvPolynomial.X i,
    ⟨MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => MvPolynomial.isHomogeneous_C_mul_X _ i, ?_⟩,
    fun n => ?_⟩
  · refine Finset.sum_eq_zero fun j _ => ?_
    have h : ∀ i : Fin 3, MvPolynomial.pderiv j
        (MvPolynomial.C (q i : ℂ) * MvPolynomial.X i) = MvPolynomial.C (if i = j then (q i : ℂ)
          else 0) := by
      intro i
      rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, MvPolynomial.C_mul']
      split_ifs with hij
      · subst hij
        rw [Pi.single_eq_same, MvPolynomial.smul_eq_C_mul, mul_one]
      · rw [Pi.single_eq_of_ne hij, smul_zero, map_zero]
    simp only [map_sum, h, MvPolynomial.pderiv_C, Finset.sum_const_zero]
  · simp [polyFun, dotProduct]

/-- **The current of an excitation** is `(1 + F₁/3) v_F n`: the drag of the others is `F₁/3`
times its own velocity. -/
theorem quasiparticleCurrent_eq {c : ℕ → ℝ} (hc : Summable fun l => |c l|) (vF : ℝ) (q : Space3)
    {n : Space3} (hn : n ⬝ᵥ n = 1) :
    quasiparticleCurrent c vF q n = (1 + c 1 / 3) * (vF * (q ⬝ᵥ n)) := by
  have h := interaction_sphericalHarmonic hc (isSphericalHarmonic_dotProduct (vF • q)) hn
  simp only [smul_dotProduct, smul_eq_mul] at h
  rw [quasiparticleCurrent, h]
  push_cast
  ring

/-- **The effective mass**: a Fermi liquid is Galilei invariant iff `m*/m = 1 + F₁/3`. -/
theorem isGalileiInvariant_iff {c : ℕ → ℝ} (hc : Summable fun l => |c l|) {pF m mstar : ℝ}
    (hp : pF ≠ 0) (hm : m ≠ 0) (hms : mstar ≠ 0) :
    IsGalileiInvariant c pF m mstar ↔ mstar / m = 1 + c 1 / 3 := by
  constructor
  · intro h
    have hn : (![1, 0, 0] : Space3) ⬝ᵥ ![1, 0, 0] = 1 := by simp [dotProduct, Fin.sum_univ_three]
    have h1 := h ![1, 0, 0] ![1, 0, 0] hn
    rw [quasiparticleCurrent_eq hc _ _ hn, hn, mul_one, mul_one] at h1
    field_simp at h1 ⊢
    linear_combination -h1
  · intro h q n hn
    rw [quasiparticleCurrent_eq hc _ _ hn, ← h]
    field_simp

/-- The effective mass is positive iff Pomeranchuk's condition for `l = 1` holds. -/
theorem mass_pos_iff {c : ℕ → ℝ} {m mstar : ℝ} (hm : 0 < m) (h : mstar / m = 1 + c 1 / 3) :
    0 < mstar ↔ -3 < c 1 := by
  rw [show mstar = m * (1 + c 1 / 3) by rw [← h]; field_simp, mul_pos_iff_of_pos_left hm]
  constructor <;> intro <;> linarith

/-- **With the effective mass of Galilei invariance the current of an excitation is `p/m`**, with
the bare mass, although its group velocity is `p/m*`. -/
theorem quasiparticleCurrent_eq_div_mass {c : ℕ → ℝ} (hc : Summable fun l => |c l|)
    {pF m mstar : ℝ} (hm : m ≠ 0) (hms : mstar ≠ 0) (h : mstar / m = 1 + c 1 / 3) (q : Space3)
    {n : Space3} (hn : n ⬝ᵥ n = 1) :
    quasiparticleCurrent c (pF / mstar) q n = pF * (q ⬝ᵥ n) / m := by
  rw [quasiparticleCurrent_eq hc _ _ hn, ← h]
  field_simp

/-! ### First sound -/

/-- The linearized equations for a plane wave with the density `a` and the velocity `b`, in a
liquid of number density `n`, particle mass `m` and `κ = ∂μ/∂n`: continuity `ω a = n k b` and
Euler `m ω b = k κ a`. -/
structure IsSoundWave (n m κ k ω : ℝ) (a b : ℂ) : Prop where
  /-- The equation of continuity. -/
  continuity : (ω : ℂ) * a = n * k * b
  /-- Newton's law for an element of the liquid. -/
  euler : (m : ℂ) * ω * b = k * κ * a

/-- **Sound**: there is a wave with a density variation iff `ω² = (n κ/m) k²`. -/
theorem exists_isSoundWave_iff {n m κ k ω : ℝ} (hn : n ≠ 0) (hm : m ≠ 0) (hk : k ≠ 0) :
    (∃ a b : ℂ, a ≠ 0 ∧ IsSoundWave n m κ k ω a b) ↔ ω ^ 2 = n * κ / m * k ^ 2 := by
  have hn' : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hn
  have hk' : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hk
  constructor
  · rintro ⟨a, b, ha, h⟩
    have e : ((m : ℂ) * ω ^ 2 - n * κ * k ^ 2) * a = 0 := by
      linear_combination (m : ℂ) * ω * h.continuity + (n : ℂ) * k * h.euler
    have e' : (m : ℂ) * ω ^ 2 - n * κ * k ^ 2 = 0 := (mul_eq_zero.1 e).resolve_right ha
    have e'' : m * ω ^ 2 - n * κ * k ^ 2 = 0 := by exact_mod_cast e'
    field_simp
    linear_combination e''
  · intro h
    have h' : (m : ℂ) * ω ^ 2 = n * κ * k ^ 2 := by
      have : m * ω ^ 2 = n * κ * k ^ 2 := by
        rw [h]
        field_simp
      exact_mod_cast this
    refine ⟨1, ω / (n * k), one_ne_zero, ?_, ?_⟩
    · field_simp
    · field_simp
      linear_combination h'

/-- The squared velocity of first sound, `n κ/m` with `κ = ∂μ/∂n = (1 + F₀)/N₀`. -/
noncomputable def firstSoundSq (c : ℕ → ℝ) (pF m mstar ħ : ℝ) : ℝ :=
  fermiNumberDensity pF ħ * ((1 + c 0) / fermiDensityOfStates mstar pF ħ) / m

/-- **The velocity of first sound**: `c₁² = (v_F²/3)(1 + F₀)(1 + F₁/3)`. -/
theorem firstSoundSq_eq {c : ℕ → ℝ} {pF m mstar ħ : ℝ} (hp : pF ≠ 0) (hħ : ħ ≠ 0) (hm : m ≠ 0)
    (hms : mstar ≠ 0) (h : mstar / m = 1 + c 1 / 3) :
    firstSoundSq c pF m mstar ħ = (pF / mstar) ^ 2 / 3 * (1 + c 0) * (1 + c 1 / 3) := by
  rw [← h, firstSoundSq, fermiNumberDensity, fermiDensityOfStates]
  have := pi_pos.ne'
  field_simp

/-- **First sound is a wave iff the liquid is stable against compression**: for a positive
effective mass there are waves with a real frequency at `k ≠ 0` iff `F₀ ≥ -1`. -/
theorem exists_isSoundWave_real_iff {c : ℕ → ℝ} {pF m mstar ħ k : ℝ} (hp : 0 < pF) (hħ : 0 < ħ)
    (hm : 0 < m) (hms : 0 < mstar) (hk : k ≠ 0) :
    (∃ (ω : ℝ) (a b : ℂ), a ≠ 0 ∧ IsSoundWave (fermiNumberDensity pF ħ) m
        ((1 + c 0) / fermiDensityOfStates mstar pF ħ) k ω a b) ↔ -1 ≤ c 0 := by
  have hn : 0 < fermiNumberDensity pF ħ := by
    unfold fermiNumberDensity
    positivity
  have hN : 0 < fermiDensityOfStates mstar pF ħ := by
    unfold fermiDensityOfStates
    positivity
  have hk2 : 0 < k ^ 2 := by positivity
  simp only [exists_isSoundWave_iff hn.ne' hm.ne' hk]
  have e : fermiNumberDensity pF ħ * ((1 + c 0) / fermiDensityOfStates mstar pF ħ) / m * k ^ 2
      = (1 + c 0) * (fermiNumberDensity pF ħ / fermiDensityOfStates mstar pF ħ / m * k ^ 2) := by
    ring
  have hpos : 0 < fermiNumberDensity pF ħ / fermiDensityOfStates mstar pF ħ / m * k ^ 2 :=
    mul_pos (div_pos (div_pos hn hN) hm) hk2
  rw [e]
  constructor
  · rintro ⟨ω, h⟩
    have := nonneg_of_mul_nonneg_left (h ▸ sq_nonneg ω) hpos
    linarith
  · intro h
    exact ⟨_, sq_sqrt (mul_nonneg (by linarith) hpos.le)⟩

end PhysicsMath.CondensedMatter.FermiLiquids
