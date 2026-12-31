module

public import Mathlib.MeasureTheory.Integral.Prod
public import PhysicsMath.CondensedMatter.QuantumHall.Operators
public import PhysicsMath.Mathematics.LadderSpectrum
public import PhysicsMath.QuantumMechanics.HarmonicOscillator.Eigenfunctions

/-!
# A quantum dot with a parabolic potential in a magnetic field (Fock)

A particle of charge `q` in the plane in the potential `m ω₀² r²/2` and a perpendicular field `B`
with `ω_c = qB/m > 0`: `H = π²/2m + m ω₀² r²/2`, symmetric gauge. With `Ω² = ω₀² + ω_c²/4` there
are two commuting pairs of ladder operators `a₊`, `a₋`, and
`H = ħω₊ (a₊†a₊ + 1/2) + ħω₋ (a₋†a₋ + 1/2)` with `ω_± = Ω ± ω_c/2`.

What is proved: this identity on smooth functions, and for all `n, k` a nonzero square integrable
smooth eigenfunction with the energy `ħω₊ (n + 1/2) + ħω₋ (k + 1/2)`. That these eigenfunctions
span `L²`, hence that there are no other energies, is not proved.

## Physical assumptions
- One electron with an effective mass in a confinement that is a harmonic potential of the plane
  (inputs that describe the dot); interactions between electrons are neglected, and the spin does
  not enter `H` (no Zeeman energy).

## Main results
- `fockHamiltonian_eq_ladder`
- `fockHamiltonian_fockState`, `fockState_ne_zero`, `memLp_fockState`
- `fockFreq_mul`, `fockFreq_sub`: `ω₊ ω₋ = ω₀²`, `ω₊ - ω₋ = ω_c`
- `fockEnergy_landau`: for `ω₀ = 0` Landau's levels `ħω_c (n + 1/2)`
- `card_shells`: without a field the shells hold `2j` electrons, and `k` shells hold `k (k + 1)`:
  `2, 6, 12, 20`

## References
- V. Fock, Z. Phys. **47**, 446 (1928), doi 10.1007/BF01390750
- S. Tarucha, D. G. Austing, T. Honda, R. J. van der Hage, L. P. Kouwenhoven, Phys. Rev. Lett.
  **77**, 3613 (1996), doi 10.1103/PhysRevLett.77.3613
-/

@[expose] public section

open Complex MeasureTheory SchwartzMap Filter
open PhysicsMath.CondensedMatter.QuantumHall PhysicsMath.Mathematics
  PhysicsMath.QuantumMechanics.HarmonicOscillator
open scoped ContDiff Topology

namespace PhysicsMath.CondensedMatter.QuantumDots

/-! ### The frequencies and the energies -/

/-- `Ω = √(ω₀² + ω_c²/4)`. -/
noncomputable def dotFreq (ω₀ ωc : ℝ) : ℝ := √(ω₀ ^ 2 + ωc ^ 2 / 4)

/-- `ω₊ = Ω + ω_c/2`. -/
noncomputable def fockFreqPlus (ω₀ ωc : ℝ) : ℝ := dotFreq ω₀ ωc + ωc / 2

/-- `ω₋ = Ω - ω_c/2`. -/
noncomputable def fockFreqMinus (ω₀ ωc : ℝ) : ℝ := dotFreq ω₀ ωc - ωc / 2

/-- The energy `ħω₊ (n + 1/2) + ħω₋ (k + 1/2)`. -/
noncomputable def fockEnergy (ħ ω₀ ωc : ℝ) (n k : ℕ) : ℝ :=
  ħ * fockFreqPlus ω₀ ωc * (n + 1 / 2) + ħ * fockFreqMinus ω₀ ωc * (k + 1 / 2)

theorem fockFreq_mul (ω₀ ωc : ℝ) : fockFreqPlus ω₀ ωc * fockFreqMinus ω₀ ωc = ω₀ ^ 2 := by
  have h : dotFreq ω₀ ωc ^ 2 = ω₀ ^ 2 + ωc ^ 2 / 4 := Real.sq_sqrt (by positivity)
  unfold fockFreqPlus fockFreqMinus
  linear_combination h

theorem fockFreq_sub (ω₀ ωc : ℝ) : fockFreqPlus ω₀ ωc - fockFreqMinus ω₀ ωc = ωc := by
  unfold fockFreqPlus fockFreqMinus
  ring

/-- Without confinement `ω₊ = ω_c` and `ω₋ = 0`: Landau's levels `ħω_c (n + 1/2)`, degenerate in
`k`. -/
theorem fockEnergy_landau {ωc : ℝ} (h : 0 ≤ ωc) (ħ : ℝ) (n k : ℕ) :
    fockEnergy ħ 0 ωc n k = ħ * ωc * (n + 1 / 2) := by
  have e : dotFreq 0 ωc = ωc / 2 := by
    rw [dotFreq, show (0 : ℝ) ^ 2 + ωc ^ 2 / 4 = (ωc / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  rw [fockEnergy, fockFreqPlus, fockFreqMinus, e]
  ring

/-- Without a field the energy is `ħω₀ (n + k + 1)`. -/
theorem fockEnergy_zero_field {ω₀ : ℝ} (h : 0 ≤ ω₀) (ħ : ℝ) (n k : ℕ) :
    fockEnergy ħ ω₀ 0 n k = ħ * ω₀ * (n + k + 1) := by
  have e : dotFreq ω₀ 0 = ω₀ := by
    rw [dotFreq, zero_pow two_ne_zero, zero_div, add_zero, Real.sqrt_sq h]
  rw [fockEnergy, fockFreqPlus, fockFreqMinus, e]
  ring

/-- **The shells without a field**: the number of states `(n, k, spin)` with `n + k < N` is
`N (N + 1)`, so the `N` lowest shells hold `2, 6, 12, 20, …` electrons. -/
theorem card_shells (N : ℕ) :
    (((Finset.range N).biUnion Finset.antidiagonal) ×ˢ (Finset.univ : Finset (Fin 2))).card
      = N * (N + 1) := by
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  induction N with
  | zero => rfl
  | succ N ih =>
    have hd : Disjoint ((Finset.range N).biUnion Finset.antidiagonal) (Finset.antidiagonal N) := by
      rw [Finset.disjoint_biUnion_left]
      intro i hi
      rw [Finset.disjoint_left]
      intro p hp hp'
      rw [Finset.mem_antidiagonal] at hp hp'
      rw [Finset.mem_range] at hi
      omega
    rw [Finset.range_add_one, Finset.biUnion_insert, Finset.union_comm,
      Finset.card_union_of_disjoint hd, Finset.Nat.card_antidiagonal, add_mul, ih]
    ring

/-! ### The operators -/

/-- Multiplication by `x`. -/
noncomputable def mulX : Module.End ℂ smoothFns := mulEnd Prod.fst contDiff_fst

/-- Multiplication by `y`. -/
noncomputable def mulY : Module.End ℂ smoothFns := mulEnd Prod.snd contDiff_snd

/-- `∂_x`. -/
noncomputable def dX : Module.End ℂ smoothFns := derivEnd (1, 0)

/-- `∂_y`. -/
noncomputable def dY : Module.End ℂ smoothFns := derivEnd (0, 1)

/-- The function `(x, y) ↦ f x · g y`. -/
noncomputable def tensorFn (f g : 𝓢(ℝ, ℂ)) : smoothFns :=
  ⟨fun r => f r.1 * g r.2, mem_smoothFns.2 (((f.smooth ⊤).comp contDiff_fst).mul
    ((g.smooth ⊤).comp contDiff_snd))⟩

private theorem hasFDerivAt_tensorFn (f g : 𝓢(ℝ, ℂ)) (r : ℝ × ℝ) :
    HasFDerivAt (fun r : ℝ × ℝ => f r.1 * g r.2)
      (f r.1 • (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv g r.2)
        + g r.2 • (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv f r.1)) r := by
  have hf : HasFDerivAt (fun r : ℝ × ℝ => f r.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv f r.1)) r := by
    refine ((f.differentiableAt.hasDerivAt.hasFDerivAt).comp r hasFDerivAt_fst).congr_fderiv ?_
    ext <;> simp
  have hg : HasFDerivAt (fun r : ℝ × ℝ => g r.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (deriv g r.2)) r := by
    refine ((g.differentiableAt.hasDerivAt.hasFDerivAt).comp r hasFDerivAt_snd).congr_fderiv ?_
    ext <;> simp
  exact hf.mul hg

theorem mulX_tensorFn (f g : 𝓢(ℝ, ℂ)) : mulX (tensorFn f g) = tensorFn (positionOp f) g :=
  Subtype.ext <| funext fun r => by
    change (r.1 : ℂ) * (f r.1 * g r.2) = positionOp f r.1 * g r.2
    rw [positionOp_apply, mul_assoc]

theorem mulY_tensorFn (f g : 𝓢(ℝ, ℂ)) : mulY (tensorFn f g) = tensorFn f (positionOp g) :=
  Subtype.ext <| funext fun r => by
    change (r.2 : ℂ) * (f r.1 * g r.2) = f r.1 * positionOp g r.2
    rw [positionOp_apply, mul_left_comm]

theorem dX_tensorFn (f g : 𝓢(ℝ, ℂ)) : dX (tensorFn f g) = tensorFn (derivOp f) g :=
  Subtype.ext <| funext fun r => by
    change fderiv ℝ (fun r : ℝ × ℝ => f r.1 * g r.2) r (1, 0) = derivOp f r.1 * g r.2
    rw [(hasFDerivAt_tensorFn f g r).fderiv, derivOp_apply]
    simp [mul_comm]

theorem dY_tensorFn (f g : 𝓢(ℝ, ℂ)) : dY (tensorFn f g) = tensorFn f (derivOp g) :=
  Subtype.ext <| funext fun r => by
    change fderiv ℝ (fun r : ℝ × ℝ => f r.1 * g r.2) r (0, 1) = f r.1 * derivOp g r.2
    rw [(hasFDerivAt_tensorFn f g r).fderiv, derivOp_apply]
    simp

private theorem fderiv_coord_mul (ψ : smoothFns) (L : ℝ × ℝ →L[ℝ] ℝ) (r v : ℝ × ℝ) :
    fderiv ℝ (fun s => (L s : ℂ) * ψ.1 s) r v
      = L r * fderiv ℝ ψ.1 r v + L v * ψ.1 r := by
  have h : HasFDerivAt (fun s => (L s : ℂ)) (ofRealCLM.comp L) r :=
    ofRealCLM.hasFDerivAt.comp r L.hasFDerivAt
  rw [(h.fun_mul (smoothFns.differentiable ψ r).hasFDerivAt).fderiv]
  simp [mul_comm]

private theorem dX_mulX : dX * mulX = mulX * dX + 1 :=
  LinearMap.ext fun ψ => Subtype.ext <| funext fun r => by
    change fderiv ℝ (fun s : ℝ × ℝ => ((ContinuousLinearMap.fst ℝ ℝ ℝ s : ℝ) : ℂ) * ψ.1 s) r (1, 0)
      = (r.1 : ℂ) * fderiv ℝ ψ.1 r (1, 0) + ψ.1 r
    rw [fderiv_coord_mul]
    simp

private theorem dY_mulY : dY * mulY = mulY * dY + 1 :=
  LinearMap.ext fun ψ => Subtype.ext <| funext fun r => by
    change fderiv ℝ (fun s : ℝ × ℝ => ((ContinuousLinearMap.snd ℝ ℝ ℝ s : ℝ) : ℂ) * ψ.1 s) r (0, 1)
      = (r.2 : ℂ) * fderiv ℝ ψ.1 r (0, 1) + ψ.1 r
    rw [fderiv_coord_mul]
    simp

private theorem dX_mulY : dX * mulY = mulY * dX :=
  LinearMap.ext fun ψ => Subtype.ext <| funext fun r => by
    change fderiv ℝ (fun s : ℝ × ℝ => ((ContinuousLinearMap.snd ℝ ℝ ℝ s : ℝ) : ℂ) * ψ.1 s) r (1, 0)
      = (r.2 : ℂ) * fderiv ℝ ψ.1 r (1, 0)
    rw [fderiv_coord_mul]
    simp

private theorem dY_mulX : dY * mulX = mulX * dY :=
  LinearMap.ext fun ψ => Subtype.ext <| funext fun r => by
    change fderiv ℝ (fun s : ℝ × ℝ => ((ContinuousLinearMap.fst ℝ ℝ ℝ s : ℝ) : ℂ) * ψ.1 s) r (0, 1)
      = (r.1 : ℂ) * fderiv ℝ ψ.1 r (0, 1)
    rw [fderiv_coord_mul]
    simp

private theorem mulY_mulX : mulY * mulX = mulX * mulY :=
  LinearMap.ext fun _ => Subtype.ext <| funext fun _ => mul_left_comm _ _ _

private theorem dY_dX : dY * dX = dX * dY :=
  LinearMap.ext fun ψ => Subtype.ext <| funext fun r => by
    have hψ : ContDiff ℝ 2 ψ.1 := (smoothFns.contDiff ψ).of_le (WithTop.coe_le_coe.2 le_top)
    have h : ∀ v w : ℝ × ℝ, fderiv ℝ (fun s => fderiv ℝ ψ.1 s v) r w
        = fderiv ℝ (fderiv ℝ ψ.1) r w v := fun v w => by
      rw [fderiv_clm_apply ((hψ.fderiv_right (m := 1) le_rfl).differentiable one_ne_zero r)
        (differentiableAt_const _)]
      simp
    change fderiv ℝ (fun s => fderiv ℝ ψ.1 s (1, 0)) r (0, 1)
      = fderiv ℝ (fun s => fderiv ℝ ψ.1 s (0, 1)) r (1, 0)
    rw [h, h]
    exact (hψ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

/-! ### Ladder operators along the axes and circular ones -/

variable (o : Oscillator)

/-- `(x/ℓ + ℓ ∂_x)/√2` with the length `ℓ` of the oscillator `o`. -/
noncomputable def lowerX : Module.End ℂ smoothFns :=
  (√2 : ℂ)⁻¹ • ((o.length : ℂ)⁻¹ • mulX + (o.length : ℂ) • dX)

/-- `(x/ℓ - ℓ ∂_x)/√2`. -/
noncomputable def raiseX : Module.End ℂ smoothFns :=
  (√2 : ℂ)⁻¹ • ((o.length : ℂ)⁻¹ • mulX + (-(o.length : ℂ)) • dX)

/-- `(y/ℓ + ℓ ∂_y)/√2`. -/
noncomputable def lowerY : Module.End ℂ smoothFns :=
  (√2 : ℂ)⁻¹ • ((o.length : ℂ)⁻¹ • mulY + (o.length : ℂ) • dY)

/-- `(y/ℓ - ℓ ∂_y)/√2`. -/
noncomputable def raiseY : Module.End ℂ smoothFns :=
  (√2 : ℂ)⁻¹ • ((o.length : ℂ)⁻¹ • mulY + (-(o.length : ℂ)) • dY)

/-- `a₊ = (a_x + i a_y)/√2`. -/
noncomputable def lowerPlus : Module.End ℂ smoothFns := (√2 : ℂ)⁻¹ • (lowerX o + I • lowerY o)

/-- `a₊†`. -/
noncomputable def raisePlus : Module.End ℂ smoothFns := (√2 : ℂ)⁻¹ • (raiseX o + (-I) • raiseY o)

/-- `a₋ = (a_x - i a_y)/√2`. -/
noncomputable def lowerMinus : Module.End ℂ smoothFns := (√2 : ℂ)⁻¹ • (lowerX o + (-I) • lowerY o)

/-- `a₋†`. -/
noncomputable def raiseMinus : Module.End ℂ smoothFns := (√2 : ℂ)⁻¹ • (raiseX o + I • raiseY o)

private theorem sqrt_two_inv_sq : ((√2 : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  rw [inv_pow, ← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat, one_div]

/-- The commutation rules of the ladder operators along the axes. -/
private theorem axis_rules :
    lowerX o * raiseX o = raiseX o * lowerX o + 1 ∧
    lowerY o * raiseY o = raiseY o * lowerY o + 1 ∧
    lowerX o * raiseY o = raiseY o * lowerX o ∧
    lowerY o * raiseX o = raiseX o * lowerY o ∧
    lowerY o * lowerX o = lowerX o * lowerY o ∧
    raiseY o * raiseX o = raiseX o * raiseY o := by
  have hl : (o.length : ℂ) ≠ 0 := ofReal_ne_zero.2 o.length_pos.ne'
  have h2 := sqrt_two_inv_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [lowerX, raiseX, lowerY, raiseY, mul_add, add_mul, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul, dX_mulX, dY_mulY, dX_mulY, dY_mulX,
      mulY_mulX, dY_dX] <;>
    match_scalars <;> field_simp <;>
    (try simp only [← ofReal_pow, Real.sq_sqrt zero_le_two, ofReal_ofNat]) <;> ring

/-- **Two commuting pairs of ladder operators**: `[a₊, a₊†] = 1`, `[a₋, a₋†] = 1`, and the pairs
commute. -/
theorem circular_rules :
    lowerPlus o * raisePlus o = raisePlus o * lowerPlus o + 1 ∧
    lowerMinus o * raiseMinus o = raiseMinus o * lowerMinus o + 1 ∧
    lowerPlus o * raiseMinus o = raiseMinus o * lowerPlus o ∧
    lowerMinus o * raisePlus o = raisePlus o * lowerMinus o ∧
    raiseMinus o * raisePlus o = raisePlus o * raiseMinus o := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := axis_rules o
  have hs := sqrt_two_inv_sq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [lowerPlus, raisePlus, lowerMinus, raiseMinus, mul_add, add_mul,
      smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, h1, h2, h3, h4, h6] <;>
    match_scalars <;> ring_nf <;> simp only [hs, I_sq] <;> ring

/-! ### The Hamiltonian -/

variable (p : ChargedParticle) (ω₀ : ℝ)

/-- The oscillator with the mass of the particle and the frequency `Ω`. -/
noncomputable def dotOscillator : Oscillator where
  mass := p.mass
  freq := dotFreq ω₀ p.cyclotronFreq
  hbar := p.hbar
  mass_pos := p.mass_pos
  freq_pos := Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _)
    (div_pos (pow_pos p.cyclotronFreq_pos 2) four_pos))
  hbar_pos := p.hbar_pos

/-- **Fock's Hamiltonian** `π²/2m + m ω₀² (x² + y²)/2` in the symmetric gauge. -/
noncomputable def fockHamiltonian : Module.End ℂ smoothFns :=
  hamiltonian p (linearGauge p (1 / 2))
    + ((p.mass * ω₀ ^ 2 / 2 : ℝ) : ℂ) • (mulX * mulX + mulY * mulY)

private theorem πx_symmetric : πx p (linearGauge p (1 / 2))
    = (-(I * p.hbar)) • dX + ((p.charge * p.field / 2 : ℝ) : ℂ) • mulY := by
  refine LinearMap.ext fun ψ => Subtype.ext <| funext fun r => ?_
  change -(I * p.hbar) * fderiv ℝ ψ.1 r (1, 0)
      - (p.charge : ℂ) * (((-(1 - 1 / 2) * p.field * r.2 : ℝ) : ℂ) * ψ.1 r)
    = -(I * p.hbar) * fderiv ℝ ψ.1 r (1, 0)
      + ((p.charge * p.field / 2 : ℝ) : ℂ) * ((r.2 : ℂ) * ψ.1 r)
  push_cast
  ring

private theorem πy_symmetric : πy p (linearGauge p (1 / 2))
    = (-(I * p.hbar)) • dY + (-((p.charge * p.field / 2 : ℝ) : ℂ)) • mulX := by
  refine LinearMap.ext fun ψ => Subtype.ext <| funext fun r => ?_
  change -(I * p.hbar) * fderiv ℝ ψ.1 r (0, 1)
      - (p.charge : ℂ) * (((1 / 2 * p.field * r.1 : ℝ) : ℂ) * ψ.1 r)
    = -(I * p.hbar) * fderiv ℝ ψ.1 r (0, 1)
      + -((p.charge * p.field / 2 : ℝ) : ℂ) * ((r.1 : ℂ) * ψ.1 r)
  push_cast
  ring

/-- **Fock's Hamiltonian as two oscillators**:
`H = ħω₊ (a₊†a₊ + 1/2) + ħω₋ (a₋†a₋ + 1/2)`. -/
theorem fockHamiltonian_eq_ladder :
    fockHamiltonian p ω₀
      = ((p.hbar * fockFreqPlus ω₀ p.cyclotronFreq : ℝ) : ℂ)
          • (raisePlus (dotOscillator p ω₀) * lowerPlus (dotOscillator p ω₀) + (1 / 2 : ℂ) • 1)
        + ((p.hbar * fockFreqMinus ω₀ p.cyclotronFreq : ℝ) : ℂ)
          • (raiseMinus (dotOscillator p ω₀) * lowerMinus (dotOscillator p ω₀)
            + (1 / 2 : ℂ) • 1) := by
  set o := dotOscillator p ω₀ with ho
  set Ω := dotFreq ω₀ p.cyclotronFreq with hΩ
  have hΩ0 : 0 < Ω := o.freq_pos
  have hΩsq : (Ω : ℂ) ^ 2 = ω₀ ^ 2 + (p.cyclotronFreq : ℂ) ^ 2 / 4 := by
    have h : Ω ^ 2 = ω₀ ^ 2 + p.cyclotronFreq ^ 2 / 4 := Real.sq_sqrt (by positivity)
    exact_mod_cast h
  have hl2 : (o.length : ℂ) ^ 2 = p.hbar / (p.mass * Ω) := by
    have h : o.length ^ 2 = p.hbar / (p.mass * Ω) := o.length_sq
    exact_mod_cast h
  have hqB : ((p.charge * p.field : ℝ) : ℂ) = p.mass * p.cyclotronFreq := by
    have h : p.charge * p.field = p.mass * p.cyclotronFreq := by
      rw [ChargedParticle.cyclotronFreq, mul_div_cancel₀ _ p.mass_pos.ne']
    exact_mod_cast h
  have hm : (p.mass : ℂ) ≠ 0 := ofReal_ne_zero.2 p.mass_pos.ne'
  have hh : (p.hbar : ℂ) ≠ 0 := ofReal_ne_zero.2 p.hbar_pos.ne'
  have hΩ' : (Ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hΩ0.ne'
  have hl : (o.length : ℂ) ≠ 0 := ofReal_ne_zero.2 o.length_pos.ne'
  have hs := sqrt_two_inv_sq
  have hs4 : ((√2 : ℂ)⁻¹) ^ 4 = 1 / 4 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hs]
    norm_num
  have hπ : ((p.charge : ℂ) * p.field) = p.mass * p.cyclotronFreq := by
    rw [← hqB, ofReal_mul]
  have hl4 : (o.length : ℂ) ^ 4 = (p.hbar / (p.mass * Ω)) ^ 2 := by
    rw [show 4 = 2 * 2 from rfl, pow_mul, hl2]
  simp only [fockHamiltonian, hamiltonian, πx_symmetric, πy_symmetric, fockFreqPlus,
    fockFreqMinus, ← hΩ, lowerPlus, raisePlus, lowerMinus, raiseMinus, lowerX, raiseX, lowerY,
    raiseY, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, smul_add,
    smul_smul, dX_mulX, dY_mulY, dX_mulY, dY_mulX, mulY_mulX, dY_dX]
  push_cast
  simp only [hπ]
  match_scalars <;> ring_nf <;> simp only [hs4, hl2, I_sq] <;> field_simp <;>
    ring_nf
  all_goals
    rw [hl2]
    field_simp
    linear_combination (-32) * hΩsq

/-! ### The eigenfunctions -/

/-- The ground state `φ(x) φ(y)` with the ground state `φ` of the oscillator. -/
noncomputable def dotGroundState : smoothFns := tensorFn (groundState o) (groundState o)

private theorem lowerX_tensorFn (f g : 𝓢(ℝ, ℂ)) :
    lowerX o (tensorFn f g) = tensorFn (loweringOp o f) g := by
  simp only [lowerX, LinearMap.smul_apply, LinearMap.add_apply, mulX_tensorFn, dX_tensorFn]
  refine Subtype.ext <| funext fun r => ?_
  change (√2 : ℂ)⁻¹ * ((o.length : ℂ)⁻¹ * (positionOp f r.1 * g r.2)
    + (o.length : ℂ) * (derivOp f r.1 * g r.2)) = loweringOp o f r.1 * g r.2
  simp only [loweringOp, LinearMap.smul_apply, LinearMap.add_apply, smul_apply, add_apply,
    smul_eq_mul]
  ring

private theorem lowerY_tensorFn (f g : 𝓢(ℝ, ℂ)) :
    lowerY o (tensorFn f g) = tensorFn f (loweringOp o g) := by
  simp only [lowerY, LinearMap.smul_apply, LinearMap.add_apply, mulY_tensorFn, dY_tensorFn]
  refine Subtype.ext <| funext fun r => ?_
  change (√2 : ℂ)⁻¹ * ((o.length : ℂ)⁻¹ * (f r.1 * positionOp g r.2)
    + (o.length : ℂ) * (f r.1 * derivOp g r.2)) = f r.1 * loweringOp o g r.2
  simp only [loweringOp, LinearMap.smul_apply, LinearMap.add_apply, smul_apply, add_apply,
    smul_eq_mul]
  ring

private theorem raiseX_tensorFn (f g : 𝓢(ℝ, ℂ)) :
    raiseX o (tensorFn f g) = tensorFn (raisingOp o f) g := by
  simp only [raiseX, LinearMap.smul_apply, LinearMap.add_apply, mulX_tensorFn, dX_tensorFn]
  refine Subtype.ext <| funext fun r => ?_
  change (√2 : ℂ)⁻¹ * ((o.length : ℂ)⁻¹ * (positionOp f r.1 * g r.2)
    + -(o.length : ℂ) * (derivOp f r.1 * g r.2)) = raisingOp o f r.1 * g r.2
  simp only [raisingOp, LinearMap.smul_apply, LinearMap.sub_apply, smul_apply, sub_apply,
    smul_eq_mul]
  ring

private theorem raiseY_tensorFn (f g : 𝓢(ℝ, ℂ)) :
    raiseY o (tensorFn f g) = tensorFn f (raisingOp o g) := by
  simp only [raiseY, LinearMap.smul_apply, LinearMap.add_apply, mulY_tensorFn, dY_tensorFn]
  refine Subtype.ext <| funext fun r => ?_
  change (√2 : ℂ)⁻¹ * ((o.length : ℂ)⁻¹ * (f r.1 * positionOp g r.2)
    + -(o.length : ℂ) * (f r.1 * derivOp g r.2)) = f r.1 * raisingOp o g r.2
  simp only [raisingOp, LinearMap.smul_apply, LinearMap.sub_apply, smul_apply, sub_apply,
    smul_eq_mul]
  ring

private theorem lower_dotGroundState :
    lowerPlus o (dotGroundState o) = 0 ∧ lowerMinus o (dotGroundState o) = 0 := by
  have h0 : ∀ f : 𝓢(ℝ, ℂ), tensorFn 0 f = 0 ∧ tensorFn f 0 = 0 := fun f =>
    ⟨Subtype.ext <| funext fun r => zero_mul _, Subtype.ext <| funext fun r => mul_zero _⟩
  have hx : lowerX o (dotGroundState o) = 0 := by
    rw [dotGroundState, lowerX_tensorFn, loweringOp_groundState, (h0 _).1]
  have hy : lowerY o (dotGroundState o) = 0 := by
    rw [dotGroundState, lowerY_tensorFn, loweringOp_groundState, (h0 _).2]
  simp [lowerPlus, lowerMinus, hx, hy]

/-- The state `(a₊†)ⁿ (a₋†)ᵏ φ₀`. -/
noncomputable def fockState (n k : ℕ) : smoothFns :=
  (raisePlus o ^ n) ((raiseMinus o ^ k) (dotGroundState o))

private theorem number_fockState (n k : ℕ) :
    raisePlus o (lowerPlus o (fockState o n k)) = (n : ℂ) • fockState o n k ∧
      raiseMinus o (lowerMinus o (fockState o n k)) = (k : ℂ) • fockState o n k ∧
      (dotGroundState o ≠ 0 → fockState o n k ≠ 0) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := circular_rules o
  obtain ⟨g1, g2⟩ := lower_dotGroundState o
  have hcomm : ∀ a b : Module.End ℂ smoothFns, a * b = b * a → ∀ m : ℕ, ∀ f,
      a f = 0 → a ((b ^ m) f) = 0 := fun a b hab m f hf => by
    have h : a * b ^ m = b ^ m * a := (Commute.pow_right hab m).eq
    rw [← mul_apply_eq_comp, h, mul_apply_eq_comp, hf, map_zero]
  have hplus : ∀ f, lowerPlus o (raisePlus o f) - raisePlus o (lowerPlus o f) = f := fun f => by
    have h := LinearMap.congr_fun h1 f
    rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp] at h
    rw [h, one_apply_eq_self, add_sub_cancel_left]
  have hminus : ∀ f, lowerMinus o (raiseMinus o f) - raiseMinus o (lowerMinus o f) = f :=
    fun f => by
      have h := LinearMap.congr_fun h2 f
      rw [mul_apply_eq_comp, LinearMap.add_apply, mul_apply_eq_comp] at h
      rw [h, one_apply_eq_self, add_sub_cancel_left]
  have v1 : lowerPlus o ((raiseMinus o ^ k) (dotGroundState o)) = 0 := hcomm _ _ h3 k _ g1
  have v2 : lowerMinus o ((raisePlus o ^ n) (dotGroundState o)) = 0 := hcomm _ _ h4 n _ g2
  have hsw : fockState o n k = (raiseMinus o ^ k) ((raisePlus o ^ n) (dotGroundState o)) := by
    have h : raisePlus o ^ n * raiseMinus o ^ k = raiseMinus o ^ k * raisePlus o ^ n :=
      (Commute.pow_pow h5 k n).eq.symm
    exact LinearMap.congr_fun h (dotGroundState o)
  refine ⟨ladder_number_pow hplus v1 n, ?_, fun h0 => ?_⟩
  · rw [hsw]
    exact ladder_number_pow hminus v2 k
  · exact ladder_pow_ne_zero hplus v1 (ladder_pow_ne_zero hminus g2 h0 k) n

/-- **The eigenfunctions**: `H ψ = (ħω₊ (n + 1/2) + ħω₋ (k + 1/2)) ψ`. -/
theorem fockHamiltonian_fockState (n k : ℕ) :
    fockHamiltonian p ω₀ (fockState (dotOscillator p ω₀) n k)
      = (fockEnergy p.hbar ω₀ p.cyclotronFreq n k : ℂ)
        • fockState (dotOscillator p ω₀) n k := by
  obtain ⟨h1, h2, -⟩ := number_fockState (dotOscillator p ω₀) n k
  rw [fockHamiltonian_eq_ladder]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, mul_apply_eq_comp, one_apply_eq_self,
    h1, h2, fockEnergy]
  push_cast
  module

/-- The eigenfunctions do not vanish. -/
theorem fockState_ne_zero (n k : ℕ) : fockState o n k ≠ 0 := by
  refine (number_fockState o n k).2.2 fun h => ?_
  have h0 := congrArg (fun ψ : smoothFns => ψ.1 (0, 0)) h
  have hg : groundState o 0 ≠ 0 := by
    rw [groundState_apply]
    refine mul_ne_zero (inv_ne_zero (ofReal_ne_zero.2 ?_)) (Complex.exp_ne_zero _)
    have := o.length_pos
    positivity
  exact mul_ne_zero hg hg h0

/-- The finite sums of products `f(x) g(y)` of Schwartz functions. -/
private noncomputable def productSpan : Submodule ℂ smoothFns :=
  Submodule.span ℂ (Set.range fun q : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) => tensorFn q.1 q.2)

private theorem tensorFn_mem_productSpan (f g : 𝓢(ℝ, ℂ)) : tensorFn f g ∈ productSpan :=
  Submodule.subset_span ⟨(f, g), rfl⟩

private theorem mapsTo_productSpan (T : Module.End ℂ smoothFns)
    (h : ∀ f g : 𝓢(ℝ, ℂ), T (tensorFn f g) ∈ productSpan) {ψ : smoothFns}
    (hψ : ψ ∈ productSpan) : T ψ ∈ productSpan := by
  have hle : productSpan ≤ productSpan.comap T := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, rfl⟩
    exact h q.1 q.2
  exact hle hψ

private theorem memLp_of_mem_productSpan {ψ : smoothFns} (hψ : ψ ∈ productSpan) :
    MemLp ψ.1 2 := by
  induction hψ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨f, g⟩, rfl⟩ := hx
    have hm : AEStronglyMeasurable (tensorFn f g).1 volume :=
      (smoothFns.contDiff _).continuous.aestronglyMeasurable
    rw [memLp_two_iff_integrable_sq_norm hm]
    have hf := (memLp_two_iff_integrable_sq_norm f.continuous.aestronglyMeasurable).1
      (f.memLp 2 two_ne_zero volume)
    have hg := (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).1
      (g.memLp 2 two_ne_zero volume)
    refine (hf.mul_prod hg).congr (Eventually.of_forall fun r => ?_)
    change ‖f r.1‖ ^ 2 * ‖g r.2‖ ^ 2 = ‖f r.1 * g r.2‖ ^ 2
    rw [norm_mul, mul_pow]
  | zero => exact MemLp.zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.const_smul c

/-- **The eigenfunctions are square integrable.** -/
theorem memLp_fockState (n k : ℕ) : MemLp (fockState o n k).1 2 := by
  have hX : ∀ ψ ∈ productSpan, raiseX o ψ ∈ productSpan := fun ψ h =>
    mapsTo_productSpan _ (fun f g => by
      rw [raiseX_tensorFn]; exact tensorFn_mem_productSpan _ _) h
  have hY : ∀ ψ ∈ productSpan, raiseY o ψ ∈ productSpan := fun ψ h =>
    mapsTo_productSpan _ (fun f g => by
      rw [raiseY_tensorFn]; exact tensorFn_mem_productSpan _ _) h
  have hP : ∀ ψ ∈ productSpan, raisePlus o ψ ∈ productSpan := fun ψ h =>
    productSpan.smul_mem _ (productSpan.add_mem (hX ψ h) (productSpan.smul_mem (-I) (hY ψ h)))
  have hM : ∀ ψ ∈ productSpan, raiseMinus o ψ ∈ productSpan := fun ψ h =>
    productSpan.smul_mem _ (productSpan.add_mem (hX ψ h) (productSpan.smul_mem I (hY ψ h)))
  have hpow : ∀ T : Module.End ℂ smoothFns, (∀ ψ ∈ productSpan, T ψ ∈ productSpan) →
      ∀ m : ℕ, ∀ ψ ∈ productSpan, (T ^ m) ψ ∈ productSpan := fun T hT m => by
    induction m with
    | zero => exact fun ψ h => h
    | succ m ih =>
      intro ψ h
      rw [pow_succ, mul_apply_eq_comp]
      exact ih _ (hT ψ h)
  exact memLp_of_mem_productSpan (hpow _ hP n _ (hpow _ hM k _ (tensorFn_mem_productSpan _ _)))

end PhysicsMath.CondensedMatter.QuantumDots
