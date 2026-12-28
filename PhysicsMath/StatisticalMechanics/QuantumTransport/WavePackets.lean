module

public import PhysicsMath.Mathematics.ToeplitzMatrices
public import PhysicsMath.StatisticalMechanics.QuantumTransport.FreeFermions

/-!
# Scattering as a steady state: electrons in wave packets

Finitely many leads, the elements of `κ`, send electrons with energies in a band `(lo, hi]` of
width `W` into a conductor. A wave function of one electron is a function `ℝ → κ → ℂ` on the
band, with the inner product `W⁻¹ ∫ ∑ k, conj (v E k) w E k`. The wave packets
`e_s(E) = e^{2πisE/W}` in one lead form an orthonormal basis of it (Martin and Landauer): the
packet `s` arrives at the time `s τ`, `τ = 2π/W` (`ħ = 1`).

The scattering matrix `S(E)` maps incoming to outgoing amplitudes, so the outgoing packet `s` of
the lead `j` is the image of the incoming wave function `S(E)† e_{s j}`. If the incoming
electrons of the lead `k` are occupied with the probability `f k E`, the same for all packets,
then the occupations of `N` successive outgoing packets of the lead `j` form the Toeplitz matrix
of `g_j(E) = ∑ k, |S_jk(E)|² f k E`. The mean net number of electrons per time that leaves through
the lead `j` is the current of **Landauer and Büttiker**.

## Physical assumptions
- The electrons do not interact and scatter elastically with the unitary matrix `S(E)`.
- The incoming electrons of each lead have the occupation `f k E ∈ [0, 1]`, independently for
  different leads and packets; no phase relation between energies, so the state is stationary.

These describe the system (`ScatteringSystem`). Charge and `ħ` are `1`: the conductance `1/(2π)`
is `e²/h`.

Not covered: interactions of the electrons; inelastic scattering; a derivation of this steady
state from an initial state with separate leads; disorder.

## Main definitions
- `ScatteringSystem κ`
- `packet`, `bandInner`, `outgoingOccupation`, `outgoingDistribution`, `current`

## Main results
- `outgoingOccupation_eq_toeplitzMatrix`: the outgoing occupations are derived from `out = S in`
- `meanNumberRate_eq_current`: the mean number of outgoing minus incoming electrons per time is
  `(1/2π) ∫ ∑ k, |S_jk|² (f k - f j)`, for every number of packets
- `sum_current`: conservation of charge
- `current_two_leads`: `I = (1/2π) ∫ 𝒯 (f_L - f_R)`
- `ballisticWire`, `current_ballisticWire`: an example

## References
- R. Landauer, *Spatial variation of currents and fields due to localized scatterers in metallic
  conduction*, IBM J. Res. Dev. **1**, 223 (1957)
- M. Büttiker, *Four-terminal phase-coherent conductance*, Phys. Rev. Lett. **57**, 1761 (1986)
- Th. Martin, R. Landauer, *Wave-packet approach to noise in multichannel mesoscopic systems*,
  Phys. Rev. B **45**, 1742 (1992)
-/

@[expose] public section

open Matrix Finset MeasureTheory PhysicsMath.Mathematics
open scoped Real ComplexOrder ComplexConjugate

namespace PhysicsMath.StatisticalMechanics.QuantumTransport

/-- A conductor between the leads `κ`, described by its scattering matrix on an energy band and
the occupations of the incoming electrons. -/
structure ScatteringSystem (κ : Type*) [Fintype κ] [DecidableEq κ] where
  /-- The bottom of the energy band. -/
  lo : ℝ
  /-- The top of the energy band. -/
  hi : ℝ
  lo_lt_hi : lo < hi
  /-- The scattering matrix: `S E j k` is the amplitude from the lead `k` into the lead `j`. -/
  S : ℝ → Matrix κ κ ℂ
  /-- No electron is lost. -/
  unitary : ∀ E, S E * (S E)ᴴ = 1
  measurable_S : ∀ j k, Measurable fun E => S E j k
  /-- The occupation of the incoming states of each lead. -/
  f : κ → ℝ → ℝ
  measurable_f : ∀ k, Measurable (f k)
  f_nonneg : ∀ k E, 0 ≤ f k E
  f_le_one : ∀ k E, f k E ≤ 1

namespace ScatteringSystem

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (X : ScatteringSystem κ)

/-- The **transmission probability** `|S_jk(E)|²` from the lead `k` into the lead `j`. -/
noncomputable def transmission (j k : κ) (E : ℝ) : ℝ := Complex.normSq (X.S E j k)

/-- The occupation `g_j(E) = ∑ k, |S_jk(E)|² f k E` of the outgoing states of the lead `j`. -/
noncomputable def outgoingDistribution (j : κ) (E : ℝ) : ℝ :=
  ∑ k, X.transmission j k E * X.f k E

/-- The time between two successive wave packets, `2π/W`. -/
noncomputable def packetTime : ℝ := 2 * π / (X.hi - X.lo)

theorem packetTime_pos : 0 < X.packetTime :=
  div_pos Real.two_pi_pos (sub_pos.2 X.lo_lt_hi)

theorem transmission_nonneg (j k : κ) (E : ℝ) : 0 ≤ X.transmission j k E :=
  Complex.normSq_nonneg _

/-- Unitarity: whatever leaves through the lead `j` came from some lead. -/
theorem sum_transmission_row (j : κ) (E : ℝ) : ∑ k, X.transmission j k E = 1 := by
  have h := congrFun (congrFun (X.unitary E) j) j
  rw [Matrix.mul_apply, one_apply_eq] at h
  have h' : ((∑ k, X.transmission j k E : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h]
    exact sum_congr rfl fun k _ => (Complex.mul_conj _).symm
  exact_mod_cast h'

/-- Unitarity: whatever comes in through the lead `k` leaves through some lead. -/
theorem sum_transmission_column (k : κ) (E : ℝ) : ∑ j, X.transmission j k E = 1 := by
  have h' : (X.S E)ᴴ * X.S E = 1 := mul_eq_one_comm.1 (X.unitary E)
  have h := congrFun (congrFun h' k) k
  rw [Matrix.mul_apply, one_apply_eq] at h
  have h' : ((∑ j, X.transmission j k E : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h]
    exact sum_congr rfl fun j _ => Complex.normSq_eq_conj_mul_self
  exact_mod_cast h'

theorem outgoingDistribution_nonneg (j : κ) (E : ℝ) : 0 ≤ X.outgoingDistribution j E :=
  sum_nonneg fun k _ => mul_nonneg (X.transmission_nonneg j k E) (X.f_nonneg k E)

theorem outgoingDistribution_le_one (j : κ) (E : ℝ) : X.outgoingDistribution j E ≤ 1 := by
  refine (sum_le_sum fun k _ => mul_le_of_le_one_right (X.transmission_nonneg j k E)
    (X.f_le_one k E)).trans_eq (X.sum_transmission_row j E)

theorem measurable_transmission (j k : κ) : Measurable (X.transmission j k) :=
  Complex.continuous_normSq.measurable.comp (X.measurable_S j k)

theorem isBoundedSymbol_f (k : κ) : IsBoundedSymbol (X.f k) :=
  ⟨X.measurable_f k, 1, fun E => by
    rw [Real.norm_of_nonneg (X.f_nonneg k E)]
    exact X.f_le_one k E⟩

theorem isBoundedSymbol_outgoingDistribution (j : κ) :
    IsBoundedSymbol (X.outgoingDistribution j) :=
  ⟨Finset.measurable_sum _ fun k _ => (X.measurable_transmission j k).mul (X.measurable_f k), 1,
    fun E => by
      rw [Real.norm_of_nonneg (X.outgoingDistribution_nonneg j E)]
      exact X.outgoingDistribution_le_one j E⟩

theorem isBoundedSymbol_S (j k : κ) : IsBoundedSymbol fun E => X.S E j k := by
  refine ⟨X.measurable_S j k, 1, fun E => ?_⟩
  have h : X.transmission j k E ≤ 1 :=
    (single_le_sum (fun l _ => X.transmission_nonneg j l E) (mem_univ k)).trans_eq
      (X.sum_transmission_row j E)
  rw [transmission, Complex.normSq_eq_norm_sq] at h
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h

/-! ### Wave packets -/

/-- The **wave packet** `s` of the lead `j`: `e^{iEsτ}` in that lead. -/
noncomputable def packet (s : ℤ) (j : κ) (E : ℝ) : κ → ℂ :=
  Pi.single j (bandWave X.lo X.hi s E)

/-- The incoming wave function `S(E)† e_{s j}` that becomes the outgoing packet `s` of the
lead `j`. -/
noncomputable def outgoingPacket (s : ℤ) (j : κ) (E : ℝ) : κ → ℂ := (X.S E)ᴴ *ᵥ X.packet s j E

/-- The inner product of wave functions of one electron. -/
noncomputable def bandInner (v w : ℝ → κ → ℂ) : ℂ :=
  (X.hi - X.lo)⁻¹ • ∫ E in X.lo..X.hi, star (v E) ⬝ᵥ w E

/-- The matrix element `⟨v, F w⟩` of the occupation operator of the incoming electrons. -/
noncomputable def occupationElement (v w : ℝ → κ → ℂ) : ℂ :=
  X.bandInner v fun E k => (X.f k E : ℂ) * w E k

/-- The occupations of the `N` outgoing packets `0 ≤ s < N` of the lead `j`. -/
noncomputable def outgoingOccupation (j : κ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun s t => X.occupationElement (X.outgoingPacket s j) (X.outgoingPacket t j)

/-- The occupations of the `N` incoming packets `0 ≤ s < N` of the lead `j`. -/
noncomputable def incomingOccupation (j : κ) (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun s t => X.occupationElement (X.packet s j) (X.packet t j)

theorem outgoingPacket_apply (s : ℤ) (j k : κ) (E : ℝ) :
    X.outgoingPacket s j E k = bandWave X.lo X.hi s E * conj (X.S E j k) := by
  rw [outgoingPacket, packet, mulVec_single, Pi.smul_apply, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, col_apply, conjTranspose_apply, mul_comm, starRingEnd_apply]

/-- The matrix element between two waves with the same amplitudes at different times is a Fourier
coefficient. -/
theorem bandInner_bandWave (s t : ℤ) (H : ℝ → ℂ) (v w : ℝ → κ → ℂ)
    (h : ∀ E, star (v E) ⬝ᵥ w E = bandWave X.lo X.hi (-(s - t)) E * H E) :
    X.bandInner v w = bandCoeff X.lo_lt_hi H (s - t) := by
  rw [bandInner, bandCoeff_eq_integral]
  congr 1
  exact intervalIntegral.integral_congr fun E _ => h E

private theorem star_bandWave_mul (s t : ℤ) (E : ℝ) :
    conj (bandWave X.lo X.hi s E) * bandWave X.lo X.hi t E
      = bandWave X.lo X.hi (-(s - t)) E := by
  rw [conj_bandWave, bandWave_mul, neg_sub, sub_eq_neg_add t s]

/-- **The occupations of the outgoing packets** are the Toeplitz matrix of
`g_j = ∑ k, |S_jk|² f_k`. -/
theorem outgoingOccupation_eq_toeplitzMatrix (j : κ) (N : ℕ) :
    X.outgoingOccupation j N
      = toeplitzMatrix X.lo_lt_hi (fun E => (X.outgoingDistribution j E : ℂ)) N := by
  ext s t
  refine X.bandInner_bandWave s t _ _ _ fun E => ?_
  rw [outgoingDistribution, Complex.ofReal_sum, mul_sum, dotProduct]
  refine sum_congr rfl fun k _ => ?_
  rw [Pi.star_apply, ← starRingEnd_apply, outgoingPacket_apply, outgoingPacket_apply, map_mul,
    Complex.conj_conj, ← star_bandWave_mul, Complex.ofReal_mul, transmission,
    ← Complex.mul_conj]
  ring

/-- The occupations of the incoming packets are the Toeplitz matrix of `f_j`. -/
theorem incomingOccupation_eq_toeplitzMatrix (j : κ) (N : ℕ) :
    X.incomingOccupation j N = toeplitzMatrix X.lo_lt_hi (fun E => (X.f j E : ℂ)) N := by
  ext s t
  refine X.bandInner_bandWave s t _ _ _ fun E => ?_
  rw [dotProduct, sum_eq_single j]
  · rw [Pi.star_apply, ← starRingEnd_apply, packet, packet, Pi.single_eq_same,
      Pi.single_eq_same, ← star_bandWave_mul]
    ring
  · intro k _ hk
    rw [Pi.star_apply, packet, Pi.single_eq_of_ne hk, star_zero, zero_mul]
  · simp

/-- A Toeplitz matrix of a symbol with values in `[0, 1]` is an occupation matrix. -/
theorem isOccupationMatrix_toeplitzMatrix {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : IsBoundedSymbol g) (h0 : ∀ E, 0 ≤ g E) (h1 : ∀ E, g E ≤ 1) (N : ℕ) :
    IsOccupationMatrix (toeplitzMatrix hab (fun E => (g E : ℂ)) N) := by
  have key : ∀ r : ℝ → ℝ, IsBoundedSymbol r → (∀ E, 0 ≤ r E) → (∀ E, r E ≤ 1) →
      (toeplitzMatrix hab (fun E => (r E : ℂ)) N).PosSemidef := by
    intro r hr h0 h1
    refine (isHermitian_toeplitzMatrix N).posSemidef_iff_eigenvalues_nonneg.2 fun i => ?_
    exact (eigenvalues_toeplitzMatrix_mem_Icc hr h0 h1 N i).1
  refine ⟨key g hg h0 h1, ?_⟩
  have h : 1 - toeplitzMatrix hab (fun E => (g E : ℂ)) N
      = toeplitzMatrix hab (fun E => ((1 - g E : ℝ) : ℂ)) N := by
    ext s t
    have hsum := bandCoeff_add (hab := hab) (f := fun E => ((1 - g E : ℝ) : ℂ))
      (g := fun E => (g E : ℂ))
      (by
        have := (IsBoundedSymbol.const 1).sub hg.ofReal
        simpa only [Complex.ofReal_sub, Complex.ofReal_one] using this) hg.ofReal
      ((s : ℤ) - t)
    have h1' : (fun E => ((1 - g E : ℝ) : ℂ) + (g E : ℂ)) = fun _ => (1 : ℂ) := by
      funext E
      rw [Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel]
    rw [h1', bandCoeff_one] at hsum
    simp only [sub_eq_zero, Int.natCast_inj, Fin.val_inj] at hsum
    rw [Matrix.sub_apply, Matrix.one_apply]
    simp only [toeplitzMatrix, of_apply]
    rw [hsum, add_sub_cancel_right]
  rw [h]
  refine key _ ?_ (fun E => sub_nonneg.2 (h1 E)) fun E => sub_le_self _ (h0 E)
  refine ⟨measurable_const.sub hg.measurable, 1, fun E => ?_⟩
  rw [Real.norm_of_nonneg (sub_nonneg.2 (h1 E))]
  exact sub_le_self _ (h0 E)

/-- The outgoing packets of one lead are in a state of independent fermions. -/
theorem isOccupationMatrix_outgoingOccupation (j : κ) (N : ℕ) :
    IsOccupationMatrix (X.outgoingOccupation j N) := by
  rw [outgoingOccupation_eq_toeplitzMatrix]
  exact isOccupationMatrix_toeplitzMatrix _ (X.isBoundedSymbol_outgoingDistribution j)
    (X.outgoingDistribution_nonneg j) (X.outgoingDistribution_le_one j) N

/-! ### Current -/

/-- The **current of Landauer and Büttiker** that leaves through the lead `j`:
`(1/2π) ∫ ∑ k, |S_jk|² (f k - f j)`. -/
noncomputable def current (j : κ) : ℝ :=
  (2 * π)⁻¹ * ∫ E in X.lo..X.hi, ∑ k, X.transmission j k E * (X.f k E - X.f j E)

private theorem trace_toeplitzMatrix_ofReal {g : ℝ → ℝ} (N : ℕ) :
    (toeplitzMatrix X.lo_lt_hi (fun E => (g E : ℂ)) N).trace
      = ((N * ((X.hi - X.lo)⁻¹ * ∫ E in X.lo..X.hi, g E) : ℝ) : ℂ) := by
  have h : bandCoeff X.lo_lt_hi (fun E => (g E : ℂ)) 0
      = (((X.hi - X.lo)⁻¹ * ∫ E in X.lo..X.hi, g E : ℝ) : ℂ) := by
    rw [bandCoeff_eq_integral]
    simp only [neg_zero, bandWave_zero, one_mul]
    rw [intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul]
  simp [Matrix.trace, toeplitzMatrix, h]

/-- **The formula of Landauer and Büttiker**: the mean number of outgoing minus incoming electrons
in `N > 0` packets of the lead `j`, divided by the time `N τ`, is the current. -/
theorem meanNumberRate_eq_current (j : κ) {N : ℕ} (hN : N ≠ 0) :
    ((X.outgoingOccupation j N).trace - (X.incomingOccupation j N).trace)
        / ((N * X.packetTime : ℝ) : ℂ) = (X.current j : ℂ) := by
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hN
  have hW : X.hi - X.lo ≠ 0 := (sub_pos.2 X.lo_lt_hi).ne'
  rw [outgoingOccupation_eq_toeplitzMatrix, incomingOccupation_eq_toeplitzMatrix,
    trace_toeplitzMatrix_ofReal, trace_toeplitzMatrix_ofReal, ← Complex.ofReal_sub,
    ← Complex.ofReal_div, Complex.ofReal_inj]
  have h : ∫ E in X.lo..X.hi, ∑ k, X.transmission j k E * (X.f k E - X.f j E)
      = (∫ E in X.lo..X.hi, X.outgoingDistribution j E) - ∫ E in X.lo..X.hi, X.f j E := by
    rw [← intervalIntegral.integral_sub
      ((X.isBoundedSymbol_outgoingDistribution j).intervalIntegrable_real _ _)
      ((X.isBoundedSymbol_f j).intervalIntegrable_real _ _)]
    refine intervalIntegral.integral_congr fun E _ => ?_
    simp only [outgoingDistribution, mul_sub, sum_sub_distrib, ← sum_mul,
      X.sum_transmission_row, one_mul]
  rw [current, h, packetTime]
  field_simp

theorem intervalIntegrable_transmission_mul (j k l : κ) (a b : ℝ) :
    IntervalIntegrable (fun E => X.transmission j k E * X.f l E) volume a b := by
  refine IsBoundedSymbol.intervalIntegrable_real
    ⟨(X.measurable_transmission j k).mul (X.measurable_f l), 1, fun E => ?_⟩ a b
  rw [Pi.mul_apply,
    Real.norm_of_nonneg (mul_nonneg (X.transmission_nonneg _ _ _) (X.f_nonneg _ _))]
  refine (mul_le_of_le_one_right (X.transmission_nonneg _ _ _) (X.f_le_one _ _)).trans ?_
  exact (single_le_sum (fun m _ => X.transmission_nonneg j m E) (mem_univ k)).trans_eq
    (X.sum_transmission_row j E)

/-- **Conservation of charge**: the currents out of all leads add up to zero. -/
theorem sum_current : ∑ j, X.current j = 0 := by
  have hint : ∀ j, IntervalIntegrable
      (fun E => ∑ k, X.transmission j k E * (X.f k E - X.f j E)) volume X.lo X.hi := by
    intro j
    have h : ∀ k, IntervalIntegrable (fun E => X.transmission j k E * (X.f k E - X.f j E))
        volume X.lo X.hi := fun k => by
      simp only [mul_sub]
      exact (X.intervalIntegrable_transmission_mul j k k _ _).sub
        (X.intervalIntegrable_transmission_mul j k j _ _)
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum univ fun k _ => h k
  have h : ∀ E, ∑ j, ∑ k, X.transmission j k E * (X.f k E - X.f j E) = 0 := by
    intro E
    simp only [mul_sub, sum_sub_distrib]
    rw [sum_comm]
    simp only [← sum_mul, X.sum_transmission_column, X.sum_transmission_row, one_mul, sub_self]
  simp only [current, ← mul_sum]
  rw [← intervalIntegral.integral_finsetSum fun j _ => hint j]
  simp only [h, intervalIntegral.integral_zero, mul_zero]

/-! ### Two leads -/

/-- With two leads the transmission probability is the same in both directions. -/
theorem transmission_comm (X : ScatteringSystem (Fin 2)) (E : ℝ) :
    X.transmission 0 1 E = X.transmission 1 0 E := by
  have h1 := X.sum_transmission_row 0 E
  have h2 := X.sum_transmission_column 0 E
  rw [Fin.sum_univ_two] at h1 h2
  exact add_left_cancel (h1.trans h2.symm)

/-- **The Landauer formula**: the current into the right lead `1` is
`(1/2π) ∫ 𝒯 (f_L - f_R)` with the left lead `0`. -/
theorem current_two_leads (X : ScatteringSystem (Fin 2)) :
    X.current 1 = (2 * π)⁻¹ * ∫ E in X.lo..X.hi, X.transmission 1 0 E * (X.f 0 E - X.f 1 E) := by
  rw [current]
  simp only [Fin.sum_univ_two, sub_self, mul_zero, add_zero]

/-! ### Example -/

/-- A transparent wire: every electron from one lead leaves through the other one. The electrons
come from the left with energies in `(0, 1]`, and none from the right. -/
noncomputable def ballisticWire : ScatteringSystem (Fin 2) where
  lo := 0
  hi := 1
  lo_lt_hi := one_pos
  S _ := !![0, 1; 1, 0]
  unitary _ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  measurable_S _ _ := measurable_const
  f k _ := if k = 0 then 1 else 0
  measurable_f _ := measurable_const
  f_nonneg k _ := by split_ifs <;> norm_num
  f_le_one k _ := by split_ifs <;> norm_num

/-- The current of the transparent wire at the bias `1` is the quantum of conductance. -/
theorem current_ballisticWire : ballisticWire.current 1 = (2 * π)⁻¹ := by
  have h : ballisticWire.transmission 1 0 = fun _ => 1 := by
    funext E
    simp [transmission, ballisticWire]
  rw [current_two_leads, h]
  simp [ballisticWire]

end ScatteringSystem

end PhysicsMath.StatisticalMechanics.QuantumTransport
