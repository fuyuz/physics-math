module

public import PhysicsMath.StatisticalMechanics.QuantumTransport.WavePackets

/-!
# The noise of the current (Büttiker)

The net charge that leaves through the lead `j` during `N` wave packets is the number of outgoing
minus the number of incoming electrons in them: `dΓ(X)` with `X = S† P S - P`, where `P` projects
on the packets `0 ≤ s < N` of the lead `j`. For independent fermions with the occupation operator
`F` its variance is `Tr (F X (1 - F) X)`, the formula of `covariance_exteriorDeriv`. Here there
are infinitely many modes, but `X` has finite rank, `X = ∑_α σ_α |v_α⟩⟨v_α|`, and the trace is
a finite sum of matrix elements (`chargeVariance`). Its limit per time is
`(1/2π) ∫ ∑_{kl} |A_kl|² f_k (1 - f_l)` with `A(E) = S† 1_j S - 1_j`.

## Physical assumptions
Those of `WavePackets`. That the variance of `dΓ(X)` in this state is `Tr (F X (1 - F) X)` is
proved for finitely many modes (`covariance_exteriorDeriv`); here it is taken as the definition of
the variance.

Not covered: the correlations between different leads; the noise at finite frequencies.

## Main definitions
- `chargeVariance`, `scatteringMatrixElement`

## Main results
- `tendsto_chargeVariance_div`: **Büttiker's formula**
- `noise_two_leads`: for two leads,
  `(1/2π) ∫ [𝒯 (f_L (1 - f_L) + f_R (1 - f_R)) + 𝒯 (1 - 𝒯) (f_L - f_R)²]`

## References
- M. Büttiker, *Scattering theory of current and intensity noise correlations in conductors and
  wave guides*, Phys. Rev. B **46**, 12485 (1992)
- Th. Martin, R. Landauer, *Wave-packet approach to noise in multichannel mesoscopic systems*,
  Phys. Rev. B **45**, 1742 (1992)
-/

@[expose] public section

open Matrix Finset MeasureTheory Filter PhysicsMath.Mathematics
open scoped Real ComplexConjugate Topology

namespace PhysicsMath.StatisticalMechanics.QuantumTransport.ScatteringSystem

variable {κ : Type*} [Fintype κ] [DecidableEq κ] (X : ScatteringSystem κ)

/-- The wave functions that span the range of the net charge operator: the preimages of the
outgoing packets and the incoming packets. -/
noncomputable def chargeVector (j : κ) {N : ℕ} : Fin 2 × Fin N → ℝ → κ → ℂ := fun α =>
  if α.1 = 0 then X.outgoingPacket α.2 j else X.packet α.2 j

/-- The sign with which `chargeVector` counts. -/
def chargeSign (a : Fin 2) : ℂ := if a = 0 then 1 else -1

/-- The **variance of the net charge** that leaves through the lead `j` in `N` packets,
`Tr (F X (1 - F) X)` with `X = ∑_α σ_α |v_α⟩⟨v_α|`. -/
noncomputable def chargeVariance (j : κ) (N : ℕ) : ℂ :=
  ∑ α : Fin 2 × Fin N, ∑ β : Fin 2 × Fin N, chargeSign α.1 * chargeSign β.1
    * X.occupationElement (X.chargeVector j β) (X.chargeVector j α)
    * (X.bandInner (X.chargeVector j α) (X.chargeVector j β)
      - X.occupationElement (X.chargeVector j α) (X.chargeVector j β))

/-- The matrix `A(E) = S† 1_j S - 1_j` of the net charge at the energy `E`. -/
noncomputable def scatteringMatrixElement (j : κ) (E : ℝ) : Matrix κ κ ℂ :=
  (X.S E)ᴴ * Matrix.single j j 1 * X.S E - Matrix.single j j 1

/-- The amplitudes of `chargeVector`. -/
private noncomputable def amplitude (j : κ) (a : Fin 2) (E : ℝ) (k : κ) : ℂ :=
  if a = 0 then conj (X.S E j k) else if k = j then 1 else 0

private theorem isBoundedSymbol_amplitude (j : κ) (a : Fin 2) (k : κ) :
    IsBoundedSymbol fun E => X.amplitude j a E k := by
  unfold amplitude
  split_ifs
  · exact (X.isBoundedSymbol_S j k).star
  · exact IsBoundedSymbol.const 1
  · exact IsBoundedSymbol.const 0

private theorem chargeVector_apply (j : κ) {N : ℕ} (α : Fin 2 × Fin N) (E : ℝ) (k : κ) :
    X.chargeVector j α E k
      = bandWave X.lo X.hi (α.2 : ℕ) E * X.amplitude j α.1 E k := by
  rw [chargeVector, amplitude]
  split_ifs with h hk
  · exact X.outgoingPacket_apply _ _ _ _
  · rw [packet, hk, Pi.single_eq_same, mul_one]
  · rw [packet, Pi.single_eq_of_ne hk, mul_zero]

/-- The function `∑ k, conj (u_b k) w_k (u_a k)` of the energy. -/
private noncomputable def overlap (j : κ) (w : κ → ℝ → ℝ) (b a : Fin 2) (E : ℝ) : ℂ :=
  ∑ k, conj (X.amplitude j b E k) * (w k E : ℂ) * X.amplitude j a E k

private theorem isBoundedSymbol_overlap (j : κ) {w : κ → ℝ → ℝ} (hw : ∀ k, IsBoundedSymbol (w k))
    (b a : Fin 2) : IsBoundedSymbol (X.overlap j w b a) :=
  IsBoundedSymbol.sum _ fun k _ => (((X.isBoundedSymbol_amplitude j b k).star.mul
    (hw k).ofReal).mul (X.isBoundedSymbol_amplitude j a k))

private theorem bandInner_chargeVector (j : κ) {N : ℕ} (α β : Fin 2 × Fin N) (w : κ → ℝ → ℝ) :
    X.bandInner (X.chargeVector j β) (fun E k => (w k E : ℂ) * X.chargeVector j α E k)
      = bandCoeff X.lo_lt_hi (X.overlap j w β.1 α.1) (((β.2 : ℕ) : ℤ) - (α.2 : ℕ)) := by
  refine X.bandInner_bandWave _ _ _ _ _ fun E => ?_
  rw [overlap, mul_sum, dotProduct]
  refine sum_congr rfl fun k _ => ?_
  rw [Pi.star_apply, ← starRingEnd_apply, chargeVector_apply, chargeVector_apply, map_mul,
    conj_bandWave, neg_sub, sub_eq_add_neg ((α.2 : ℕ) : ℤ), add_comm ((α.2 : ℕ) : ℤ),
    ← bandWave_mul]
  ring

private theorem intervalIntegrable_dotProduct (j : κ) {N : ℕ} (α β : Fin 2 × Fin N)
    (w : κ → ℝ → ℝ) (hw : ∀ k, IsBoundedSymbol (w k)) :
    IntervalIntegrable (fun E => star (X.chargeVector j β E)
      ⬝ᵥ fun k => (w k E : ℂ) * X.chargeVector j α E k) volume X.lo X.hi := by
  refine (IsBoundedSymbol.sum univ fun k _ => ?_).intervalIntegrable _ _
  have h : ∀ γ : Fin 2 × Fin N, IsBoundedSymbol fun E => X.chargeVector j γ E k := by
    intro γ
    simp only [chargeVector_apply]
    exact (isBoundedSymbol_bandWave _ _ _).mul (X.isBoundedSymbol_amplitude _ _ _)
  exact (h β).star.mul ((hw k).ofReal.mul (h α))

private theorem sub_occupationElement (j : κ) {N : ℕ} (α β : Fin 2 × Fin N) :
    X.bandInner (X.chargeVector j α) (X.chargeVector j β)
        - X.occupationElement (X.chargeVector j α) (X.chargeVector j β)
      = bandCoeff X.lo_lt_hi (X.overlap j (fun k E => 1 - X.f k E) α.1 β.1)
          (((α.2 : ℕ) : ℤ) - (β.2 : ℕ)) := by
  have h1 := X.intervalIntegrable_dotProduct j β α (fun _ _ => 1)
    fun _ => ⟨measurable_const, 1, fun _ => by simp⟩
  have hf := X.intervalIntegrable_dotProduct j β α X.f X.isBoundedSymbol_f
  simp only [Complex.ofReal_one, one_mul] at h1
  rw [← bandInner_chargeVector, occupationElement, bandInner, bandInner, bandInner, ← smul_sub,
    ← intervalIntegral.integral_sub h1 hf]
  congr 1
  refine intervalIntegral.integral_congr fun E _ => ?_
  rw [← dotProduct_sub]
  congr 1
  funext k
  rw [Pi.sub_apply, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]

/-- The integrand of Büttiker's formula as a trace over the amplitudes. -/
private theorem sum_overlap_mul (j : κ) (E : ℝ) :
    ∑ a : Fin 2, ∑ b : Fin 2, chargeSign a * chargeSign b
        * (X.overlap j X.f b a E * X.overlap j (fun k E => 1 - X.f k E) a b E)
      = ((∑ k, ∑ l, Complex.normSq (X.scatteringMatrixElement j E k l)
          * (X.f k E * (1 - X.f l E)) : ℝ) : ℂ) := by
  have hA : ∀ k l, X.scatteringMatrixElement j E k l
      = ∑ a : Fin 2, chargeSign a * (X.amplitude j a E k * conj (X.amplitude j a E l)) := by
    intro k l
    have h1 : ((X.S E)ᴴ * Matrix.single j j (1 : ℂ) * X.S E) k l
        = conj (X.S E j k) * X.S E j l := by
      rw [Matrix.mul_apply, sum_eq_single j]
      · rw [mul_single_apply_same, mul_one, conjTranspose_apply, starRingEnd_apply]
      · intro m _ hm
        rw [mul_single_apply_of_ne _ _ _ _ _ hm, zero_mul]
      · simp
    have h2 : Matrix.single j j (1 : ℂ) k l
        = (if k = j then 1 else 0) * conj (if l = j then (1 : ℂ) else 0) := by
      rw [Matrix.single_apply]
      by_cases hk : k = j <;> by_cases hl : l = j <;> simp [hk, hl, Ne.symm]
    rw [scatteringMatrixElement, Matrix.sub_apply, h1, h2, Fin.sum_univ_two]
    simp only [chargeSign, amplitude, ite_true, one_ne_zero, ite_false, Complex.conj_conj]
    ring
  rw [Complex.ofReal_sum]
  have hR : ∀ k, ((∑ l, Complex.normSq (X.scatteringMatrixElement j E k l)
        * (X.f k E * (1 - X.f l E)) : ℝ) : ℂ)
      = ∑ l, ∑ a : Fin 2, ∑ b : Fin 2, chargeSign a * chargeSign b
          * ((conj (X.amplitude j b E k) * (X.f k E : ℂ) * X.amplitude j a E k)
            * (conj (X.amplitude j a E l) * ((1 - X.f l E : ℝ) : ℂ)
              * X.amplitude j b E l)) := by
    intro k
    rw [Complex.ofReal_sum]
    refine sum_congr rfl fun l _ => ?_
    have hs : ∀ a : Fin 2, conj (chargeSign a) = chargeSign a := fun a => by
      unfold chargeSign
      split_ifs <;> simp
    rw [Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self, hA, map_sum, sum_mul_sum]
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [map_mul, map_mul, hs, Complex.conj_conj, Complex.ofReal_mul]
    ring
  have swap : ∀ F : κ → κ → Fin 2 → Fin 2 → ℂ,
      ∑ k, ∑ l, ∑ a, ∑ b, F k l a b = ∑ a, ∑ b, ∑ k, ∑ l, F k l a b := by
    intro F
    calc ∑ k, ∑ l, ∑ a, ∑ b, F k l a b
        = ∑ p : κ × κ, ∑ q : Fin 2 × Fin 2, F p.1 p.2 q.1 q.2 := by
          simp only [Fintype.sum_prod_type]
      _ = ∑ q : Fin 2 × Fin 2, ∑ p : κ × κ, F p.1 p.2 q.1 q.2 := sum_comm
      _ = _ := by simp only [Fintype.sum_prod_type]
  have hL : ∀ a b : Fin 2, chargeSign a * chargeSign b
        * (X.overlap j X.f b a E * X.overlap j (fun k E => 1 - X.f k E) a b E)
      = ∑ k, ∑ l, chargeSign a * chargeSign b
          * ((conj (X.amplitude j b E k) * (X.f k E : ℂ) * X.amplitude j a E k)
            * (conj (X.amplitude j a E l) * ((1 - X.f l E : ℝ) : ℂ)
              * X.amplitude j b E l)) := by
    intro a b
    rw [overlap, overlap, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun k _ => mul_sum _ _ _
  simp only [hL, hR]
  exact (swap fun k l a b => chargeSign a * chargeSign b
    * ((conj (X.amplitude j b E k) * (X.f k E : ℂ) * X.amplitude j a E k)
      * (conj (X.amplitude j a E l) * ((1 - X.f l E : ℝ) : ℂ) * X.amplitude j b E l))).symm

/-- The variance of the charge in terms of Fourier coefficients. -/
private theorem chargeVariance_eq_sum (j : κ) (N : ℕ) :
    X.chargeVariance j N = ∑ a, ∑ b, chargeSign a * chargeSign b
      * ∑ s ∈ range N, ∑ t ∈ range N,
        bandCoeff X.lo_lt_hi (X.overlap j X.f b a) (s - t)
          * bandCoeff X.lo_lt_hi (X.overlap j (fun k E => 1 - X.f k E) a b) (t - s) := by
  rw [chargeVariance, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  simp only [Fintype.sum_prod_type (f := fun β : Fin 2 × Fin N => _)]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  simp only [← Fin.sum_univ_eq_sum_range, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun s _ => ?_
  rw [sub_occupationElement, occupationElement, bandInner_chargeVector, mul_assoc]

/-- **Büttiker's formula**: the variance of the net charge that leaves through the lead `j`,
divided by the time `N τ`, tends to `(1/2π) ∫ ∑_{kl} |A_kl|² f_k (1 - f_l)`. -/
theorem tendsto_chargeVariance_div (j : κ) :
    Tendsto (fun N : ℕ => X.chargeVariance j N / ((N * X.packetTime : ℝ) : ℂ)) atTop
      (𝓝 (((2 * π)⁻¹ * ∫ E in X.lo..X.hi, ∑ k, ∑ l,
        Complex.normSq (X.scatteringMatrixElement j E k l)
          * (X.f k E * (1 - X.f l E)) : ℝ) : ℂ)) := by
  set H : Fin 2 → Fin 2 → ℝ → ℂ := fun a b => X.overlap j X.f b a
  set H' : Fin 2 → Fin 2 → ℝ → ℂ := fun a b => X.overlap j (fun k E => 1 - X.f k E) a b
  have hH : ∀ a b, IsBoundedSymbol (H a b) := fun a b =>
    X.isBoundedSymbol_overlap j X.isBoundedSymbol_f b a
  have hH' : ∀ a b, IsBoundedSymbol (H' a b) := fun a b => by
    refine X.isBoundedSymbol_overlap j (fun k => ?_) a b
    refine ⟨measurable_const.sub (X.measurable_f k), 1, fun E => ?_⟩
    rw [Real.norm_of_nonneg (sub_nonneg.2 (X.f_le_one k E))]
    exact sub_le_self _ (X.f_nonneg k E)
  set K : Fin 2 → Fin 2 → ℕ → ℂ := fun a b N => ∑ s ∈ range N, ∑ t ∈ range N,
    bandCoeff X.lo_lt_hi (H a b) (s - t) * bandCoeff X.lo_lt_hi (H' a b) (t - s) with hK
  have hvar : ∀ N, X.chargeVariance j N
      = ∑ a, ∑ b, chargeSign a * chargeSign b * K a b N := X.chargeVariance_eq_sum j
  have hlim : Tendsto (fun N : ℕ => ∑ a, ∑ b, chargeSign a * chargeSign b * (K a b N / N)) atTop
      (𝓝 (∑ a, ∑ b, chargeSign a * chargeSign b
        * ((X.hi - X.lo)⁻¹ • ∫ E in X.lo..X.hi, H a b E * H' a b E))) :=
    tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
      (tendsto_sum_bandCoeff_div (hH a b) (hH' a b)).const_mul _
  have h := hlim.div_const (X.packetTime : ℂ)
  have hint : ∀ a b, IntervalIntegrable (fun E => chargeSign a * chargeSign b
      * (H a b E * H' a b E)) volume X.lo X.hi := fun a b =>
    (((hH a b).mul (hH' a b)).intervalIntegrable _ _).const_mul _
  have hint' : ∀ a, IntervalIntegrable (fun E => ∑ b, chargeSign a * chargeSign b
      * (H a b E * H' a b E)) volume X.lo X.hi := fun a => by
    simpa only [Finset.sum_fn] using IntervalIntegrable.sum univ fun b _ => hint a b
  have hval : (∑ a, ∑ b, chargeSign a * chargeSign b
        * ((X.hi - X.lo)⁻¹ • ∫ E in X.lo..X.hi, H a b E * H' a b E)) / (X.packetTime : ℂ)
      = (((2 * π)⁻¹ * ∫ E in X.lo..X.hi, ∑ k, ∑ l,
          Complex.normSq (X.scatteringMatrixElement j E k l)
            * (X.f k E * (1 - X.f l E)) : ℝ) : ℂ) := by
    have h1 : (∑ a, ∑ b, chargeSign a * chargeSign b
          * ((X.hi - X.lo)⁻¹ • ∫ E in X.lo..X.hi, H a b E * H' a b E))
        = (X.hi - X.lo)⁻¹ • ∫ E in X.lo..X.hi, ∑ a, ∑ b, chargeSign a * chargeSign b
            * (H a b E * H' a b E) := by
      rw [intervalIntegral.integral_finsetSum fun a _ => hint' a, smul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [intervalIntegral.integral_finsetSum fun b _ => hint a b, smul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [intervalIntegral.integral_const_mul, mul_smul_comm]
    simp only [h1, H, H', X.sum_overlap_mul]
    rw [intervalIntegral.integral_ofReal, Complex.real_smul, ← Complex.ofReal_mul,
      ← Complex.ofReal_div, Complex.ofReal_inj, packetTime]
    have hW : X.hi - X.lo ≠ 0 := (sub_pos.2 X.lo_lt_hi).ne'
    field_simp
  rw [hval] at h
  refine h.congr fun N => ?_
  rw [hvar, Complex.ofReal_mul, Complex.ofReal_natCast, ← div_div]
  simp only [sum_div, mul_div_assoc]

/-- **The noise of a conductor between two leads**, `0` on the left and `1` on the right:
thermal noise of the leads and partition noise `𝒯 (1 - 𝒯) (f_L - f_R)²`. -/
theorem noise_two_leads (X : ScatteringSystem (Fin 2)) (E : ℝ) :
    ∑ k, ∑ l, Complex.normSq (X.scatteringMatrixElement 1 E k l) * (X.f k E * (1 - X.f l E))
      = X.transmission 1 0 E * (X.f 0 E * (1 - X.f 0 E) + X.f 1 E * (1 - X.f 1 E))
        + X.transmission 1 0 E * (1 - X.transmission 1 0 E) * (X.f 0 E - X.f 1 E) ^ 2 := by
  have hA : ∀ k l, X.scatteringMatrixElement 1 E k l
      = conj (X.S E 1 k) * X.S E 1 l - if k = 1 ∧ l = 1 then 1 else 0 := by
    intro k l
    rw [scatteringMatrixElement, Matrix.sub_apply, Matrix.mul_apply, sum_eq_single (1 : Fin 2)]
    · rw [mul_single_apply_same, mul_one, conjTranspose_apply, starRingEnd_apply,
        Matrix.single_apply]
      simp only [eq_comm]
    · intro m _ hm
      rw [mul_single_apply_of_ne _ _ _ _ _ hm, zero_mul]
    · simp
  have h1 : X.transmission 1 1 E = 1 - X.transmission 1 0 E := by
    have h := X.sum_transmission_row 1 E
    rw [Fin.sum_univ_two] at h
    exact eq_sub_of_add_eq' h
  have h00 : Complex.normSq (X.scatteringMatrixElement 1 E 0 0) = X.transmission 1 0 E ^ 2 := by
    rw [hA, ite_eq_right (by simp), sub_zero, map_mul, Complex.normSq_conj, sq, transmission]
  have h01 : Complex.normSq (X.scatteringMatrixElement 1 E 0 1)
      = X.transmission 1 0 E * (1 - X.transmission 1 0 E) := by
    rw [hA, ite_eq_right (by simp), sub_zero, map_mul, Complex.normSq_conj, ← h1, transmission,
      transmission]
  have h10 : Complex.normSq (X.scatteringMatrixElement 1 E 1 0)
      = X.transmission 1 0 E * (1 - X.transmission 1 0 E) := by
    rw [hA, ite_eq_right (by simp), sub_zero, map_mul, Complex.normSq_conj, ← h1, transmission,
      transmission, mul_comm]
  have h11 : Complex.normSq (X.scatteringMatrixElement 1 E 1 1) = X.transmission 1 0 E ^ 2 := by
    have h : X.scatteringMatrixElement 1 E 1 1 = ((-X.transmission 1 0 E : ℝ) : ℂ) := by
      rw [hA, ite_eq_left ⟨rfl, rfl⟩, ← Complex.normSq_eq_conj_mul_self]
      change (X.transmission 1 1 E : ℂ) - 1 = _
      rw [h1, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_neg]
      ring
    rw [h, Complex.normSq_ofReal, neg_mul_neg, sq]
  simp only [Fin.sum_univ_two, h00, h01, h10, h11]
  ring

end PhysicsMath.StatisticalMechanics.QuantumTransport.ScatteringSystem
