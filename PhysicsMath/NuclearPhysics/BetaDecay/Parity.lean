module

public import PhysicsMath.Mathematics.Radius
public import PhysicsMath.NuclearPhysics.BetaDecay.Correlations

/-!
# Parity violation in beta decay

A term `J·v_e` in the rate of a beta decay, the scalar product of the polarization of the nucleus
and the velocity of the electron, changes sign under the reflection of space. Wu and collaborators
found it in the decay of polarized cobalt.

The hadronic current (`g_V`, `g_A`) couples to the left-handed two-spinors of the leptons with the
strength `α` and to their right-handed ones with the strength `β`. A parity conserving interaction
(`C_V' = C_A' = 0` of Lee and Yang) has `α = β`. For a massless antineutrino the two do not
interfere, and the rate is

`2 E_e E_ν ((α² + β²)(N + (g_V² - g_A²) v_e·v_ν)`
`  + (α² - β²)(-2(g_A² + g_V g_A) J·v_e + 2(g_A² - g_V g_A) J·v_ν))`, `N = g_V² + 3g_A²`.

So **for `α = β` the rate does not depend on the polarization**, and it is invariant under the
reflection of the momenta exactly if `α² = β²` or `g_A = 0`. For left-handed leptons only, the
asymmetry `A` of the electrons vanishes only if `g_A = 0` or `g_A = -g_V`, and **the electrons have
the mean helicity `-v`**.

## Physical assumptions
- **Input that describes a model**: the current-current interaction of
  `BetaDecay/Correlations.lean`, with the strengths `α`, `β` of the two chiralities of the leptons.
- The antineutrino has no mass.
- The rate is proportional to the sum of `|amplitude|²` over the final spins and the average over
  the initial ones.

## Main definitions
- `chiralSpinSum`, `helicityProjector`

## Main results
- `chiralSpinSum_eq`: no interference for a massless antineutrino
- `chiralRate_eq`: the rate for physical momenta
- `chiralRate_eq_of_sq_eq`: no dependence on the polarization for a parity conserving interaction
- `forall_chiralRate_reflect_iff`: when the rate is invariant under reflection
- `correlationAsymmetryA_ne_zero_iff`
- `mean_helicity`

## Not covered
As in `BetaDecay/Correlations.lean`; also scalar and tensor couplings, and complex couplings.

## References
- T. D. Lee, C. N. Yang, *Question of Parity Conservation in Weak Interactions*, Phys. Rev.
  **104**, 254 (1956), doi 10.1103/PhysRev.104.254
- C. S. Wu, E. Ambler, R. W. Hayward, D. D. Hoppes, R. P. Hudson, *Experimental Test of Parity
  Conservation in Beta Decay*, Phys. Rev. **105**, 1413 (1957), doi 10.1103/PhysRev.105.1413
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics
open scoped Matrix ComplexConjugate

namespace PhysicsMath.NuclearPhysics

variable (α β gV gA : ℝ)

/-- The sum of `|α M_L + β M_R|²` over the spin states: the electron has the spinors `SeL e_s`,
`SeR e_s` of the two chiralities, the antineutrino `SνL e_t`, `SνR e_t`. -/
noncomputable def chiralSpinSum (SeL SeR SνL SνR Si : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  ∑ s, ∑ t, ∑ f, ∑ r, normSq
    (α * betaAmplitude gV gA (fun i => SeL i s) (fun i => SνL i t) (Pi.single f 1)
        (fun i => Si i r)
      + β * betaAmplitude gV gA (fun i => SeR i s) (fun i => SνR i t) (Pi.single f 1)
        (fun i => Si i r))

/-- The amplitude is linear in the spinor of the antineutrino. -/
private theorem betaAmplitude_eq_sum (u v χf χi : Fin 2 → ℂ) :
    betaAmplitude gV gA u v χf χi = ∑ k, betaAmplitude gV gA u (Pi.single k 1) χf χi * v k := by
  simp only [betaAmplitude, dotProduct, mulVec, Fin.sum_univ_two, Fin.sum_univ_three,
    Pi.single_eq_same, Pi.single_eq_of_ne (zero_ne_one (α := Fin 2)),
    Pi.single_eq_of_ne (one_ne_zero (α := Fin 2))]
  ring

/-- For spinor matrices of the antineutrino with `SνL SνRᴴ = 0` the two amplitudes do not
interfere. -/
private theorem sum_amplitude_mul_conj (u u' χf χi χi' : Fin 2 → ℂ)
    {SνL SνR : Matrix (Fin 2) (Fin 2) ℂ} (h : SνL * SνRᴴ = 0) :
    ∑ t, betaAmplitude gV gA u (fun i => SνL i t) χf χi
      * conj (betaAmplitude gV gA u' (fun i => SνR i t) χf χi') = 0 := by
  have h' : ∀ k l, ∑ t, SνL k t * conj (SνR l t) = 0 := fun k l => by
    have := congrFun (congrFun h k) l
    simpa [Matrix.mul_apply] using this
  set a : Fin 2 → ℂ := fun k => betaAmplitude gV gA u (Pi.single k 1) χf χi with ha
  set b : Fin 2 → ℂ := fun k => betaAmplitude gV gA u' (Pi.single k 1) χf χi' with hb
  have e : ∀ t, betaAmplitude gV gA u (fun i => SνL i t) χf χi
      * conj (betaAmplitude gV gA u' (fun i => SνR i t) χf χi')
        = ∑ k, ∑ l, a k * conj (b l) * (SνL k t * conj (SνR l t)) := by
    intro t
    rw [betaAmplitude_eq_sum gV gA u, betaAmplitude_eq_sum gV gA u', map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, ha, hb]
    ring
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun l _ => ?_
  rw [← Finset.mul_sum, h', mul_zero]

/-- **The two chiralities do not interfere** for a massless antineutrino. -/
theorem chiralSpinSum_eq {SeL SeR SνL SνR Si : Matrix (Fin 2) (Fin 2) ℂ} (h : SνL * SνRᴴ = 0) :
    chiralSpinSum α β gV gA SeL SeR SνL SνR Si
      = α ^ 2 * betaSpinSum gV gA SeL SνL Si + β ^ 2 * betaSpinSum gV gA SeR SνR Si := by
  have key : ∀ s f r, ∑ t, normSq
      (α * betaAmplitude gV gA (fun i => SeL i s) (fun i => SνL i t) (Pi.single f 1)
          (fun i => Si i r)
        + β * betaAmplitude gV gA (fun i => SeR i s) (fun i => SνR i t) (Pi.single f 1)
          (fun i => Si i r))
      = α ^ 2 * ∑ t, normSq (betaAmplitude gV gA (fun i => SeL i s) (fun i => SνL i t)
          (Pi.single f 1) (fun i => Si i r))
        + β ^ 2 * ∑ t, normSq (betaAmplitude gV gA (fun i => SeR i s) (fun i => SνR i t)
          (Pi.single f 1) (fun i => Si i r)) := by
    intro s f r
    have h0 := sum_amplitude_mul_conj gV gA (fun i => SeL i s) (fun i => SeR i s)
      (Pi.single f 1) (fun i => Si i r) (fun i => Si i r) h
    have h1 := congrArg Complex.re h0
    rw [Complex.re_sum, Complex.zero_re] at h1
    simp only [normSq_add, normSq_ofReal, map_mul, Complex.conj_ofReal,
      Finset.sum_add_distrib, ← Finset.mul_sum, sq]
    refine add_eq_left.2 ?_
    have e : ∀ a b : ℂ, ((α : ℂ) * a * ((β : ℂ) * conj b)).re = α * β * (a * conj b).re := by
      intro a b
      rw [← Complex.re_ofReal_mul]
      push_cast
      ring_nf
    simp only [e, ← Finset.mul_sum, h1, mul_zero]
  rw [chiralSpinSum, betaSpinSum, betaSpinSum]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [key, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]

/-- The right-handed and the left-handed spinor matrices of a massless fermion are orthogonal. -/
private theorem leftSpinor_mul_leftSpinor_neg {E : ℝ} {p : Fin 3 → ℝ} (h : E ^ 2 = radiusSq p) :
    leftSpinor E 0 p * (leftSpinor E 0 (-p))ᴴ = 0 := by
  have hct : (leftSpinor E 0 (-p))ᴴ = leftSpinor E 0 (-p) := by
    simp only [leftSpinor, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
      conjTranspose_sigmaDot, Complex.star_def, Complex.conj_ofReal]
  have hsq : (((E + 0 : ℝ) : ℂ) • 1 - sigmaDot p) * (((E + 0 : ℝ) : ℂ) • 1 - sigmaDot (-p))
      = 0 := by
    have h1 : (radiusSq p : ℂ) = (E : ℂ) ^ 2 := by
      rw [← h]
      push_cast
      rfl
    simp only [sigmaDot_neg, sub_neg_eq_add, add_zero, Matrix.sub_mul, Matrix.mul_add,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, sigmaDot_mul_self, h1]
    module
  rw [hct, leftSpinor, leftSpinor, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_zero, smul_zero]

/-- The rate of the decay into an electron of energy `Ee`, mass `me` and momentum `pe` and an
antineutrino of energy `Eν` and momentum `pν`, from a nucleon with polarization `J`. The
right-handed spinors are the left-handed ones of the reflected momentum. -/
noncomputable def chiralRate (Ee me : ℝ) (pe : Fin 3 → ℝ) (Eν : ℝ) (pν J : Fin 3 → ℝ) : ℝ :=
  chiralSpinSum α β gV gA (leftSpinor Ee me pe) (leftSpinor Ee me (-pe)) (leftSpinor Eν 0 pν)
    (leftSpinor Eν 0 (-pν)) (polarizedSpinor J)

variable {Ee me Eν : ℝ} {pe pν J : Fin 3 → ℝ}

/-- **The rate with both chiralities.** -/
theorem chiralRate_eq (hme : 0 ≤ me) (hEe : 0 < Ee) (he : Ee ^ 2 = radiusSq pe + me ^ 2)
    (hEν : 0 < Eν) (hν : Eν ^ 2 = radiusSq pν) (hJ : radiusSq J ≤ 1) :
    chiralRate α β gV gA Ee me pe Eν pν J
      = 2 * Ee * Eν * ((α ^ 2 + β ^ 2) * (gV ^ 2 + 3 * gA ^ 2
          + (gV ^ 2 - gA ^ 2) * ((Ee⁻¹ • pe) ⬝ᵥ (Eν⁻¹ • pν)))
        + (α ^ 2 - β ^ 2) * (-(2 * (gA ^ 2 + gV * gA)) * (J ⬝ᵥ (Ee⁻¹ • pe))
          + 2 * (gA ^ 2 - gV * gA) * (J ⬝ᵥ (Eν⁻¹ • pν)))) := by
  have hneg : ∀ p : Fin 3 → ℝ, radiusSq (-p) = radiusSq p := fun p => by
    simp [radiusSq]
  rw [chiralRate, chiralSpinSum_eq α β gV gA (leftSpinor_mul_leftSpinor_neg hν),
    betaSpinSum_leftSpinor gV gA hme hEe he hEν hν hJ,
    betaSpinSum_leftSpinor gV gA hme hEe (by rwa [hneg]) hEν (by rwa [hneg]) hJ]
  simp only [smul_neg, dotProduct_neg, neg_dotProduct, neg_neg]
  ring

/-- **A parity conserving interaction** (`α² = β²`) gives a rate that does not depend on the
polarization of the nucleus. -/
theorem chiralRate_eq_of_sq_eq (h : α ^ 2 = β ^ 2) (hme : 0 ≤ me) (hEe : 0 < Ee)
    (he : Ee ^ 2 = radiusSq pe + me ^ 2) (hEν : 0 < Eν) (hν : Eν ^ 2 = radiusSq pν)
    (hJ : radiusSq J ≤ 1) :
    chiralRate α β gV gA Ee me pe Eν pν J = chiralRate α β gV gA Ee me pe Eν pν 0 := by
  rw [chiralRate_eq α β gV gA hme hEe he hEν hν hJ,
    chiralRate_eq α β gV gA hme hEe he hEν hν (by simp [radiusSq]), h]
  simp

/-- **Parity**: the rate is invariant under the reflection of the momenta (the polarization is an
axial vector and stays) for all momenta and polarizations exactly if `α² = β²` or `g_A = 0`. -/
theorem forall_chiralRate_reflect_iff (me : ℝ) (hme : 0 ≤ me) :
    (∀ (Ee Eν : ℝ) (pe pν J : Fin 3 → ℝ), 0 < Ee → Ee ^ 2 = radiusSq pe + me ^ 2 → 0 < Eν →
      Eν ^ 2 = radiusSq pν → radiusSq J ≤ 1 →
        chiralRate α β gV gA Ee me (-pe) Eν (-pν) J = chiralRate α β gV gA Ee me pe Eν pν J)
      ↔ α ^ 2 = β ^ 2 ∨ gA = 0 := by
  have hneg : ∀ p : Fin 3 → ℝ, radiusSq (-p) = radiusSq p := fun p => by
    simp [radiusSq]
  -- the difference of the two rates
  have diff : ∀ (Ee Eν : ℝ) (pe pν J : Fin 3 → ℝ), 0 < Ee → Ee ^ 2 = radiusSq pe + me ^ 2 →
      0 < Eν → Eν ^ 2 = radiusSq pν → radiusSq J ≤ 1 →
        chiralRate α β gV gA Ee me pe Eν pν J - chiralRate α β gV gA Ee me (-pe) Eν (-pν) J
          = 4 * Ee * Eν * ((α ^ 2 - β ^ 2) * (-(2 * (gA ^ 2 + gV * gA)) * (J ⬝ᵥ (Ee⁻¹ • pe))
            + 2 * (gA ^ 2 - gV * gA) * (J ⬝ᵥ (Eν⁻¹ • pν)))) := by
    intro Ee Eν pe pν J hEe he hEν hν hJ
    rw [chiralRate_eq α β gV gA hme hEe he hEν hν hJ,
      chiralRate_eq α β gV gA hme hEe (by rwa [hneg]) hEν (by rwa [hneg]) hJ]
    simp only [smul_neg, dotProduct_neg, neg_dotProduct, neg_neg]
    ring
  constructor
  · intro h
    refine or_iff_not_imp_left.2 fun hαβ => ?_
    -- an electron with momentum along `J`, an antineutrino with momentum across `J`, and back
    set pz : Fin 3 → ℝ := Pi.single 2 1 with hpz
    set px : Fin 3 → ℝ := Pi.single 0 1 with hpx
    have rz : radiusSq pz = 1 := by simp [radiusSq, hpz, Fin.sum_univ_three]
    have rx : radiusSq px = 1 := by simp [radiusSq, hpx, Fin.sum_univ_three]
    have hE : 0 < √(1 + me ^ 2) := by positivity
    have hE2 : √(1 + me ^ 2) ^ 2 = 1 + me ^ 2 := Real.sq_sqrt (by positivity)
    have key : ∀ pe pν : Fin 3 → ℝ, radiusSq pe = 1 → radiusSq pν = 1 →
        -(2 * (gA ^ 2 + gV * gA)) * (pz ⬝ᵥ ((√(1 + me ^ 2))⁻¹ • pe))
          + 2 * (gA ^ 2 - gV * gA) * (pz ⬝ᵥ ((1 : ℝ)⁻¹ • pν)) = 0 := by
      intro pe pν h1 h2
      have h3 := diff (√(1 + me ^ 2)) 1 pe pν pz hE (by rw [hE2, h1]) one_pos (by rw [h2, one_pow])
        rz.le
      rw [h _ _ pe pν pz hE (by rw [hE2, h1]) one_pos (by rw [h2, one_pow]) rz.le,
        sub_self] at h3
      have h4 : (4 : ℝ) * √(1 + me ^ 2) * 1 ≠ 0 := by positivity
      exact (mul_eq_zero.1 ((mul_eq_zero.1 h3.symm).resolve_left h4)).resolve_left
        (sub_ne_zero.2 hαβ)
    have h1 := key pz px rz rx
    have h2 := key px pz rx rz
    have d1 : pz ⬝ᵥ pz = 1 := by simp [hpz]
    have d2 : pz ⬝ᵥ px = 0 := by simp [hpz, hpx]
    simp only [dotProduct_smul, d1, d2, smul_eq_mul, mul_zero, mul_one, add_zero, zero_add,
      inv_one] at h1 h2
    have e1 : gA ^ 2 + gV * gA = 0 := by
      have := (mul_eq_zero.1 h1).resolve_right (inv_ne_zero hE.ne')
      linarith
    have e2 : gA ^ 2 - gV * gA = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.1 (show gA ^ 2 = 0 by linarith)
  · intro h Ee Eν pe pν J hEe he hEν hν hJ
    refine (sub_eq_zero.1 ?_).symm
    rw [diff Ee Eν pe pν J hEe he hEν hν hJ]
    rcases h with h | h
    · rw [h, sub_self, zero_mul, mul_zero]
    · rw [h]
      ring

/-- **The asymmetry of the electrons** of left-handed leptons vanishes only if `g_A = 0` or
`g_A = -g_V`. -/
theorem correlationAsymmetryA_ne_zero_iff :
    correlationAsymmetryA gV gA ≠ 0 ↔ gA ≠ 0 ∧ gA ≠ -gV := by
  have e : -(2 * (gA ^ 2 + gV * gA)) = -2 * (gA * (gA + gV)) := by ring
  rw [correlationAsymmetryA, e, div_ne_zero_iff, mul_ne_zero_iff, mul_ne_zero_iff]
  constructor
  · rintro ⟨⟨-, h1, h2⟩, -⟩
    exact ⟨h1, fun h => h2 (by rw [h]; ring)⟩
  · rintro ⟨h1, h2⟩
    have h3 : gA + gV ≠ 0 := fun h => h2 (eq_neg_of_add_eq_zero_left h)
    have : 0 < gV ^ 2 + 3 * gA ^ 2 :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos three_pos (pow_two_pos_of_ne_zero h1))
    exact ⟨⟨neg_ne_zero.2 two_ne_zero, h1, h3⟩, this.ne'⟩

/-! ### The helicity of the electrons -/

/-- The projector `(1 + h σ·n)/2` on the spin states with the helicity `h = ±1` along the unit
vector `n`. -/
noncomputable def helicityProjector (h : ℝ) (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (2 : ℂ)⁻¹ • (1 + (h : ℂ) • sigmaDot n)

/-- The density matrix of left-handed electrons with a given helicity. -/
private theorem leftSpinor_mul_helicityProjector {h : ℝ} (hh : h ^ 2 = 1) (hme : 0 ≤ me)
    (hEe : 0 < Ee) (he : Ee ^ 2 = radiusSq pe + me ^ 2) (hp : pe ≠ 0) :
    (leftSpinor Ee me pe * helicityProjector h ((radius pe)⁻¹ • pe))
        * (leftSpinor Ee me pe * helicityProjector h ((radius pe)⁻¹ • pe))ᴴ
      = ((Ee * (1 - h * (radius pe / Ee)) / 2 : ℝ) : ℂ)
        • (1 - sigmaDot (-(h • (radius pe)⁻¹ • pe))) := by
  set r := radius pe with hr
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (radius_pos hp).ne'
  set n := r⁻¹ • pe with hn
  have hrad : radiusSq pe = r ^ 2 := (radius_sq pe).symm
  have hS : sigmaDot pe = (r : ℂ) • sigmaDot n := by
    rw [hn, sigmaDot_smul, smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ hr0, one_smul]
  have hn2 : sigmaDot n * sigmaDot n = 1 := by
    have e : radiusSq pe • (r⁻¹ ^ 2) = 1 := by
      rw [hrad, smul_eq_mul, inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 (radius_pos hp).ne')]
    rw [sigmaDot_mul_self]
    have : radiusSq n = 1 := by
      rw [← e, hn, smul_eq_mul]
      simp only [radiusSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      ring
    rw [this, Complex.ofReal_one, one_smul]
  clear_value n
  have hPct : (helicityProjector h n)ᴴ = helicityProjector h n := by
    rw [helicityProjector, conjTranspose_smul, conjTranspose_add, conjTranspose_one,
      conjTranspose_smul, conjTranspose_sigmaDot]
    simp
  have hh' : (h : ℂ) ^ 2 = 1 := by exact_mod_cast hh
  have hPP : helicityProjector h n * helicityProjector h n = helicityProjector h n := by
    rw [helicityProjector, smul_mul_smul_comm, add_mul, mul_add, mul_add, one_mul, one_mul,
      mul_one, smul_mul_smul_comm, hn2, ← sq (h : ℂ), hh', one_smul]
    module
  have hDP : ((Ee : ℂ) • 1 - sigmaDot pe) * helicityProjector h n
      = ((Ee - h * r : ℝ) : ℂ) • helicityProjector h n := by
    have e : sigmaDot n * helicityProjector h n = (h : ℂ) • helicityProjector h n := by
      rw [helicityProjector, mul_smul_comm, mul_add, mul_one, mul_smul_comm, hn2,
        smul_comm (h : ℂ) (2 : ℂ)⁻¹, smul_add (h : ℂ), smul_smul (h : ℂ), ← sq (h : ℂ), hh',
        one_smul, add_comm]
    rw [hS, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul, e, smul_smul,
      ← sub_smul]
    push_cast
    rw [mul_comm (r : ℂ)]
  have hcomm : Commute (leftSpinor Ee me pe) (helicityProjector h n) := by
    have hc : Commute (sigmaDot pe) (sigmaDot n) := by
      rw [hS]
      exact (Commute.refl _).smul_left _
    exact (((Commute.one_left _).smul_left _).sub_left
      (((Commute.one_right _).add_right (hc.smul_right _)).smul_right _)).smul_left _
  have key : (leftSpinor Ee me pe * helicityProjector h n)
      * (leftSpinor Ee me pe * helicityProjector h n)ᴴ
        = ((Ee : ℂ) • 1 - sigmaDot pe) * helicityProjector h n := by
    rw [conjTranspose_mul, hPct, Matrix.mul_assoc, ← Matrix.mul_assoc (helicityProjector h n),
      hPP]
    have hct : (leftSpinor Ee me pe)ᴴ = leftSpinor Ee me pe := by
      simp only [leftSpinor, conjTranspose_smul, conjTranspose_sub, conjTranspose_one,
        conjTranspose_sigmaDot, Complex.star_def, Complex.conj_ofReal]
    rw [hct, ← hcomm.eq, ← Matrix.mul_assoc]
    conv_lhs => arg 1; arg 2; rw [← hct]
    rw [leftSpinor_mul_conjTranspose he (by linarith)]
  rw [key, hDP, helicityProjector, smul_smul, sigmaDot_neg, sigmaDot_smul, sub_neg_eq_add]
  congr 1
  have : (Ee : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hEe.ne'
  push_cast
  field_simp

/-- **The electrons of beta decay have the mean helicity `-v`** (left-handed leptons): with
unpolarized nuclei, the rates `R(h)` into the helicity `h = ±1`, summed over the two directions
`±pν` of the antineutrino, satisfy `(R(1) - R(-1))/(R(1) + R(-1)) = -|pe|/Ee`. -/
theorem mean_helicity (hN : gV ^ 2 + 3 * gA ^ 2 ≠ 0) (hme : 0 ≤ me) (hEe : 0 < Ee)
    (he : Ee ^ 2 = radiusSq pe + me ^ 2) (hp : pe ≠ 0) (hEν : 0 < Eν)
    (hν : Eν ^ 2 = radiusSq pν) :
    let R : ℝ → ℝ := fun h =>
      betaSpinSum gV gA (leftSpinor Ee me pe * helicityProjector h ((radius pe)⁻¹ • pe))
          (leftSpinor Eν 0 pν) (polarizedSpinor 0)
        + betaSpinSum gV gA (leftSpinor Ee me pe * helicityProjector h ((radius pe)⁻¹ • pe))
          (leftSpinor Eν 0 (-pν)) (polarizedSpinor 0)
    (R 1 - R (-1)) / (R 1 + R (-1)) = -(radius pe / Ee) := by
  have hν' : ∀ q : Fin 3 → ℝ, Eν ^ 2 = radiusSq q →
      leftSpinor Eν 0 q * (leftSpinor Eν 0 q)ᴴ = (Eν : ℂ) • (1 - sigmaDot (Eν⁻¹ • q)) := by
    intro q hq
    have h0 : (Eν : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hEν.ne'
    rw [leftSpinor_mul_conjTranspose (by rw [hq]; ring) (by linarith), smul_sub, sigmaDot_smul,
      smul_smul, Complex.ofReal_inv, mul_inv_cancel₀ h0, one_smul]
  have hJ := polarizedSpinor_mul_conjTranspose (J := 0) (by simp [radiusSq])
  have hR : ∀ h : ℝ, h ^ 2 = 1 →
      betaSpinSum gV gA (leftSpinor Ee me pe * helicityProjector h ((radius pe)⁻¹ • pe))
          (leftSpinor Eν 0 pν) (polarizedSpinor 0)
        + betaSpinSum gV gA (leftSpinor Ee me pe * helicityProjector h ((radius pe)⁻¹ • pe))
          (leftSpinor Eν 0 (-pν)) (polarizedSpinor 0)
        = (1 - h * (radius pe / Ee)) * (2 * Ee * Eν * (gV ^ 2 + 3 * gA ^ 2)) := by
    intro h hh
    have he' := leftSpinor_mul_helicityProjector hh hme hEe he hp
    have hν2 : Eν ^ 2 = radiusSq (-pν) := by simpa [radiusSq] using hν
    rw [betaSpinSum_eq gV gA he' (hν' pν hν) hJ, betaSpinSum_eq gV gA he' (hν' _ hν2) hJ]
    simp only [smul_neg, dotProduct_neg, zero_dotProduct]
    ring
  have hC : 2 * Ee * Eν * (gV ^ 2 + 3 * gA ^ 2) ≠ 0 :=
    mul_ne_zero (mul_pos (mul_pos two_pos hEe) hEν).ne' hN
  simp only
  rw [hR 1 (one_pow 2), hR (-1) neg_one_sq, ← sub_mul, ← add_mul, mul_div_mul_right _ _ hC]
  ring

end PhysicsMath.NuclearPhysics
