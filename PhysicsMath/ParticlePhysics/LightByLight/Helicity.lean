module

public import Mathlib.Analysis.Complex.Norm
public import PhysicsMath.ParticlePhysics.LightByLight.Amplitude

/-!
# Scattering of light by light: the amplitudes of all helicities

A circular photon has `k × ε = -iλω ε` with the helicity `λ = ±1` of the photon counted as
incoming (an outgoing photon of helicity `h` has `λ = -h`). Its field is self-dual, `B = -iλE`.
Hence, with all photons incoming (`+` for `λ = 1`):

* `M(+++-) = 0`;
* `M(++--) = 8(c₁ + c₂) S₁₂S₃₄`, of modulus `(|c₁ + c₂|/2) s²`;
* `M(++++)` has the modulus `(|c₁ - c₂|/2)(s² + t² + u²)`.

The sum of the helicities is conserved exactly if `c₁ = c₂`, the condition for the absence of
birefringence (`NonlinearVacuum/Birefringence.lean` and `BornInfeld.lean`). The sum of `|M|²` over
all helicities is `((3c₁² - 2c₁c₂ + 3c₂²)/2)(s⁴ + t⁴ + u⁴)`.

## Physical assumptions
Those of `Amplitude.lean`: the Lagrangian of fourth order and the amplitude of first order are
inputs.

## Main definitions
- `IsCircularPhoton`, `IsSelfDual`, `cmAmplitude`, `IsCMPolarization`, `helicitySign`

## Main results
- `amplitude_one_odd`, `amplitude_two_two`, `norm_amplitude_two_two_of_conservation`
- `norm_cmAmplitude_equal`: the modulus of `M(++++)`
- `helicity_conserved_iff`: **the sum of the helicities is conserved exactly if `c₁ = c₂`**
- `sum_normSq_cmAmplitude`, `sum_normSq_cmAmplitude_mandelstam`: **the sum over all helicities**
- `sum_normSq_cmAmplitude_linear`: the sum over linear polarizations is the same

## Not covered
The amplitude `M(++++)` is computed in the centre of momentum frame only; the other frames follow
by Lorentz invariance, which is not proven here. The sum over the helicities is also computed for
outgoing photons of an energy `r` that differs from the incoming energy `ω`, as the golden rule
needs. The amplitude of one loop at energies comparable to `m` or above is not covered.

## References
- H. Euler, B. Kockel, *Über die Streuung von Licht an Licht nach der Diracschen Theorie*,
  Naturwissenschaften **23**, 246 (1935)
- R. Karplus, M. Neuman, *The scattering of light by light*, Phys. Rev. **83**, 776 (1951)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.LightByLight

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.Electromagnetism.Electrostatics
open scoped ComplexConjugate

/-- **A circular photon** of energy `ω ≠ 0` (negative for an outgoing photon), momentum `k` and
helicity `lam` as an incoming photon: `ε` is a circular unit vector about `k/ω`, so that
`|k| = |ω|`. -/
structure IsCircularPhoton (ω : ℝ) (k : Space) (lam : ℝ) (ε : Fin 3 → ℂ) : Prop where
  /-- The energy does not vanish. -/
  energy_ne : ω ≠ 0
  /-- `(k/ω) × ε = -iλε` and `ε†ε = 1`. -/
  vec : IsCircularVec (ω⁻¹ • k) lam ε

/-- A field with `B = -iλE`. -/
def IsSelfDual (lam : ℝ) (F : FieldPair) : Prop := F.2 = -(I * lam) • F.1

variable {c₁ c₂ ω ω' r lam mu : ℝ} {k k' n m : Space} {ε ε' : Fin 3 → ℂ}
  {F G F₁ F₂ F₃ F₄ : FieldPair}

private theorem ofRealVec_smul (a : ℝ) (x : Space) : ofRealVec (a • x) = (a : ℂ) • ofRealVec x := by
  funext i
  simp [ofRealVec]

namespace IsCircularPhoton

private theorem momentum_eq (h : IsCircularPhoton ω k lam ε) : k = ω • (ω⁻¹ • k) := by
  rw [smul_smul, mul_inv_cancel₀ h.energy_ne, one_smul]

/-- `k × ε = -iλω ε`. -/
theorem cross_eq (h : IsCircularPhoton ω k lam ε) :
    ofRealVec k ⨯₃ ε = -(I * lam * ω) • ε := by
  conv_lhs => rw [h.momentum_eq]
  rw [ofRealVec_smul, map_smul, LinearMap.smul_apply, h.vec.cross_eq, smul_smul]
  congr 1
  ring

/-- A photon is on the mass shell: `|k|² = ω²`. -/
theorem momentum_sq (h : IsCircularPhoton ω k lam ε) : k ⬝ᵥ k = ω ^ 2 := by
  conv_lhs => rw [h.momentum_eq]
  rw [smul_dotProduct, dotProduct_smul, h.vec.unit_dir, smul_eq_mul, smul_eq_mul, mul_one, sq]

/-- The polarization is transverse. -/
theorem transverse (h : IsCircularPhoton ω k lam ε) : ofRealVec k ⬝ᵥ ε = 0 := by
  rw [h.momentum_eq, ofRealVec_smul, smul_dotProduct, h.vec.dir_dotProduct, smul_zero]

/-- **The field of a circular photon is self-dual**. -/
theorem isSelfDual (h : IsCircularPhoton ω k lam ε) : IsSelfDual lam (photonField ω k ε) := by
  rw [IsSelfDual, photonField, h.cross_eq]
  simp only [smul_smul]
  congr 1
  ring

end IsCircularPhoton

/-! ### Self-dual fields -/

/-- `S = (1 + λμ) E·E'/2` for self-dual fields. -/
theorem IsSelfDual.pairingS_eq (hF : IsSelfDual lam F) (hG : IsSelfDual mu G) :
    pairingS F G = (1 + lam * mu) / 2 * (F.1 ⬝ᵥ G.1) := by
  rw [pairingS, hF, hG, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linear_combination (-(lam : ℂ) * mu * (F.1 ⬝ᵥ G.1) / 2) * I_sq

/-- `P = -i(λ + μ) E·E'/2` for self-dual fields. -/
theorem IsSelfDual.pairingP_eq (hF : IsSelfDual lam F) (hG : IsSelfDual mu G) :
    pairingP F G = -(I * (lam + mu)) / 2 * (F.1 ⬝ᵥ G.1) := by
  rw [pairingP, hF, hG, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

private theorem sq_cast (h : lam ^ 2 = 1) : (lam : ℂ) ^ 2 = 1 := by exact_mod_cast h

/-- Photons of opposite helicity (as incoming photons) have vanishing invariants. -/
theorem IsSelfDual.pairing_opposite (h : lam ^ 2 = 1) (hF : IsSelfDual lam F)
    (hG : IsSelfDual (-lam) G) : pairingS F G = 0 ∧ pairingP F G = 0 := by
  have h' := sq_cast h
  rw [hF.pairingS_eq hG, hF.pairingP_eq hG, ofReal_neg]
  exact ⟨by linear_combination (-(F.1 ⬝ᵥ G.1) / 2) * h', by ring⟩

/-- For photons of equal helicity `P = -iλS`. -/
theorem IsSelfDual.pairingP_eq_pairingS (h : lam ^ 2 = 1) (hF : IsSelfDual lam F)
    (hG : IsSelfDual lam G) : pairingP F G = -(I * lam) * pairingS F G := by
  have h' := sq_cast h
  rw [hF.pairingS_eq hG, hF.pairingP_eq hG]
  linear_combination (I * lam * (F.1 ⬝ᵥ G.1) / 2) * h'

/-- **`M(+++-) = 0`**: an odd number of one helicity. -/
theorem amplitude_one_odd (h : lam ^ 2 = 1) (h₁ : IsSelfDual lam F₁) (h₂ : IsSelfDual lam F₂)
    (h₃ : IsSelfDual lam F₃) (h₄ : IsSelfDual (-lam) F₄) :
    fourPhotonAmplitude c₁ c₂ F₁ F₂ F₃ F₄ = 0 := by
  have a := h₁.pairing_opposite h h₄
  have b := h₂.pairing_opposite h h₄
  have c := h₃.pairing_opposite h h₄
  simp only [fourPhotonAmplitude, a.1, a.2, b.1, b.2, c.1, c.2, mul_zero, zero_mul, add_zero]

/-- **`M(++--) = 8(c₁ + c₂) S₁₂S₃₄`**. -/
theorem amplitude_two_two (h : lam ^ 2 = 1) (h₁ : IsSelfDual lam F₁) (h₂ : IsSelfDual lam F₂)
    (h₃ : IsSelfDual (-lam) F₃) (h₄ : IsSelfDual (-lam) F₄) :
    fourPhotonAmplitude c₁ c₂ F₁ F₂ F₃ F₄
      = 8 * (c₁ + c₂) * (pairingS F₁ F₂ * pairingS F₃ F₄) := by
  have h' : (-lam) ^ 2 = 1 := by rwa [neg_sq]
  have hc := sq_cast h
  have a := h₁.pairing_opposite h h₃
  have b := h₁.pairing_opposite h h₄
  have c := h₂.pairing_opposite h h₃
  have d := h₂.pairing_opposite h h₄
  rw [fourPhotonAmplitude, a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2,
    h₁.pairingP_eq_pairingS h h₂, h₃.pairingP_eq_pairingS h' h₄, ofReal_neg]
  linear_combination (8 * (c₂ : ℂ) * pairingS F₁ F₂ * pairingS F₃ F₄)
    * (-(lam : ℂ) ^ 2 * I_sq + hc)

/-- **`M(++++) = 8(c₁ - c₂)(S₁₂S₃₄ + S₁₃S₂₄ + S₁₄S₂₃)`**. -/
theorem amplitude_equal (h : lam ^ 2 = 1) (h₁ : IsSelfDual lam F₁) (h₂ : IsSelfDual lam F₂)
    (h₃ : IsSelfDual lam F₃) (h₄ : IsSelfDual lam F₄) :
    fourPhotonAmplitude c₁ c₂ F₁ F₂ F₃ F₄
      = 8 * (c₁ - c₂) * (pairingS F₁ F₂ * pairingS F₃ F₄ + pairingS F₁ F₃ * pairingS F₂ F₄
        + pairingS F₁ F₄ * pairingS F₂ F₃) := by
  have hc := sq_cast h
  have e : (I * (lam : ℂ)) ^ 2 = -1 := by linear_combination (lam : ℂ) ^ 2 * I_sq - hc
  rw [fourPhotonAmplitude, h₁.pairingP_eq_pairingS h h₂, h₃.pairingP_eq_pairingS h h₄,
    h₁.pairingP_eq_pairingS h h₃, h₂.pairingP_eq_pairingS h h₄,
    h₁.pairingP_eq_pairingS h h₄, h₂.pairingP_eq_pairingS h h₃]
  linear_combination (8 * (c₂ : ℂ) * (pairingS F₁ F₂ * pairingS F₃ F₄
    + pairingS F₁ F₃ * pairingS F₂ F₄ + pairingS F₁ F₄ * pairingS F₂ F₃)) * e

/-- The product of two unit vectors lies between `-1` and `1`. -/
private theorem abs_dot_le (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) : -1 ≤ n ⬝ᵥ m ∧ n ⬝ᵥ m ≤ 1 := by
  have h0 : ∀ v : Space, 0 ≤ v ⬝ᵥ v := fun v => Finset.sum_nonneg fun j _ => mul_self_nonneg (v j)
  have h1 := h0 (n - m)
  have h2 := h0 (n + m)
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add, hn, hm,
    dotProduct_comm m n] at h1 h2
  exact ⟨by linarith, by linarith⟩

/-- **`|S_ij| = s_ij/4`**: for two circular photons of the same helicity,
`|S| = |ωω' - k·k'|/2`, where `s = (k + k')² = 2(ωω' - k·k')`. -/
theorem norm_pairingS (h : IsCircularPhoton ω k lam ε) (h' : IsCircularPhoton ω' k' lam ε') :
    ‖pairingS (photonField ω k ε) (photonField ω' k' ε')‖ = |ω * ω' - k ⬝ᵥ k'| / 2 := by
  have hl := h.vec.sign_sq
  have hd : ‖ε ⬝ᵥ ε'‖ = (1 - (ω⁻¹ • k) ⬝ᵥ (ω'⁻¹ • k')) / 2 := by
    have h1 := h.vec.normSq_dotProduct h'.vec
    rw [← sq lam, hl, one_mul, ← Complex.sq_norm] at h1
    refine (sq_eq_sq₀ (norm_nonneg _) (div_nonneg ?_ zero_le_two)).1 h1
    have := (abs_dot_le h.vec.unit_dir h'.vec.unit_dir).2
    linarith
  have e : (1 + (lam : ℂ) * lam) / 2 = 1 := by
    rw [← sq, sq_cast hl]
    norm_num
  have h1 : (photonField ω k ε).1 = (I * ω) • ε := rfl
  have h2 : (photonField ω' k' ε').1 = (I * ω') • ε' := rfl
  rw [h.isSelfDual.pairingS_eq h'.isSelfDual, e, one_mul, h1, h2, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_I,
    one_mul, one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    hd]
  have e2 : ω * ω' - k ⬝ᵥ k' = (ω * ω') * (1 - (ω⁻¹ • k) ⬝ᵥ (ω'⁻¹ • k')) := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have := h.energy_ne
    have := h'.energy_ne
    field_simp
  have h3 : 0 ≤ 1 - (ω⁻¹ • k) ⬝ᵥ (ω'⁻¹ • k') :=
    sub_nonneg.2 (abs_dot_le h.vec.unit_dir h'.vec.unit_dir).2
  rw [e2, abs_mul, abs_mul, abs_of_nonneg h3]
  ring

/-- **The modulus of `M(++--)`** in every frame, without conservation of momentum. -/
theorem norm_amplitude_two_two {ω₁ ω₂ ω₃ ω₄ : ℝ} {k₁ k₂ k₃ k₄ : Space}
    {ε₁ ε₂ ε₃ ε₄ : Fin 3 → ℂ} (h₁ : IsCircularPhoton ω₁ k₁ lam ε₁)
    (h₂ : IsCircularPhoton ω₂ k₂ lam ε₂) (h₃ : IsCircularPhoton ω₃ k₃ (-lam) ε₃)
    (h₄ : IsCircularPhoton ω₄ k₄ (-lam) ε₄) :
    ‖fourPhotonAmplitude c₁ c₂ (photonField ω₁ k₁ ε₁) (photonField ω₂ k₂ ε₂)
        (photonField ω₃ k₃ ε₃) (photonField ω₄ k₄ ε₄)‖
      = 2 * |c₁ + c₂| * |ω₁ * ω₂ - k₁ ⬝ᵥ k₂| * |ω₃ * ω₄ - k₃ ⬝ᵥ k₄| := by
  rw [amplitude_two_two h₁.vec.sign_sq h₁.isSelfDual h₂.isSelfDual h₃.isSelfDual h₄.isSelfDual,
    norm_mul, norm_mul, norm_mul, norm_pairingS h₁ h₂, norm_pairingS h₃ h₄, ← ofReal_add,
    Complex.norm_real, Real.norm_eq_abs, RCLike.norm_ofNat]
  ring

/-- **`|M(++--)| = (|c₁ + c₂|/2) s²`** if energy and momentum are conserved,
`s = (k₁ + k₂)²`. -/
theorem norm_amplitude_two_two_of_conservation {ω₁ ω₂ ω₃ ω₄ s : ℝ} {k₁ k₂ k₃ k₄ : Space}
    {ε₁ ε₂ ε₃ ε₄ : Fin 3 → ℂ} (h₁ : IsCircularPhoton ω₁ k₁ lam ε₁)
    (h₂ : IsCircularPhoton ω₂ k₂ lam ε₂) (h₃ : IsCircularPhoton ω₃ k₃ (-lam) ε₃)
    (h₄ : IsCircularPhoton ω₄ k₄ (-lam) ε₄) (hω : ω₁ + ω₂ + ω₃ + ω₄ = 0)
    (hk : k₁ + k₂ + k₃ + k₄ = 0) (hs : s = (ω₁ + ω₂) ^ 2 - (k₁ + k₂) ⬝ᵥ (k₁ + k₂)) :
    ‖fourPhotonAmplitude c₁ c₂ (photonField ω₁ k₁ ε₁) (photonField ω₂ k₂ ε₂)
        (photonField ω₃ k₃ ε₃) (photonField ω₄ k₄ ε₄)‖
      = |c₁ + c₂| / 2 * s ^ 2 := by
  have e : ∀ {a b : ℝ} {p q : Space}, p ⬝ᵥ p = a ^ 2 → q ⬝ᵥ q = b ^ 2 →
      (a + b) ^ 2 - (p + q) ⬝ᵥ (p + q) = 2 * (a * b - p ⬝ᵥ q) := by
    intro a b p q hp hq
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hp, hq, dotProduct_comm q p]
    ring
  have h12 : s = 2 * (ω₁ * ω₂ - k₁ ⬝ᵥ k₂) := hs.trans (e h₁.momentum_sq h₂.momentum_sq)
  have h34 : s = 2 * (ω₃ * ω₄ - k₃ ⬝ᵥ k₄) := by
    have hk' : k₃ + k₄ = -(k₁ + k₂) := by
      rw [eq_neg_iff_add_eq_zero, ← hk]
      abel
    have hω' : ω₃ + ω₄ = -(ω₁ + ω₂) := by linear_combination hω
    rw [← e h₃.momentum_sq h₄.momentum_sq, hk', hω', neg_sq, neg_dotProduct, dotProduct_neg,
      neg_neg, hs]
  have a12 : |ω₁ * ω₂ - k₁ ⬝ᵥ k₂| = |s| / 2 := by
    rw [h12, abs_mul, abs_two]
    ring
  have a34 : |ω₃ * ω₄ - k₃ ⬝ᵥ k₄| = |s| / 2 := by
    rw [h34, abs_mul, abs_two]
    ring
  rw [norm_amplitude_two_two h₁ h₂ h₃ h₄, a12, a34, ← sq_abs s]
  ring

/-! ### The centre of momentum frame -/

/-- The energies of the four photons, counted as incoming: two of energy `ω` that collide and two
of energy `r` that come out. -/
def cmEnergy (ω r : ℝ) : Fin 4 → ℝ := ![ω, ω, -r, -r]

/-- Their momenta: `±ωn` and `±rm`. -/
def cmMomentum (ω r : ℝ) (n m : Space) : Fin 4 → Space := ![ω • n, -(ω • n), -(r • m), r • m]

/-- The amplitude in the centre of momentum frame for the four polarizations. -/
noncomputable def cmAmplitude (c₁ c₂ ω r : ℝ) (n m : Space) (ε₁ ε₂ ε₃ ε₄ : Fin 3 → ℂ) : ℂ :=
  fourPhotonAmplitude c₁ c₂ (photonField ω (ω • n) ε₁) (photonField ω (-(ω • n)) ε₂)
    (photonField (-r) (-(r • m)) ε₃) (photonField (-r) (r • m) ε₄)

/-- `1` and `-1`. -/
def helicitySign : Fin 2 → ℝ := ![1, -1]

theorem helicitySign_sq (a : Fin 2) : helicitySign a ^ 2 = 1 := by
  fin_cases a <;> simp [helicitySign]

/-- Circular polarizations of both helicities for all four photons of the centre of momentum
frame: `ε i a` belongs to the photon `i` and the helicity `helicitySign a`. -/
def IsCMPolarization (ω r : ℝ) (n m : Space) (ε : Fin 4 → Fin 2 → Fin 3 → ℂ) : Prop :=
  ∀ i a, IsCircularPhoton (cmEnergy ω r i) (cmMomentum ω r n m i) (helicitySign a) (ε i a)

/-- A circular photon whose momentum is `ωn`. -/
theorem IsCircularPhoton.of_dir (hω : ω ≠ 0) (h : IsCircularVec n lam ε) :
    IsCircularPhoton ω (ω • n) lam ε :=
  ⟨hω, by rwa [smul_smul, inv_mul_cancel₀ hω, one_smul]⟩

/-- **Polarizations exist** for unit vectors `n`, `m` and energies that do not vanish. -/
theorem exists_isCMPolarization (hω : ω ≠ 0) (hr : r ≠ 0) (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    ∃ ε, IsCMPolarization ω r n m ε := by
  have h : ∀ (i : Fin 4) (a : Fin 2), ∃ ε,
      IsCircularPhoton (cmEnergy ω r i) (cmMomentum ω r n m i) (helicitySign a) ε := by
    have key : ∀ (e : ℝ) (d : Space) (a : Fin 2), e ≠ 0 → d ⬝ᵥ d = 1 →
        ∃ ε, IsCircularPhoton e (e • d) (helicitySign a) ε := fun e d a he hd => by
      obtain ⟨ε, h⟩ := exists_isCircularVec hd (helicitySign_sq a)
      exact ⟨ε, .of_dir he h⟩
    have hnn : (-n) ⬝ᵥ (-n) = 1 := by rwa [neg_dotProduct_neg]
    have hmm : (-m) ⬝ᵥ (-m) = 1 := by rwa [neg_dotProduct_neg]
    intro i a
    fin_cases i
    · exact key ω n a hω hn
    · simpa [cmEnergy, cmMomentum] using key ω (-n) a hω hnn
    · simpa [cmEnergy, cmMomentum] using key (-r) m a (neg_ne_zero.2 hr) hm
    · simpa [cmEnergy, cmMomentum] using key (-r) (-m) a (neg_ne_zero.2 hr) hmm
  choose ε hε using h
  exact ⟨ε, hε⟩

private theorem inv_smul_smul' (h : ω ≠ 0) (x : Space) : ω⁻¹ • ω • x = x := by
  rw [smul_smul, inv_mul_cancel₀ h, one_smul]

private theorem neg_dir (h : IsCircularVec (-n) lam ε) : IsCircularVec n (-lam) ε where
  unit_dir := by simpa using h.unit_dir
  sign_sq := by rw [neg_sq, h.sign_sq]
  cross_eq := by
    have e : ofRealVec (-n) = -ofRealVec n := by
      funext i
      simp [ofRealVec]
    have h1 := h.cross_eq
    rw [e, map_neg, LinearMap.neg_apply, neg_eq_iff_eq_neg] at h1
    rw [h1, ofReal_neg, mul_neg, neg_neg, neg_smul, neg_neg]
  unit := h.unit

/-- **The modulus of `M(++++)`**: `4 |c₁ - c₂| ω²r² (3 + cos²θ)`, which for `r = ω` is
`(|c₁ - c₂|/2)(s² + t² + u²)`. -/
theorem norm_cmAmplitude_equal {ε₁ ε₂ ε₃ ε₄ : Fin 3 → ℂ}
    (h₁ : IsCircularPhoton ω (ω • n) lam ε₁) (h₂ : IsCircularPhoton ω (-(ω • n)) lam ε₂)
    (h₃ : IsCircularPhoton (-r) (-(r • m)) lam ε₃) (h₄ : IsCircularPhoton (-r) (r • m) lam ε₄) :
    ‖cmAmplitude c₁ c₂ ω r n m ε₁ ε₂ ε₃ ε₄‖
      = 4 * |c₁ - c₂| * ω ^ 2 * r ^ 2 * (3 + (n ⬝ᵥ m) ^ 2) := by
  have hω := h₁.energy_ne
  have hr : r ≠ 0 := neg_ne_zero.1 h₃.energy_ne
  have hl := h₁.vec.sign_sq
  have v₁ : IsCircularVec n lam ε₁ := by simpa [inv_smul_smul' hω] using h₁.vec
  have v₂ : IsCircularVec n (-lam) ε₂ := neg_dir (by
    have := h₂.vec
    rwa [smul_neg, inv_smul_smul' hω] at this)
  have v₃ : IsCircularVec m lam ε₃ := by
    have := h₃.vec
    rwa [inv_neg, neg_smul_neg, inv_smul_smul' hr] at this
  have v₄ : IsCircularVec m (-lam) ε₄ := neg_dir (by
    have := h₄.vec
    rwa [inv_neg, neg_smul, inv_smul_smul' hr] at this)
  -- the polarizations of the other photon of each pair are the conjugates, up to phases
  have e₂ : ε₂ = (ε₁ ⬝ᵥ ε₂) • star ε₁ := by
    have := v₁.conj_vec.eq_smul v₂
    rwa [star_star] at this
  have e₄ : ε₄ = (ε₃ ⬝ᵥ ε₄) • star ε₃ := by
    have := v₃.conj_vec.eq_smul v₄
    rwa [star_star] at this
  have hphase : ∀ {d : Space} {a b : Fin 3 → ℂ}, IsCircularVec d lam a →
      IsCircularVec d (-lam) b → ‖a ⬝ᵥ b‖ = 1 := by
    intro d a b ha hb
    have h := ha.normSq_dotProduct hb
    rw [ha.unit_dir, mul_neg, ← sq, hl, ← Complex.sq_norm] at h
    have e : ((1 - -1 * 1) / 2 : ℝ) = 1 := by norm_num
    rw [e] at h
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h
  have hφ := hphase v₁ v₂
  have hψ := hphase v₃ v₄
  set φ := ε₁ ⬝ᵥ ε₂
  set ψ := ε₃ ⬝ᵥ ε₄
  have u₁ : ε₁ ⬝ᵥ star ε₁ = 1 := by rw [dotProduct_comm]; exact v₁.unit
  have u₃ : ε₃ ⬝ᵥ star ε₃ = 1 := by rw [dotProduct_comm]; exact v₃.unit
  set p := ε₁ ⬝ᵥ ε₃ with hp
  set q := ε₁ ⬝ᵥ star ε₃ with hq
  have cp : star ε₁ ⬝ᵥ star ε₃ = conj p := by
    rw [hp, dotProduct_comm, star_dotProduct_star, starRingEnd_apply, dotProduct_comm]
  have cq : star ε₁ ⬝ᵥ ε₃ = conj q := by
    rw [hq, starRingEnd_apply, ← star_dotProduct_star, star_star, dotProduct_comm]
  have hS : ∀ {a b : ℝ} {ka kb : Space} {x y : Fin 3 → ℂ}, IsCircularPhoton a ka lam x →
      IsCircularPhoton b kb lam y →
      pairingS (photonField a ka x) (photonField b kb y) = -(a * b) * (x ⬝ᵥ y) := by
    intro a b ka kb x y hx hy
    have e : (1 + (lam : ℂ) * lam) / 2 = 1 := by
      rw [← sq, sq_cast hl]
      norm_num
    have h1 : (photonField a ka x).1 = (I * a) • x := rfl
    have h2 : (photonField b kb y).1 = (I * b) • y := rfl
    rw [hx.isSelfDual.pairingS_eq hy.isSelfDual, e, one_mul, h1, h2, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, smul_eq_mul]
    linear_combination ((a : ℂ) * b * (x ⬝ᵥ y)) * I_sq
  have hM : cmAmplitude c₁ c₂ ω r n m ε₁ ε₂ ε₃ ε₄
      = 8 * ((c₁ - c₂ : ℝ) : ℂ) * ((ω ^ 2 * r ^ 2 : ℝ) : ℂ) * (φ * ψ)
        * ((1 + normSq p + normSq q : ℝ) : ℂ) := by
    rw [cmAmplitude, amplitude_equal hl h₁.isSelfDual h₂.isSelfDual h₃.isSelfDual h₄.isSelfDual,
      hS h₁ h₂, hS h₃ h₄, hS h₁ h₃, hS h₂ h₄, hS h₁ h₄, hS h₂ h₃, e₂, e₄]
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul, u₁, u₃, cp, cq, ← hp, ← hq]
    push_cast
    rw [← mul_conj p, ← mul_conj q]
    ring
  have np : normSq p = ((1 - n ⬝ᵥ m) / 2) ^ 2 := by
    rw [hp, v₁.normSq_dotProduct v₃, ← sq, hl, one_mul]
  have nq : normSq q = ((1 + n ⬝ᵥ m) / 2) ^ 2 := by
    rw [hq, v₁.normSq_dotProduct v₃.conj_vec, mul_neg, ← sq, hl]
    ring
  have hpos : 0 ≤ 1 + normSq p + normSq q := by
    have := normSq_nonneg p
    have := normSq_nonneg q
    linarith
  rw [hM, norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, hφ, hψ, Complex.norm_real,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg
    (mul_nonneg (sq_nonneg ω) (sq_nonneg r)), Real.norm_of_nonneg hpos, RCLike.norm_ofNat,
    np, nq]
  ring

/-- There are only two helicities. -/
private theorem eq_of_ne_of_ne {x y z : Fin 2} (hxy : x ≠ y) (hyz : y ≠ z) : x = z := by
  revert x y z
  decide

/-- `|M|²` for the sixteen combinations of helicities. -/
private noncomputable def helicityTable (c₁ c₂ ω r z : ℝ) (a b c d : Fin 2) : ℝ :=
  if a = b then
    if c = d then
      if a = c then 16 * (c₁ - c₂) ^ 2 * ω ^ 4 * r ^ 4 * (3 + z ^ 2) ^ 2
      else 64 * (c₁ + c₂) ^ 2 * ω ^ 4 * r ^ 4
    else 0
  else
    if c = d then 0
    else if a = c then 4 * (c₁ + c₂) ^ 2 * ω ^ 4 * r ^ 4 * (1 - z) ^ 4
    else 4 * (c₁ + c₂) ^ 2 * ω ^ 4 * r ^ 4 * (1 + z) ^ 4

private theorem normSq_eq_helicityTable {ε : Fin 4 → Fin 2 → Fin 3 → ℂ}
    (h : IsCMPolarization ω r n m ε) (a b c d : Fin 2) :
    ‖cmAmplitude c₁ c₂ ω r n m (ε 0 a) (ε 1 b) (ε 2 c) (ε 3 d)‖ ^ 2
      = helicityTable c₁ c₂ ω r (n ⬝ᵥ m) a b c d := by
  have h₁ : ∀ a, IsCircularPhoton ω (ω • n) (helicitySign a) (ε 0 a) := h 0
  have h₂ : ∀ a, IsCircularPhoton ω (-(ω • n)) (helicitySign a) (ε 1 a) := h 1
  have h₃ : ∀ a, IsCircularPhoton (-r) (-(r • m)) (helicitySign a) (ε 2 a) := h 2
  have h₄ : ∀ a, IsCircularPhoton (-r) (r • m) (helicitySign a) (ε 3 a) := h 3
  have hω := (h₁ 0).energy_ne
  have hr : r ≠ 0 := neg_ne_zero.1 (h₃ 0).energy_ne
  have hn : n ⬝ᵥ n = 1 := by
    have := (h₁ 0).vec.unit_dir
    rwa [inv_smul_smul' hω] at this
  have hm : m ⬝ᵥ m = 1 := by
    have := (h₃ 0).vec.unit_dir
    rwa [inv_neg, neg_smul_neg, inv_smul_smul' hr] at this
  obtain ⟨hz1, hz2⟩ := abs_dot_le hn hm
  have hsq := helicitySign_sq a
  have hflip : ∀ a b : Fin 2, a ≠ b → helicitySign b = -helicitySign a := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [helicitySign]
  unfold helicityTable
  split_ifs with hab hcd hac hcd hac
  · subst hab hcd hac
    rw [norm_cmAmplitude_equal (h₁ a) (h₂ a) (h₃ a) (h₄ a), mul_pow, mul_pow, mul_pow, mul_pow,
      sq_abs]
    ring
  · subst hab hcd
    have hc := hflip a c hac
    rw [cmAmplitude, norm_amplitude_two_two (h₁ a) (h₂ a) (hc ▸ h₃ c) (hc ▸ h₄ c)]
    have e1 : ω * ω - ω • n ⬝ᵥ -(ω • n) = 2 * ω ^ 2 := by
      rw [dotProduct_neg, smul_dotProduct, dotProduct_smul, hn, smul_eq_mul, smul_eq_mul]
      ring
    have e2 : -r * -r - -(r • m) ⬝ᵥ (r • m) = 2 * r ^ 2 := by
      rw [neg_dotProduct, smul_dotProduct, dotProduct_smul, hm, smul_eq_mul, smul_eq_mul]
      ring
    rw [e1, e2, mul_pow, mul_pow, mul_pow, sq_abs, sq_abs, sq_abs]
    ring
  · subst hab
    have hd : helicitySign d = -helicitySign c := hflip c d hcd
    have key : cmAmplitude c₁ c₂ ω r n m (ε 0 a) (ε 1 a) (ε 2 c) (ε 3 d) = 0 := by
      rcases eq_or_ne a c with hac | hac
      · subst hac
        exact amplitude_one_odd hsq (h₁ a).isSelfDual (h₂ a).isSelfDual (h₃ a).isSelfDual
          (hd ▸ (h₄ d).isSelfDual)
      · obtain rfl := eq_of_ne_of_ne hac hcd
        rw [cmAmplitude, fourPhotonAmplitude_swap₃₄]
        exact amplitude_one_odd hsq (h₁ a).isSelfDual (h₂ a).isSelfDual (h₄ a).isSelfDual
          (hflip a c hac ▸ (h₃ c).isSelfDual)
    rw [key, norm_zero, zero_pow two_ne_zero]
  · subst hcd
    have hb : helicitySign b = -helicitySign a := hflip a b hab
    have key : cmAmplitude c₁ c₂ ω r n m (ε 0 a) (ε 1 b) (ε 2 c) (ε 3 c) = 0 := by
      rcases eq_or_ne a c with hac | hac
      · subst hac
        rw [cmAmplitude, ← fourPhotonAmplitude_swap₃₄, ← fourPhotonAmplitude_swap₂₃,
          ← fourPhotonAmplitude_swap₃₄]
        exact amplitude_one_odd hsq (h₁ a).isSelfDual (h₄ a).isSelfDual (h₃ a).isSelfDual
          (hb ▸ (h₂ b).isSelfDual)
      · obtain rfl := eq_of_ne_of_ne (Ne.symm hab) hac
        rw [cmAmplitude, ← fourPhotonAmplitude_swap₁₂, ← fourPhotonAmplitude_swap₂₃,
          ← fourPhotonAmplitude_swap₃₄]
        have ha : helicitySign a = -helicitySign b := by rw [hb, neg_neg]
        exact amplitude_one_odd (helicitySign_sq b) (h₂ b).isSelfDual (h₃ b).isSelfDual
          (h₄ b).isSelfDual (ha ▸ (h₁ a).isSelfDual)
    rw [key, norm_zero, zero_pow two_ne_zero]
  · subst hac
    have hb : helicitySign b = -helicitySign a := hflip a b hab
    obtain rfl := eq_of_ne_of_ne (Ne.symm hcd) (hab : a ≠ b)
    rw [cmAmplitude, ← fourPhotonAmplitude_swap₂₃,
      norm_amplitude_two_two (h₁ a) (h₃ a) (hb ▸ h₂ d) (hb ▸ h₄ d)]
    have e1 : ω * -r - ω • n ⬝ᵥ -(r • m) = -(ω * r * (1 - n ⬝ᵥ m)) := by
      rw [dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have e2 : ω * -r - -(ω • n) ⬝ᵥ (r • m) = -(ω * r * (1 - n ⬝ᵥ m)) := by
      rw [neg_dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e1, e2, abs_neg, mul_assoc, abs_mul_abs_self, mul_pow, mul_pow, sq_abs]
    ring
  · have hb : helicitySign b = -helicitySign a := hflip a b hab
    obtain rfl := eq_of_ne_of_ne (Ne.symm hac) hab
    obtain rfl := eq_of_ne_of_ne (Ne.symm hcd) (Ne.symm hab)
    rw [cmAmplitude, ← fourPhotonAmplitude_swap₃₄, ← fourPhotonAmplitude_swap₂₃,
      norm_amplitude_two_two (h₁ d) (h₄ d) (hb ▸ h₂ c) (hb ▸ h₃ c)]
    have e1 : ω * -r - ω • n ⬝ᵥ (r • m) = -(ω * r * (1 + n ⬝ᵥ m)) := by
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    have e2 : ω * -r - -(ω • n) ⬝ᵥ -(r • m) = -(ω * r * (1 + n ⬝ᵥ m)) := by
      rw [neg_dotProduct_neg, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e1, e2, abs_neg, mul_assoc, abs_mul_abs_self, mul_pow, mul_pow, sq_abs]
    ring

/-- **The sum over all helicities** of `|M|²`, for incoming photons of energy `ω` and outgoing
photons of energy `r`. -/
theorem sum_normSq_cmAmplitude (c₁ c₂ : ℝ) {ε : Fin 4 → Fin 2 → Fin 3 → ℂ}
    (h : IsCMPolarization ω r n m ε) :
    ∑ a, ∑ b, ∑ c, ∑ d, ‖cmAmplitude c₁ c₂ ω r n m (ε 0 a) (ε 1 b) (ε 2 c) (ε 3 d)‖ ^ 2
      = 16 * (3 * c₁ ^ 2 - 2 * c₁ * c₂ + 3 * c₂ ^ 2) * ω ^ 4 * r ^ 4
        * (3 + (n ⬝ᵥ m) ^ 2) ^ 2 := by
  simp only [normSq_eq_helicityTable h]
  simp only [helicityTable, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero]
  ring

/-- **The sum over all helicities in terms of `s`, `t`, `u`**, with conservation of energy:
`∑|M|² = ((3c₁² - 2c₁c₂ + 3c₂²)/2)(s⁴ + t⁴ + u⁴)`. -/
theorem sum_normSq_cmAmplitude_mandelstam (c₁ c₂ : ℝ) {ε : Fin 4 → Fin 2 → Fin 3 → ℂ}
    (h : IsCMPolarization ω ω n m ε) {s t u : ℝ} (hs : s = 4 * ω ^ 2)
    (ht : t = -(2 * ω ^ 2 * (1 - n ⬝ᵥ m))) (hu : u = -(2 * ω ^ 2 * (1 + n ⬝ᵥ m))) :
    ∑ a, ∑ b, ∑ c, ∑ d, ‖cmAmplitude c₁ c₂ ω ω n m (ε 0 a) (ε 1 b) (ε 2 c) (ε 3 d)‖ ^ 2
      = (3 * c₁ ^ 2 - 2 * c₁ * c₂ + 3 * c₂ ^ 2) / 2 * (s ^ 4 + t ^ 4 + u ^ 4) := by
  rw [sum_normSq_cmAmplitude c₁ c₂ h, hs, ht, hu]
  ring

/-- **The sum of the helicities is conserved exactly if `c₁ = c₂`**: all amplitudes whose
helicities, counted for incoming photons, do not add up to zero vanish, for a collision of
energy `ω` in which `n` goes over into `m`, if and only if `c₁ = c₂`. -/
theorem helicity_conserved_iff (hω : ω ≠ 0) (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) :
    (∀ ε, IsCMPolarization ω ω n m ε → ∀ a b c d : Fin 2,
        helicitySign a + helicitySign b + helicitySign c + helicitySign d ≠ 0 →
        cmAmplitude c₁ c₂ ω ω n m (ε 0 a) (ε 1 b) (ε 2 c) (ε 3 d) = 0) ↔ c₁ = c₂ := by
  constructor
  · intro H
    obtain ⟨ε, hε⟩ := exists_isCMPolarization hω hω hn hm
    have h0 := H ε hε 0 0 0 0 (by norm_num [helicitySign])
    have h1 := normSq_eq_helicityTable (c₁ := c₁) (c₂ := c₂) hε 0 0 0 0
    rw [h0, norm_zero, zero_pow two_ne_zero] at h1
    simp only [helicityTable, ↓reduceIte] at h1
    have h3 : (3 + (n ⬝ᵥ m) ^ 2) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (add_pos_of_pos_of_nonneg three_pos (sq_nonneg _)).ne'
    have h4 : (c₁ - c₂) ^ 2 = 0 := by
      have := h1.symm
      simpa [hω, h3] using this
    exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h4)
  · intro hc ε hε a b c d hsum
    have h1 := normSq_eq_helicityTable (c₁ := c₁) (c₂ := c₂) hε a b c d
    have h2 : helicityTable c₁ c₂ ω ω (n ⬝ᵥ m) a b c d = 0 := by
      subst hc
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp [helicityTable, helicitySign] at hsum ⊢
    rw [h2] at h1
    exact norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h1)

/-! ### Linear polarizations -/

/-- The linear polarizations `e` and `n × e` of a photon that moves along `n`. -/
def linearPair (n e : Space) : Fin 2 → Fin 3 → ℂ := ![ofRealVec e, ofRealVec (n ⨯₃ e)]

private noncomputable def circularPair (x : Fin 2 → Fin 3 → ℂ) (a : Fin 2) : Fin 3 → ℂ :=
  ((√2 : ℝ) : ℂ)⁻¹ • (x 0 + (I * helicitySign a) • x 1)

private theorem isCircularVec_circularPair {e : Space} (hn : n ⬝ᵥ n = 1) (he : e ⬝ᵥ e = 1)
    (hne : n ⬝ᵥ e = 0) (a : Fin 2) :
    IsCircularVec n (helicitySign a) (circularPair (linearPair n e) a) := by
  have hc : n ⨯₃ (n ⨯₃ e) = -e := by
    rw [cross_cross_eq_smul_sub_smul', hne, hn, zero_smul, one_smul, zero_sub]
  refine isCircularVec_frame (helicitySign_sq a) hn he ?_ (dot_cross_self n e ▸ ?_) rfl hc
  · rw [cross_dot_cross, hn, he, hne, one_mul, zero_mul, sub_zero]
  · rfl

/-- The sum over both polarizations of a linear function is the same for circular and linear
polarizations. -/
private theorem sum_normSq_circularPair (f : (Fin 3 → ℂ) →ₗ[ℂ] ℂ) (x : Fin 2 → Fin 3 → ℂ) :
    ∑ a, ‖f (circularPair x a)‖ ^ 2 = ∑ a, ‖f (x a)‖ ^ 2 := by
  have hr : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hs : normSq ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [map_inv₀, normSq_ofReal, ← sq, hr, one_div]
  simp only [circularPair, Fin.sum_univ_two, map_smul, map_add, smul_eq_mul, Complex.sq_norm,
    map_mul, hs, helicitySign, cons_val_zero, cons_val_one, cons_val_fin_one]
  simp only [normSq_apply, add_re, add_im, mul_re, mul_im, I_re, I_im,
    neg_re, neg_im, ofReal_neg, ofReal_one, one_re, one_im]
  ring

/-- The fields of a photon as a linear function of its polarization. -/
private noncomputable def photonLinear (ω : ℝ) (k : Space) : (Fin 3 → ℂ) →ₗ[ℂ] FieldPair where
  toFun := photonField ω k
  map_add' x y := by
    simp only [photonField, map_add, smul_add, Prod.mk_add_mk]
  map_smul' a x := by
    simp only [photonField, map_smul, RingHom.id_apply, Prod.smul_mk, smul_comm a]

private noncomputable def amplitudeLinear (c₁ c₂ : ℝ) (F₂ F₃ F₄ : FieldPair) :
    FieldPair →ₗ[ℂ] ℂ where
  toFun F := fourPhotonAmplitude c₁ c₂ F F₂ F₃ F₄
  map_add' x y := by
    simp only [fourPhotonAmplitude, pairingS_add_left, pairingP_add_left]
    ring
  map_smul' a x := by
    simp only [fourPhotonAmplitude, pairingS_smul_left, pairingP_smul_left, RingHom.id_apply,
      smul_eq_mul]
    ring

/-- **The sum over linear polarizations is the same**: for every photon the linear polarizations
`e i` and `nᵢ × e i`, where `nᵢ` is the direction of the photon (`±n`, `±m`). -/
theorem sum_normSq_cmAmplitude_linear (c₁ c₂ ω r : ℝ) (hω : ω ≠ 0) (hr : r ≠ 0)
    (hn : n ⬝ᵥ n = 1) (hm : m ⬝ᵥ m = 1) {e₁ e₂ e₃ e₄ : Space} (h₁ : e₁ ⬝ᵥ e₁ = 1)
    (h₂ : e₂ ⬝ᵥ e₂ = 1) (h₃ : e₃ ⬝ᵥ e₃ = 1) (h₄ : e₄ ⬝ᵥ e₄ = 1) (t₁ : n ⬝ᵥ e₁ = 0)
    (t₂ : n ⬝ᵥ e₂ = 0) (t₃ : m ⬝ᵥ e₃ = 0) (t₄ : m ⬝ᵥ e₄ = 0) :
    ∑ a, ∑ b, ∑ c, ∑ d, ‖cmAmplitude c₁ c₂ ω r n m (linearPair n e₁ a) (linearPair (-n) e₂ b)
        (linearPair m e₃ c) (linearPair (-m) e₄ d)‖ ^ 2
      = 16 * (3 * c₁ ^ 2 - 2 * c₁ * c₂ + 3 * c₂ ^ 2) * ω ^ 4 * r ^ 4
        * (3 + (n ⬝ᵥ m) ^ 2) ^ 2 := by
  have hnn : (-n) ⬝ᵥ (-n) = 1 := by rwa [neg_dotProduct_neg]
  have hmm : (-m) ⬝ᵥ (-m) = 1 := by rwa [neg_dotProduct_neg]
  have hpol : IsCMPolarization ω r n m ![circularPair (linearPair n e₁),
      circularPair (linearPair (-n) e₂), circularPair (linearPair m e₃),
      circularPair (linearPair (-m) e₄)] := by
    intro i a
    fin_cases i
    · exact .of_dir hω (isCircularVec_circularPair hn h₁ t₁ a)
    · have := IsCircularPhoton.of_dir hω
        (isCircularVec_circularPair hnn h₂ (by rw [neg_dotProduct, t₂, neg_zero]) a)
      simpa [cmEnergy, cmMomentum] using this
    · have := IsCircularPhoton.of_dir (neg_ne_zero.2 hr) (isCircularVec_circularPair hm h₃ t₃ a)
      simpa [cmEnergy, cmMomentum] using this
    · have := IsCircularPhoton.of_dir (neg_ne_zero.2 hr)
        (isCircularVec_circularPair hmm h₄ (by rw [neg_dotProduct, t₄, neg_zero]) a)
      simpa [cmEnergy, cmMomentum] using this
  rw [← sum_normSq_cmAmplitude c₁ c₂ hpol]
  simp only [cons_val_zero, cons_val_one, cons_val]
  set F : (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → (Fin 3 → ℂ) → ℝ :=
    fun x y z w => ‖cmAmplitude c₁ c₂ ω r n m x y z w‖ ^ 2 with hF
  change ∑ a, ∑ b, ∑ c, ∑ d, F (linearPair n e₁ a) (linearPair (-n) e₂ b)
      (linearPair m e₃ c) (linearPair (-m) e₄ d)
    = ∑ a, ∑ b, ∑ c, ∑ d, F (circularPair (linearPair n e₁) a)
      (circularPair (linearPair (-n) e₂) b) (circularPair (linearPair m e₃) c)
      (circularPair (linearPair (-m) e₄) d)
  have s₁ : ∀ x y z w, ∑ a, F (circularPair x a) y z w = ∑ a, F (x a) y z w := fun x y z w =>
    sum_normSq_circularPair (amplitudeLinear c₁ c₂ (photonField ω (-(ω • n)) y)
      (photonField (-r) (-(r • m)) z) (photonField (-r) (r • m) w)
      ∘ₗ photonLinear ω (ω • n)) x
  have s₂ : ∀ x y z w, ∑ a, F y (circularPair x a) z w = ∑ a, F y (x a) z w := by
    intro x y z w
    have e : ∀ v, F y v z w = ‖(amplitudeLinear c₁ c₂ (photonField ω (ω • n) y)
        (photonField (-r) (-(r • m)) z) (photonField (-r) (r • m) w)
        ∘ₗ photonLinear ω (-(ω • n))) v‖ ^ 2 := fun v => by
      simp only [hF, cmAmplitude]
      rw [← fourPhotonAmplitude_swap₁₂]
      rfl
    simp only [e]
    exact sum_normSq_circularPair _ x
  have s₃ : ∀ x y z w, ∑ a, F y z (circularPair x a) w = ∑ a, F y z (x a) w := by
    intro x y z w
    have e : ∀ v, F y z v w = ‖(amplitudeLinear c₁ c₂ (photonField ω (ω • n) y)
        (photonField ω (-(ω • n)) z) (photonField (-r) (r • m) w)
        ∘ₗ photonLinear (-r) (-(r • m))) v‖ ^ 2 := fun v => by
      simp only [hF, cmAmplitude]
      rw [← fourPhotonAmplitude_swap₂₃, ← fourPhotonAmplitude_swap₁₂]
      rfl
    simp only [e]
    exact sum_normSq_circularPair _ x
  have s₄ : ∀ x y z w, ∑ a, F y z w (circularPair x a) = ∑ a, F y z w (x a) := by
    intro x y z w
    have e : ∀ v, F y z w v = ‖(amplitudeLinear c₁ c₂ (photonField ω (ω • n) y)
        (photonField ω (-(ω • n)) z) (photonField (-r) (-(r • m)) w)
        ∘ₗ photonLinear (-r) (r • m)) v‖ ^ 2 := fun v => by
      simp only [hF, cmAmplitude]
      rw [← fourPhotonAmplitude_swap₃₄, ← fourPhotonAmplitude_swap₂₃,
        ← fourPhotonAmplitude_swap₁₂]
      rfl
    simp only [e]
    exact sum_normSq_circularPair _ x
  symm
  calc _ = ∑ a, ∑ b, ∑ c, ∑ d, F (circularPair (linearPair n e₁) a)
        (circularPair (linearPair (-n) e₂) b) (circularPair (linearPair m e₃) c)
        (linearPair (-m) e₄ d) := by simp only [s₄]
    _ = ∑ a, ∑ b, ∑ c, ∑ d, F (circularPair (linearPair n e₁) a)
        (circularPair (linearPair (-n) e₂) b) (linearPair m e₃ c) (linearPair (-m) e₄ d) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      simp only [s₃]
      rw [Finset.sum_comm]
    _ = ∑ a, ∑ b, ∑ c, ∑ d, F (circularPair (linearPair n e₁) a)
        (linearPair (-n) e₂ b) (linearPair m e₃ c) (linearPair (-m) e₄ d) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => s₂ _ _ _ _
    _ = _ := by
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => s₁ _ _ _ _

end PhysicsMath.ParticlePhysics.LightByLight
