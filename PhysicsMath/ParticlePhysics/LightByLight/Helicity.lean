module

public import Mathlib.Analysis.Complex.Norm
public import PhysicsMath.ParticlePhysics.LightByLight.Amplitude

/-!
# Scattering of light by light: the amplitudes of circular photons

A circular photon has `k × ε = -iλω ε` with the helicity `λ = ±1` of the photon counted as
incoming (an outgoing photon of helicity `h` has `λ = -h`). Its field is self-dual, `B = -iλE`.
Hence, with all photons incoming (`+` for `λ = 1`), in every frame:

* `M(+++-) = 0`;
* `M(++--) = 8(c₁ + c₂) S₁₂S₃₄`, of modulus `(|c₁ + c₂|/2) s²`;
* `M(++++) = 8(c₁ - c₂)(S₁₂S₃₄ + S₁₃S₂₄ + S₁₄S₂₃)`.

The moduli in the centre of momentum frame and the sums over the helicities are in
`CentreOfMomentum.lean`.

## Physical assumptions
Those of `Amplitude.lean`: the Lagrangian of fourth order and the amplitude of first order are
inputs.

## Main definitions
- `IsCircularPhoton`, `IsSelfDual`

## Main results
- `amplitude_one_odd`, `amplitude_two_two`, `amplitude_equal`
- `norm_pairingS`: `|S_ij| = s_ij/4`
- `norm_amplitude_two_two_of_conservation`: `|M(++--)| = (|c₁ + c₂|/2) s²`

## Not covered
The amplitude of one loop at energies comparable to `m` or above.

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

end PhysicsMath.ParticlePhysics.LightByLight
