module

public import PhysicsMath.Optics.Interfaces.Refraction
public import PhysicsMath.Optics.NegativeRefraction.Basic

/-!
# Refraction at the surface of a medium with negative `ε` and `μ`

At the plane between an ordinary medium and one with `ε₂, μ₂ < 0`, a transmitted wave that carries
energy away from the plane has `k_z < 0`, so that its ray runs to the same side of the normal as
the incident ray: `n₁ sin θ₁ = -|n₂| sin θ₂`. For `ε₂ = -ε₁` and `μ₂ = -μ₁` nothing is reflected,
at every angle and for both polarizations.

## Physical assumptions
Those of `NegativeRefraction/Basic.lean` in two half-spaces, with the continuity of the tangential
`E` and `H` at the plane `z = 0`. Losses and dispersion are left out; the choice of the transmitted
wave that carries energy away from the plane replaces a treatment of how the wave was switched on.

Not covered: losses, dispersion, evanescent waves at a single surface.

## Main results
- `phase_matching_signed`: the transmitted wave has the frequency and the tangential wave vector
  of the incident one
- `kz_neg_of_flux`, `negative_refraction`: the ray is refracted to the other side
- `solvesSignedInterface_matched`, `reflected_eq_zero`: the matched medium reflects nothing

## References
- V. G. Veselago, *The electrodynamics of substances with simultaneously negative values of ε
  and μ*, Sov. Phys. Usp. **10**, 509 (1968)
-/

@[expose] public section

open Complex PhysicsMath.Mathematics PhysicsMath.SpaceTime.Minkowski
open PhysicsMath.Optics.Interfaces
open scoped Matrix

namespace PhysicsMath.Optics.NegativeRefraction

/-- The fields `E₁, B₁` in `z ≤ 0` with the constants `ε₁, μ₁` and `E₂, B₂` in `z ≥ 0` with
`ε₂, μ₂` solve Maxwell's equations, and the tangential `E` and `H` are continuous at `z = 0`. -/
structure SolvesSignedInterface (ε₁ μ₁ ε₂ μ₂ : ℝ) (E₁ B₁ E₂ B₂ : VectorField ℂ) : Prop where
  /-- Maxwell's equations below the plane. -/
  maxwell₁ : ∀ x : FourVector, x 3 ≤ 0 → MaxwellSigned ε₁ μ₁ E₁ B₁ x
  /-- Maxwell's equations above the plane. -/
  maxwell₂ : ∀ x : FourVector, 0 ≤ x 3 → MaxwellSigned ε₂ μ₂ E₂ B₂ x
  /-- `E_x` and `E_y` are continuous at the plane. -/
  tangential_E : ∀ x : FourVector, x 3 = 0 → E₁ x 0 = E₂ x 0 ∧ E₁ x 1 = E₂ x 1
  /-- `H_x` and `H_y` are continuous at the plane. -/
  tangential_H : ∀ x : FourVector, x 3 = 0 →
    μ₁⁻¹ • B₁ x 0 = μ₂⁻¹ • B₂ x 0 ∧ μ₁⁻¹ • B₁ x 1 = μ₂⁻¹ • B₂ x 1

theorem MaxwellSigned.add {ε μ : ℝ} {x : FourVector} {k k' : Fin 3 → ℂ} {ω ω' : ℝ}
    {e b e' b' : Fin 3 → ℂ} (h : MaxwellSigned ε μ (planeWave k ω e) (planeWave k ω b) x)
    (h' : MaxwellSigned ε μ (planeWave k' ω' e') (planeWave k' ω' b') x) :
    MaxwellSigned ε μ (planeWave k ω e + planeWave k' ω' e')
      (planeWave k ω b + planeWave k' ω' b') x := by
  have hd : ∀ (k : Fin 3 → ℂ) (ω : ℝ) (a : Fin 3 → ℂ) (i : Fin 3),
      DifferentiableAt ℝ (fun y => planeWave k ω a y i) x :=
    fun k ω a i => (hasFDerivAt_planeWave k ω a x i).differentiableAt
  have key : ∀ (a a' : Fin 3 → ℂ) (i : Fin 3) (ν : Fin 4),
      partialDeriv ν (fun y => (planeWave k ω a + planeWave k' ω' a') y i) x
        = partialDeriv ν (fun y => planeWave k ω a y i) x
          + partialDeriv ν (fun y => planeWave k' ω' a' y i) x := by
    intro a a' i ν
    simp only [partialDeriv, Pi.add_apply]
    rw [fderiv_fun_add (hd k ω a i) (hd k' ω' a' i), _root_.add_apply]
  have dv : ∀ a a', spatialDiv (planeWave k ω a + planeWave k' ω' a') x
      = spatialDiv (planeWave k ω a) x + spatialDiv (planeWave k' ω' a') x := by
    intro a a'
    simp only [spatialDiv, key, Finset.sum_add_distrib]
  have cl : ∀ a a' i, spatialCurl (planeWave k ω a + planeWave k' ω' a') x i
      = spatialCurl (planeWave k ω a) x i + spatialCurl (planeWave k' ω' a') x i := by
    intro a a' i
    fin_cases i <;>
      simp only [spatialCurl, key, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons] <;> ring
  refine ⟨?_, fun i => ?_, ?_, fun i => ?_⟩
  · rw [dv, smul_add, h.gauss, h'.gauss, add_zero]
  · rw [cl, key, smul_add, smul_add, h.ampere, h'.ampere]
  · rw [dv, h.gauss_magnetism, h'.gauss_magnetism, add_zero]
  · rw [cl, key, h.faraday, h'.faraday, neg_add]

/-! ### Phase matching -/

/-- If three phases with nonzero first and last coefficients match on the whole plane, the first
and the last have the same exponent. -/
theorem exponent_eq_of_matching {l l' l'' : Fin 3 → ℂ} {a b c : Fin 4 → ℂ} (ha : a ≠ 0)
    (hc : c ≠ 0)
    (h : ∀ p, character l p • a + character l' p • b = character l'' p • c) : l'' = l := by
  by_contra hne
  by_cases h1 : l = l'
  · refine hc (neg_eq_zero.1 (character_pair (Ne.symm hne) (a := a + b) (b := -c)
      fun p => ?_).2)
    rw [smul_add, smul_neg, ← sub_eq_add_neg, sub_eq_zero, ← h p, h1]
  by_cases h3 : l' = l''
  · refine ha (character_pair h1 (a := a) (b := b - c) fun p => ?_).1
    rw [smul_sub, ← add_sub_assoc, sub_eq_zero, h p, h3]
  refine ha (character_triple h1 (Ne.symm hne) h3 (a := a) (b := b) (c := -c) fun p => ?_)
  rw [smul_neg, ← sub_eq_add_neg, sub_eq_zero, h p]

/-- A nonzero wave of nonzero frequency has a nonzero tangential amplitude. -/
theorem IsSignedWave.tangentialAmplitude_ne_zero {ε μ ω : ℝ} {k e b : Fin 3 → ℂ}
    (h : IsSignedWave ε μ k ω e b) (hε : ε ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) (he : e ≠ 0) :
    tangentialAmplitude μ ⟨k, ω, e, b⟩ ≠ 0 := by
  intro h0
  have hμ' : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have he0 : e 0 = 0 := congrFun h0 0
  have he1 : e 1 = 0 := congrFun h0 1
  have hb0 : b 0 = 0 := (div_eq_zero_iff.1 (congrFun h0 2)).resolve_right hμ'
  have hb1 : b 1 = 0 := (div_eq_zero_iff.1 (congrFun h0 3)).resolve_right hμ'
  have hb2 : b 2 = 0 := by
    have := congrFun h.cross_E 2
    simp [cross_apply, he0, he1] at this
    exact this.resolve_left hω
  have hb : b = 0 := by
    funext j
    fin_cases j <;> assumption
  have := h.cross_B
  rw [hb, map_zero, eq_comm, neg_eq_zero, smul_eq_zero] at this
  exact he (this.resolve_left
    (mul_ne_zero (mul_ne_zero hω' (ofReal_ne_zero.2 hε)) hμ'))

/-- **Phase matching**: a transmitted wave has the frequency and the tangential wave vector of the
incident one. -/
theorem phase_matching_signed {ε₁ μ₁ ε₂ μ₂ : ℝ} (hε₁ : ε₁ ≠ 0) (hμ₁ : μ₁ ≠ 0)
    (hε₂ : ε₂ ≠ 0) (hμ₂ : μ₂ ≠ 0) {i r t : Wave} (hi : IsSignedWave ε₁ μ₁ i.k i.ω i.e i.b)
    (ht : IsSignedWave ε₂ μ₂ t.k t.ω t.e t.b) (hiω : i.ω ≠ 0) (htω : t.ω ≠ 0) (hie : i.e ≠ 0)
    (hte : t.e ≠ 0)
    (h : SolvesSignedInterface ε₁ μ₁ ε₂ μ₂ (i.E + r.E) (i.B + r.B) t.E t.B) :
    t.ω = i.ω ∧ t.k 0 = i.k 0 ∧ t.k 1 = i.k 1 := by
  have hm : ∀ p, character (interfaceExponent i) p • tangentialAmplitude μ₁ i
      + character (interfaceExponent r) p • tangentialAmplitude μ₁ r
      = character (interfaceExponent t) p • tangentialAmplitude μ₂ t := by
    intro p
    set x : FourVector := ![p.toAdd 0, p.toAdd 1, p.toAdd 2, 0] with hx
    have hx3 : x 3 = 0 := rfl
    have hp : Multiplicative.ofAdd ![x 0, x 1, x 2] = p := by
      refine congrArg Multiplicative.ofAdd (?_ : _ = p.toAdd)
      funext j
      fin_cases j <;> rfl
    have hph : ∀ w : Wave, phase w.k w.ω x = character (interfaceExponent w) p := fun w => by
      rw [phase_eq_character w hx3, hp]
    have hE := h.tangential_E x hx3
    have hH := h.tangential_H x hx3
    simp only [Wave.E, Wave.B, planeWave, Pi.add_apply, hph, real_smul, ofReal_inv] at hE hH
    funext m
    fin_cases m <;> simp only [tangentialAmplitude, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      linear_combination hE.1
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      linear_combination hE.2
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      linear_combination hH.1
    · simp only [Fin.reduceFinMk, Matrix.cons_val]
      linear_combination hH.2
  have key := exponent_eq_of_matching (hi.tangentialAmplitude_ne_zero hε₁ hμ₁ hiω hie)
    (ht.tangentialAmplitude_ne_zero hε₂ hμ₂ htω hte) hm
  exact ⟨ofReal_injective (neg_injective (congrFun key 0)), congrFun key 1, congrFun key 2⟩

/-! ### Refraction -/

/-- A wave in a medium with `μ < 0` whose energy runs towards increasing `z` has `k_z < 0`. -/
theorem kz_neg_of_flux {ε μ ω : ℝ} {k : Fin 3 → ℝ} {e b : Fin 3 → ℂ}
    (h : IsSignedWave ε μ (fun i => k i) ω e b) (hμ : μ < 0) (hω : 0 < ω)
    (hf : 0 < normalFlux μ e b) : k 2 < 0 ∧ e ≠ 0 := by
  have he : e ≠ 0 := by
    rintro rfl
    simp [← meanFlux_two, meanFlux] at hf
  obtain ⟨c, hc, hS⟩ := meanFlux_opposite h hμ hω he
  rw [← meanFlux_two, hS, Pi.smul_apply, smul_eq_mul] at hf
  exact ⟨neg_of_mul_pos_right hf hc.le, he⟩

/-- **Negative refraction.** Let a plane wave at the angle `θ₁` to the normal come from a medium
with `ε₁, μ₁ > 0`, and let the transmitted wave in a medium with `ε₂, μ₂ < 0` carry energy away
from the plane. Then `k_z < 0`, and the ray (the direction of the mean flux) of the transmitted
wave is at the angle `θ₂` with `√(ε₁μ₁) sin θ₁ = -√(ε₂μ₂) sin θ₂`. -/
theorem negative_refraction {ε₁ μ₁ ε₂ μ₂ ω θ₁ : ℝ} (hε₁ : 0 < ε₁) (hμ₁ : 0 < μ₁)
    (hε₂ : ε₂ < 0) (hμ₂ : μ₂ < 0) (hω : 0 < ω) {r : Wave} {e b e' b' : Fin 3 → ℂ}
    {k : Fin 3 → ℝ}
    (hi : IsSignedWave ε₁ μ₁ (fun j => (![√(ε₁ * μ₁) * ω * Real.sin θ₁, 0,
      √(ε₁ * μ₁) * ω * Real.cos θ₁] j : ℝ)) ω e b)
    (ht : IsSignedWave ε₂ μ₂ (fun j => k j) ω e' b') (hie : e ≠ 0)
    (hf : 0 < normalFlux μ₂ e' b')
    (h : SolvesSignedInterface ε₁ μ₁ ε₂ μ₂
      (planeWave (fun j => (![√(ε₁ * μ₁) * ω * Real.sin θ₁, 0,
        √(ε₁ * μ₁) * ω * Real.cos θ₁] j : ℝ)) ω e + r.E)
      (planeWave (fun j => (![√(ε₁ * μ₁) * ω * Real.sin θ₁, 0,
        √(ε₁ * μ₁) * ω * Real.cos θ₁] j : ℝ)) ω b + r.B)
      (planeWave (fun j => k j) ω e') (planeWave (fun j => k j) ω b')) :
    k 2 < 0 ∧ ∃ θ₂ R : ℝ, 0 < R ∧ meanFlux μ₂ e' b' = R • ![Real.sin θ₂, 0, Real.cos θ₂] ∧
      √(ε₁ * μ₁) * Real.sin θ₁ = -(√(ε₂ * μ₂) * Real.sin θ₂) := by
  obtain ⟨hk2, he'⟩ := kz_neg_of_flux ht hμ₂ hω hf
  have hm := phase_matching_signed (i := ⟨_, ω, e, b⟩) (r := r)
    (t := ⟨fun j => k j, ω, e', b'⟩) hε₁.ne' hμ₁.ne' hε₂.ne hμ₂.ne hi ht hω.ne' hω.ne' hie he' h
  have hk0 : k 0 = √(ε₁ * μ₁) * ω * Real.sin θ₁ := ofReal_injective hm.2.1
  have hk1 : k 1 = 0 := ofReal_injective hm.2.2
  have hn : 0 < ε₂ * μ₂ := mul_pos_of_neg_of_neg hε₂ hμ₂
  set n₂ := √(ε₂ * μ₂) with hn₂
  have hn0 : 0 < n₂ := Real.sqrt_pos.2 hn
  have hkk : k 0 ^ 2 + k 2 ^ 2 = (n₂ * ω) ^ 2 := by
    have hd := ht.dispersion he'
    have : k ⬝ᵥ k = ε₂ * μ₂ * ω ^ 2 := by
      apply ofReal_injective
      push_cast
      rw [← hd]
      simp [dotProduct]
    simp only [dotProduct, Fin.sum_univ_three, hk1, ← sq, zero_pow two_ne_zero, add_zero] at this
    rw [this, mul_pow, hn₂, Real.sq_sqrt hn.le]
  -- the direction of the ray is `-k/|k|`
  set z : ℂ := ((-k 2 : ℝ) : ℂ) + ((-k 0 : ℝ) : ℂ) * I with hz
  have hz' : ‖z‖ = n₂ * ω := by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_pos hn0 hω).le).1 ?_
    rw [← normSq_eq_norm_sq, hz, normSq_add_mul_I, ← hkk]
    ring
  have hcos : n₂ * ω * Real.cos z.arg = -k 2 := by
    rw [← hz', norm_mul_cos_arg]
    simp [hz]
  have hsin : n₂ * ω * Real.sin z.arg = -k 0 := by
    rw [← hz', norm_mul_sin_arg]
    simp [hz]
  obtain ⟨c, hc, hS⟩ := meanFlux_opposite ht hμ₂ hω he'
  refine ⟨hk2, z.arg, -c * (n₂ * ω), mul_pos (neg_pos.2 hc) (mul_pos hn0 hω), ?_, ?_⟩
  · rw [hS]
    funext j
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
    · linear_combination c * hsin
    · rw [hk1, mul_zero, mul_zero]
    · linear_combination c * hcos
  · refine mul_right_cancel₀ hω.ne' ?_
    linear_combination hsin - hk0

/-! ### The matched medium -/

/-- The amplitude of `E` of a wave with the wave vector `(q, 0, k)`, made of the two polarizations:
`A` is `E_y` and `B` is `H_y`. -/
noncomputable def waveE (ε ω : ℝ) (q k A B : ℂ) : Fin 3 → ℂ :=
  ![k * B / (ω * ε), A, -(q * B / (ω * ε))]

/-- The amplitude of `B` of this wave. -/
noncomputable def waveB (μ ω : ℝ) (q k A B : ℂ) : Fin 3 → ℂ :=
  ![-(k * A / ω), μ * B, q * A / ω]

/-- These amplitudes form a wave if `q² + k² = εμω²`. -/
theorem isSignedWave_waveE {ε μ ω : ℝ} {q k : ℂ} (hε : ε ≠ 0) (hω : ω ≠ 0)
    (h : q ^ 2 + k ^ 2 = ε * μ * ω ^ 2) (A B : ℂ) :
    IsSignedWave ε μ ![q, 0, k] ω (waveE ε ω q k A B) (waveB μ ω q k A B) := by
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [waveE, dotProduct, Fin.sum_univ_three]
    ring
  · funext i
    fin_cases i <;> simp [waveE, waveB, cross_apply] <;> field_simp
    linear_combination (-A) * h
  · simp [waveB, dotProduct, Fin.sum_univ_three]
    ring
  · funext i
    fin_cases i <;> simp [waveE, waveB, cross_apply] <;> field_simp
    linear_combination B * h

/-- **The matched medium reflects nothing**: for `ε₂ = -ε₁`, `μ₂ = -μ₁` the incident wave and the
wave with the mirrored wave vector `(q, 0, -k)` solve the conditions, at every angle and for both
polarizations. -/
theorem solvesSignedInterface_matched {ε μ ω q k : ℝ} (hε : ε ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0)
    (h : q ^ 2 + k ^ 2 = ε * μ * ω ^ 2) (A B : ℂ) :
    SolvesSignedInterface ε μ (-ε) (-μ)
      (planeWave ![(q : ℂ), 0, k] ω (waveE ε ω q k A B))
      (planeWave ![(q : ℂ), 0, k] ω (waveB μ ω q k A B))
      (planeWave ![(q : ℂ), 0, -(k : ℂ)] ω (waveE (-ε) ω q (-k) A B))
      (planeWave ![(q : ℂ), 0, -(k : ℂ)] ω (waveB (-μ) ω q (-k) A B)) := by
  have hC : (q : ℂ) ^ 2 + (k : ℂ) ^ 2 = ε * μ * ω ^ 2 := by exact_mod_cast h
  have h1 := isSignedWave_waveE hε hω hC A B
  have h2 := isSignedWave_waveE (ε := -ε) (μ := -μ) (ω := ω) (q := q) (k := -(k : ℂ))
    (neg_ne_zero.2 hε) hω (by rw [neg_sq, ofReal_neg, ofReal_neg, neg_mul_neg]; exact hC) A B
  have hph : ∀ x : FourVector, x 3 = 0 →
      phase ![(q : ℂ), 0, -(k : ℂ)] ω x = phase ![(q : ℂ), 0, k] ω x := by
    intro x hx
    rw [phase, phase, phaseExponent_apply, phaseExponent_apply, hx]
    simp
  have hμ' : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ
  refine ⟨fun x _ => (maxwellSigned_planeWave_iff hε hμ _ _ _ _ x).2 h1,
    fun x _ => (maxwellSigned_planeWave_iff (neg_ne_zero.2 hε) (neg_ne_zero.2 hμ)
      _ _ _ _ x).2 h2, fun x hx => ?_, fun x hx => ?_⟩
  · constructor <;> simp [planeWave, waveE, hph x hx]
  · constructor <;> simp [planeWave, waveB, hph x hx]
    field_simp

/-- **There is no other solution with these wave vectors**: if incident, reflected and transmitted
waves with the normal wave numbers `k, -k, -k` satisfy the conditions at the matched surface, the
reflected amplitudes vanish. -/
theorem reflected_eq_zero {ε μ ω q k : ℝ} (hε : ε ≠ 0) (hμ : μ ≠ 0) (hω : ω ≠ 0) (hk : k ≠ 0)
    {A B Ar Br At Bt : ℂ}
    (h : SolvesSignedInterface ε μ (-ε) (-μ)
      (planeWave ![(q : ℂ), 0, k] ω (waveE ε ω q k A B)
        + planeWave ![(q : ℂ), 0, -(k : ℂ)] ω (waveE ε ω q (-k) Ar Br))
      (planeWave ![(q : ℂ), 0, k] ω (waveB μ ω q k A B)
        + planeWave ![(q : ℂ), 0, -(k : ℂ)] ω (waveB μ ω q (-k) Ar Br))
      (planeWave ![(q : ℂ), 0, -(k : ℂ)] ω (waveE (-ε) ω q (-k) At Bt))
      (planeWave ![(q : ℂ), 0, -(k : ℂ)] ω (waveB (-μ) ω q (-k) At Bt))) :
    Ar = 0 ∧ Br = 0 := by
  have hε' : (ε : ℂ) ≠ 0 := ofReal_ne_zero.2 hε
  have hμ' : (μ : ℂ) ≠ 0 := ofReal_ne_zero.2 hμ
  have hω' : (ω : ℂ) ≠ 0 := ofReal_ne_zero.2 hω
  have hk' : (k : ℂ) ≠ 0 := ofReal_ne_zero.2 hk
  have p1 : ∀ k' : ℂ, phase ![(q : ℂ), 0, k'] ω 0 = 1 := by
    intro k'
    rw [phase, map_zero, exp_zero]
  have hE := h.tangential_E 0 rfl
  have hH := h.tangential_H 0 rfl
  simp only [Pi.add_apply, planeWave, waveE, waveB, p1, mul_one, real_smul, ofReal_inv,
    ofReal_neg, Matrix.cons_val_zero, Matrix.cons_val_one] at hE hH
  obtain ⟨Ex, Ey⟩ := hE
  obtain ⟨Hx, Hy⟩ := hH
  field_simp at Ex Hx Hy
  have h1 : (2 : ℂ) * k * Ar = 0 := by linear_combination (k : ℂ) * Hx + (k : ℂ) * Ey
  have h2 : (2 : ℂ) * k * Br = 0 := by linear_combination (k : ℂ) * Hy - (k : ℂ) * Ex
  exact ⟨by simpa [hk'] using h1, by simpa [hk'] using h2⟩

end PhysicsMath.Optics.NegativeRefraction
