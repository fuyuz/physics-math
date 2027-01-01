module

public import PhysicsMath.Relativity.BlackHoles.Rotating.Dragging
public import PhysicsMath.Relativity.BlackHoles.Rotating.EquatorialOrbits

/-!
# Negative energies and the Penrose process

The energy of a particle with four momentum `p` is `E = (g p)_v`, the angular momentum
`L = -(g p)_φ`. Where `∂_v` is causal, `E ≥ 0`; inside the ergosphere there are future causal
momenta with `E < 0`, and only there. Outside the horizon they turn against the rotation,
`a L < 0`. At the horizon every particle has `E - Ω_H L ≥ 0`, so a hole that swallows a particle
of negative energy loses angular momentum too.

**Penrose's process**, as an example with `M = a = 1` in the equatorial plane: a particle that
comes from far away with `E = 1133` splits at `r = 4/3` into two pieces of light. One falls towards
the horizon with `E = -21`; the other leaves with `E = 1154`, more than the particle brought in.

## Physical assumptions
- Particles and light have future causal momenta, which add at a collision or decay. Test
  particles: their own gravity is neglected.

## Main definitions
- `kerrEnergy`, `kerrAngularMomentum` are in `EquatorialOrbits.lean`.

## Main results
- `IsFutureCausalKerr.dot_nonneg`: the product of two future causal vectors is not negative
- `exists_kerrEnergy_neg_iff`: negative energies exist exactly where `g_vv < 0`
- `IsFutureCausalKerr.mul_kerrAngularMomentum_neg`, `IsFutureCausalKerr.horizon_energy_sub_nonneg`
- `kerr_penrose_process`

## Not covered
The orbits of the three particles are not constructed: the example shows that their radial
potentials do not vanish on the way, so that by the radial equation none of them turns around.

## References
- R. Penrose, R. M. Floyd, *Extraction of Rotational Energy from a Black Hole*, Nature Phys. Sci.
  229, 177 (1971), doi 10.1038/physci229177a0
-/

@[expose] public section

open scoped Matrix

namespace PhysicsMath.Relativity.BlackHoles

variable {M a r u rh : ℝ} {y p q : Fin 4 → ℝ}

private theorem kerr_dot (hS : kerrSigma a r u ≠ 0) (hu : 1 - u ^ 2 ≠ 0) (w z : Fin 4 → ℝ) :
    w ⬝ᵥ (kerrMatrix M a r u *ᵥ z)
      = kerrDelta M a r * (w 0 - a * (1 - u ^ 2) * w 3) * (z 0 - a * (1 - u ^ 2) * z 3)
          / kerrSigma a r u
        - ((w 0 - a * (1 - u ^ 2) * w 3) * z 1 + (z 0 - a * (1 - u ^ 2) * z 3) * w 1)
        - (1 - u ^ 2) * kerrSigma a r u
          * (w 3 - a * (w 0 - a * (1 - u ^ 2) * w 3) / kerrSigma a r u)
          * (z 3 - a * (z 0 - a * (1 - u ^ 2) * z 3) / kerrSigma a r u)
        - kerrSigma a r u * w 2 * z 2 / (1 - u ^ 2) := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.empty_val', Matrix.cons_val_fin_one, kerrDelta]
  unfold kerrSigma at hS ⊢
  generalize hT : r ^ 2 + a ^ 2 * u ^ 2 = T at hS ⊢
  field_simp
  subst hT
  ring

/-- If one of two future causal vectors has `P = 0`, their product is not negative. -/
private theorem dot_nonneg_of_eq_zero (hy : y ∈ kerrDomain a)
    (hp : IsFutureCausalKerr M a y p) (hq : IsFutureCausalKerr M a y q)
    (hP : p 0 - a * (1 - y 2 ^ 2) * p 3 = 0) :
    0 ≤ p ⬝ᵥ (kerrMatrix M a (y 1) (y 2) *ᵥ q) := by
  have hS : 0 < kerrSigma a (y 1) (y 2) := hy.1
  have hs : 0 < 1 - y 2 ^ 2 := sub_pos.2 hy.2
  have h1 := hp.1
  rw [kerr_norm hS.ne' hs.ne', hP] at h1
  set X := p 3 - a * 0 / kerrSigma a (y 1) (y 2) with hX
  have h2 : 0 ≤ (1 - y 2 ^ 2) * kerrSigma a (y 1) (y 2) * X ^ 2 := by positivity
  have h3 : 0 ≤ kerrSigma a (y 1) (y 2) * p 2 ^ 2 / (1 - y 2 ^ 2) := by positivity
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div,
    zero_mul, sub_zero, zero_sub] at h1
  have hX0 : X = 0 := by
    have : (1 - y 2 ^ 2) * kerrSigma a (y 1) (y 2) * X ^ 2 = 0 := by linarith
    simpa [hs.ne', hS.ne'] using this
  have h20 : p 2 = 0 := by
    have : kerrSigma a (y 1) (y 2) * p 2 ^ 2 / (1 - y 2 ^ 2) = 0 := by linarith
    simpa [hs.ne', hS.ne'] using this
  rw [kerr_dot hS.ne' hs.ne', hP, ← hX, hX0, h20]
  have h4 : p 1 < 0 := hp.2.2 hP
  have := mul_nonpos_of_nonneg_of_nonpos hq.2.1 h4.le
  simp only [mul_zero, zero_mul, zero_div, zero_add, zero_sub, sub_zero]
  linarith

/-- **Two future causal vectors have a product that is not negative.** -/
theorem IsFutureCausalKerr.dot_nonneg (hp : IsFutureCausalKerr M a y p)
    (hq : IsFutureCausalKerr M a y q) (hy : y ∈ kerrDomain a) :
    0 ≤ p ⬝ᵥ (kerrMatrix M a (y 1) (y 2) *ᵥ q) := by
  have hS : 0 < kerrSigma a (y 1) (y 2) := hy.1
  have hs : 0 < 1 - y 2 ^ 2 := sub_pos.2 hy.2
  rcases hp.2.1.eq_or_lt with hP | hP
  · exact dot_nonneg_of_eq_zero hy hp hq hP.symm
  rcases hq.2.1.eq_or_lt with hQ | hQ
  · have h := dot_nonneg_of_eq_zero hy hq hp hQ.symm
    rw [kerr_dot hS.ne' hs.ne'] at h ⊢
    exact h.trans_eq (by ring)
  have key : 2 * (p 0 - a * (1 - y 2 ^ 2) * p 3) * (q 0 - a * (1 - y 2 ^ 2) * q 3)
        * (p ⬝ᵥ (kerrMatrix M a (y 1) (y 2) *ᵥ q))
      = (q 0 - a * (1 - y 2 ^ 2) * q 3) ^ 2 * (p ⬝ᵥ (kerrMatrix M a (y 1) (y 2) *ᵥ p))
        + (p 0 - a * (1 - y 2 ^ 2) * p 3) ^ 2 * (q ⬝ᵥ (kerrMatrix M a (y 1) (y 2) *ᵥ q))
        + (1 - y 2 ^ 2) * kerrSigma a (y 1) (y 2)
          * ((q 0 - a * (1 - y 2 ^ 2) * q 3) * p 3 - (p 0 - a * (1 - y 2 ^ 2) * p 3) * q 3) ^ 2
        + kerrSigma a (y 1) (y 2)
          * ((q 0 - a * (1 - y 2 ^ 2) * q 3) * p 2 - (p 0 - a * (1 - y 2 ^ 2) * p 3) * q 2) ^ 2
          / (1 - y 2 ^ 2) := by
    rw [kerr_dot hS.ne' hs.ne', kerr_dot hS.ne' hs.ne', kerr_dot hS.ne' hs.ne']
    field_simp
    ring
  refine nonneg_of_mul_nonneg_right (key ▸ ?_) (mul_pos (mul_pos two_pos hP) hQ)
  have h1 := hp.1
  have h2 := hq.1
  positivity

/-- **Negative energies exist exactly in the ergosphere** (where `g_vv < 0`). -/
theorem exists_kerrEnergy_neg_iff (hy : y ∈ kerrDomain a) :
    (∃ p, IsFutureCausalKerr M a y p ∧ kerrEnergy M a y p < 0)
      ↔ kerrMatrix M a (y 1) (y 2) 0 0 < 0 := by
  constructor
  · rintro ⟨p, hp, hE⟩
    by_contra h
    rw [not_lt] at h
    have hξ : IsFutureCausalKerr M a y (Pi.single 0 1) := by
      refine ⟨?_, ?_, fun h0 => ?_⟩
      · simpa [Matrix.mulVec_single_one, single_one_dotProduct] using h
      · simp
      · simp at h0
    have := hξ.dot_nonneg hp hy
    rw [single_one_dotProduct] at this
    exact absurd this (not_le.2 hE)
  · intro h
    set g00 := kerrMatrix M a (y 1) (y 2) 0 0 with hg
    have e : g00 = 1 - 2 * M * y 1 / kerrSigma a (y 1) (y 2) := by simp [hg, kerrMatrix]
    refine ⟨![1, g00 / 2, 0, 0], ⟨le_of_eq ?_, ?_, fun h0 => ?_⟩, ?_⟩
    · simp [dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, e]
      ring
    · simp
    · simp at h0
    · have : kerrEnergy M a y ![1, g00 / 2, 0, 0] = g00 / 2 := by
        simp [kerrEnergy, dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, e]
        ring
      rw [this]
      linarith

/-- **Outside the horizon a particle of negative energy turns against the rotation**:
`a L < 0`. -/
theorem IsFutureCausalKerr.mul_kerrAngularMomentum_neg (hp : IsFutureCausalKerr M a y p)
    (hy : y ∈ kerrDomain a) (hM : 0 < M) (hr : 0 < y 1) (hD : 0 ≤ kerrDelta M a (y 1))
    (hE : kerrEnergy M a y p < 0) : a * kerrAngularMomentum M a y p < 0 := by
  have hS : 0 < kerrSigma a (y 1) (y 2) := hy.1
  have hs : 0 < 1 - y 2 ^ 2 := sub_pos.2 hy.2
  have hMr : 0 < M * y 1 := mul_pos hM hr
  have hA : 0 < kerrA M a (y 1) (y 2) := kerrA_pos hMr.le hS hy.2
  set ω := 2 * M * a * y 1 / kerrA M a (y 1) (y 2) with hω
  have hP : 1 - a * (1 - y 2 ^ 2) * ω
      = (y 1 ^ 2 + a ^ 2) * kerrSigma a (y 1) (y 2) / kerrA M a (y 1) (y 2) := by
    rw [hω, eq_div_iff hA.ne']
    field_simp
    unfold kerrA kerrSigma kerrDelta
    ring
  have hX : ω - a * (1 - a * (1 - y 2 ^ 2) * ω) / kerrSigma a (y 1) (y 2)
      = -(a * kerrDelta M a (y 1)) / kerrA M a (y 1) (y 2) := by
    rw [hP, hω]
    unfold kerrDelta
    field_simp
    ring
  have hr2 : 0 < y 1 ^ 2 + a ^ 2 := by positivity
  have hζ : IsFutureCausalKerr M a y ![1, 0, 0, ω] := by
    have hP0 : 0 < 1 - a * (1 - y 2 ^ 2) * ω := hP ▸ div_pos (mul_pos hr2 hS) hA
    refine ⟨?_, by simpa using hP0.le, fun h0 => absurd (by simpa using h0) hP0.ne'⟩
    have e : ![1, 0, 0, ω] ⬝ᵥ (kerrMatrix M a (y 1) (y 2) *ᵥ ![1, 0, 0, ω])
        = kerrDelta M a (y 1) * kerrSigma a (y 1) (y 2) / kerrA M a (y 1) (y 2) := by
      rw [kerr_norm hS.ne' hs.ne']
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hX, hP]
      have hA' : kerrA M a (y 1) (y 2)
          = (y 1 ^ 2 + a ^ 2) ^ 2 - kerrDelta M a (y 1) * a ^ 2 * (1 - y 2 ^ 2) := rfl
      field_simp
      rw [hA']
      ring
    rw [e]
    exact div_nonneg (mul_nonneg hD hS.le) hA.le
  have h := hζ.dot_nonneg hp hy
  have e : ![1, 0, 0, ω] ⬝ᵥ (kerrMatrix M a (y 1) (y 2) *ᵥ p)
      = kerrEnergy M a y p - ω * kerrAngularMomentum M a y p := by
    simp [dotProduct, Fin.sum_univ_four, kerrEnergy, kerrAngularMomentum]
  rw [e] at h
  have h1 : ω * kerrAngularMomentum M a y p < 0 := by linarith
  have h2 : ω * kerrAngularMomentum M a y p
      = 2 * (M * y 1) / kerrA M a (y 1) (y 2) * (a * kerrAngularMomentum M a y p) := by
    rw [hω]
    ring
  rw [h2] at h1
  exact neg_of_mul_neg_right h1 (div_nonneg (by positivity) hA.le)

/-- **At the horizon `E - Ω_H L ≥ 0`** for every future causal momentum. -/
theorem IsFutureCausalKerr.horizon_energy_sub_nonneg (hp : IsFutureCausalKerr M a y p)
    (hy : y ∈ kerrDomain a) (hD : kerrDelta M a (y 1) = 0) :
    0 ≤ kerrEnergy M a y p - kerrOmegaH a (y 1) * kerrAngularMomentum M a y p := by
  have hS : 0 < kerrSigma a (y 1) (y 2) := hy.1
  have hsymm : (kerrMatrix M a (y 1) (y 2))ᵀ = kerrMatrix M a (y 1) (y 2) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [kerrMatrix]
  have e : kerrEnergy M a y p - kerrOmegaH a (y 1) * kerrAngularMomentum M a y p
      = (kerrMatrix M a (y 1) (y 2) *ᵥ ![1, 0, 0, kerrOmegaH a (y 1)]) ⬝ᵥ p := by
    rw [← hsymm, Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
    simp [dotProduct, Fin.sum_univ_four, kerrEnergy, kerrAngularMomentum]
  rw [e, kerrMatrix_mulVec_generator hD hS.ne', single_dotProduct]
  have h1 := hp.radial_nonpos hy hD.le
  have h2 : 0 < y 1 ^ 2 + a ^ 2 := lt_of_le_of_ne (by positivity)
    (sq_add_sq_ne_zero_of_kerrSigma_ne_zero hS.ne').symm
  exact mul_nonneg_of_nonpos_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hS.le) h2.le) h1

/-- **Penrose's process** (`M = a = 1`, horizon at `r = 1`). At a point of the equatorial plane
inside the ergosphere, `r = 4/3`, a particle with momentum `p` splits into two pieces of light
with momenta `q` and `k`, `p = q + k`. The particle comes from far away (`ṙ < 0`, and its radial
potential is positive for all larger radii); `q` has negative energy and moves towards the horizon;
`k` leaves to infinity and has more energy than `p`. -/
theorem kerr_penrose_process :
    ∃ y p q k : Fin 4 → ℝ,
      y ∈ kerrDomain 1 ∧ y 1 = 4 / 3 ∧ y 2 = 0 ∧ kerrMatrix 1 1 (y 1) (y 2) 0 0 < 0 ∧ p = q + k
      ∧ (IsFutureCausalKerr 1 1 y p ∧ IsFutureCausalKerr 1 1 y q ∧ IsFutureCausalKerr 1 1 y k)
      ∧ (0 < p ⬝ᵥ (kerrMatrix 1 1 (y 1) (y 2) *ᵥ p)
          ∧ q ⬝ᵥ (kerrMatrix 1 1 (y 1) (y 2) *ᵥ q) = 0
          ∧ k ⬝ᵥ (kerrMatrix 1 1 (y 1) (y 2) *ᵥ k) = 0)
      ∧ (p 1 < 0 ∧ q 1 < 0 ∧ 0 < k 1)
      ∧ (kerrEnergy 1 1 y q < 0 ∧ kerrEnergy 1 1 y p < kerrEnergy 1 1 y k)
      ∧ (kerrEnergy 1 1 y p = 1133 ∧ kerrEnergy 1 1 y q = -21 ∧ kerrEnergy 1 1 y k = 1154)
      ∧ (∀ r, 4 / 3 ≤ r → 0 < kerrRadialPotential 1 1 (kerrEnergy 1 1 y p)
          (kerrAngularMomentum 1 1 y p) (p ⬝ᵥ (kerrMatrix 1 1 (y 1) (y 2) *ᵥ p)) r)
      ∧ (∀ r, 4 / 3 ≤ r → 0 < kerrRadialPotential 1 1 (kerrEnergy 1 1 y k)
          (kerrAngularMomentum 1 1 y k) 0 r)
      ∧ (∀ r, 1 ≤ r → r ≤ 4 / 3 → 0 < kerrRadialPotential 1 1 (kerrEnergy 1 1 y q)
          (kerrAngularMomentum 1 1 y q) 0 r) := by
  set y : Fin 4 → ℝ := ![0, 4 / 3, 0, 0] with hy
  set p : Fin 4 → ℝ := ![9042, -11, 0, 3762] with hp
  set q : Fin 4 → ℝ := ![78, -45, 0, -18] with hq
  set k : Fin 4 → ℝ := ![8964, 34, 0, 3780] with hk
  have hy1 : y 1 = 4 / 3 := by simp [hy]
  have hy2 : y 2 = 0 := by simp [hy]
  have npp : p ⬝ᵥ (kerrMatrix 1 1 (4 / 3) 0 *ᵥ p) = 743424 := by
    norm_num [hp, dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, kerrSigma, kerrDelta]
  have nqq : q ⬝ᵥ (kerrMatrix 1 1 (4 / 3) 0 *ᵥ q) = 0 := by
    norm_num [hq, dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, kerrSigma, kerrDelta]
  have nkk : k ⬝ᵥ (kerrMatrix 1 1 (4 / 3) 0 *ᵥ k) = 0 := by
    norm_num [hk, dotProduct, Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, kerrSigma, kerrDelta]
  have ep : kerrEnergy 1 1 y p = 1133 ∧ kerrAngularMomentum 1 1 y p = 2541 := by
    constructor <;> norm_num [kerrEnergy, kerrAngularMomentum, hy1, hy2, hp, dotProduct,
      Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, kerrSigma, kerrDelta]
  have eq : kerrEnergy 1 1 y q = -21 ∧ kerrAngularMomentum 1 1 y q = -149 := by
    constructor <;> norm_num [kerrEnergy, kerrAngularMomentum, hy1, hy2, hq, dotProduct,
      Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, kerrSigma, kerrDelta]
  have ek : kerrEnergy 1 1 y k = 1154 ∧ kerrAngularMomentum 1 1 y k = 2690 := by
    constructor <;> norm_num [kerrEnergy, kerrAngularMomentum, hy1, hy2, hk, dotProduct,
      Matrix.mulVec, Fin.sum_univ_four, kerrMatrix, kerrSigma, kerrDelta]
  have future : ∀ w : Fin 4 → ℝ, 0 ≤ w ⬝ᵥ (kerrMatrix 1 1 (4 / 3) 0 *ᵥ w) → 0 < w 0 - w 3 →
      IsFutureCausalKerr 1 1 y w := fun w h1 h2 => by
    have h3 : 0 < w 0 - 1 * (1 - y 2 ^ 2) * w 3 := by simpa [hy2] using h2
    exact ⟨by rwa [hy1, hy2], h3.le, fun h0 => absurd h0 h3.ne'⟩
  -- the three radial potentials, expanded at `r = 4/3`
  have V : ∀ (E L η r : ℝ), 0 < r → 0 < (E ^ 2 - η) * r ^ 3 + 2 * η * r ^ 2
      + (E ^ 2 - η - L ^ 2) * r + 2 * (L - E) ^ 2 → 0 < kerrRadialPotential 1 1 E L η r := by
    intro E L η r hr h
    have e : kerrRadialPotential 1 1 E L η r = ((E ^ 2 - η) * r ^ 3 + 2 * η * r ^ 2
        + (E ^ 2 - η - L ^ 2) * r + 2 * (L - E) ^ 2) / r ^ 3 := by
      unfold kerrRadialPotential
      field_simp
    rw [e]
    exact div_pos h (pow_pos hr 3)
  refine ⟨y, p, q, k, ⟨by simp [hy, kerrSigma], by simp [hy]⟩, hy1, hy2, ?_, ?_,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ⟨ep.1, eq.1, ek.1⟩, ?_, ?_, ?_⟩
  · norm_num [hy1, hy2, kerrMatrix, kerrSigma]
  · ext i
    fin_cases i <;> norm_num [hp, hq, hk]
  · exact future p (by rw [npp]; norm_num) (by norm_num [hp])
  · exact future q nqq.ge (by norm_num [hq])
  · exact future k nkk.ge (by norm_num [hk])
  · rw [hy1, hy2, npp, nqq, nkk]
    norm_num
  · norm_num [hp, hq, hk]
  · rw [eq.1, ep.1, ek.1]
    norm_num
  · intro r hr
    rw [ep.1, ep.2, hy1, hy2, npp]
    refine V _ _ _ _ (by linarith) ?_
    obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ r = 4 / 3 + t := ⟨r - 4 / 3, by linarith, by ring⟩
    ring_nf
    positivity
  · intro r hr
    rw [ek.1, ek.2]
    refine V _ _ _ _ (by linarith) ?_
    obtain ⟨t, ht, rfl⟩ : ∃ t, 0 ≤ t ∧ r = 4 / 3 + t := ⟨r - 4 / 3, by linarith, by ring⟩
    ring_nf
    positivity
  · intro r h1 h2
    rw [eq.1, eq.2]
    refine V _ _ _ _ (by linarith) ?_
    obtain ⟨t, ht, ht', rfl⟩ : ∃ t, 0 ≤ t ∧ t ≤ 1 / 3 ∧ r = 4 / 3 - t :=
      ⟨4 / 3 - r, by linarith, by linarith, by ring⟩
    have h3 : t ^ 3 ≤ (1 / 3) ^ 3 := by gcongr
    ring_nf
    nlinarith [sq_nonneg t]

end PhysicsMath.Relativity.BlackHoles
