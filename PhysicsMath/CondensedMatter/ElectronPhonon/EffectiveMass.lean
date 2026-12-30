module

public import Mathlib.Analysis.Convex.Function
public import PhysicsMath.CondensedMatter.ElectronPhonon.Polaron

/-!
# The polaron is not lighter than the electron

The energy of a given state depends on the total momentum `P` as `P²/(2m)` plus a term that is
linear in `P` and a constant. So the lowest energy minus `P²/(2m)` is an infimum of affine
functions: **`E(P) - P²/(2m)` is concave**. Hence `E(P) + E(-P) ≤ 2 E(0) + P²/m`, and if the energy
of a polaron of small momentum is at least `E(0) + P²/(2M)` up to terms of higher order, then
`M ≥ m`.

## Physical input
Fröhlich's Hamiltonian at total momentum `P` (`Polaron.lean`), for finitely many modes. No new
postulate. `ħ = 1`. That `E(P)` is the dispersion of a particle, with a mass `M`, is not claimed.

## Main results
- `concaveOn_polaronGroundEnergy`: `E(P) - P²/(2m)` is concave
- `polaronGroundEnergy_add_neg_le`: `E(P) + E(-P) ≤ 2 E(0) + P²/m`
- `mass_le_of_dispersion`: **`M ≥ m`**

## Not covered
The existence of the effective mass, that is of the second derivative of `E` at `P = 0`.

## References
- E. H. Lieb, K. Yamazaki, *Ground-State Energy and Effective Mass of the Polaron*,
  Phys. Rev. 111, 728 (1958)
-/

@[expose] public section

open Filter
open scoped InnerProductSpace Topology

namespace PhysicsMath.CondensedMatter.ElectronPhonon

variable {κ ι : Type*} [DecidableEq κ] [Fintype κ] [Fintype ι]

/-- The energy minus `P²/(2m)` is affine in `P`, for a fixed state. -/
theorem BosonModes.polaronEnergy_sub_affine {D : Type*} [NormedAddCommGroup D]
    [InnerProductSpace ℂ D] (M : BosonModes κ D) (k : κ → EuclideanSpace ℝ ι) (m : ℝ)
    (ω v : κ → ℝ) {ψ : D} (hψ : ‖ψ‖ = 1) (P Q : EuclideanSpace ℝ ι) {s t : ℝ} (hst : s + t = 1) :
    M.polaronEnergy k m ω v (s • P + t • Q) ψ - ‖s • P + t • Q‖ ^ 2 / (2 * m)
      = s * (M.polaronEnergy k m ω v P ψ - ‖P‖ ^ 2 / (2 * m))
        + t * (M.polaronEnergy k m ω v Q ψ - ‖Q‖ ^ 2 / (2 * m)) := by
  have key : ∀ R : EuclideanSpace ℝ ι, ∑ i, ‖M.electronMomentum k R i ψ‖ ^ 2
      = ‖R‖ ^ 2 - 2 * ∑ i, R i * (⟪ψ, M.phononMomentum k i ψ⟫_ℂ).re
        + ∑ i, ‖M.phononMomentum k i ψ‖ ^ 2 := by
    intro R
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [electronMomentum_apply, @norm_sub_sq ℂ, inner_smul_left, Complex.conj_ofReal,
      RCLike.re_to_complex, Complex.re_ofReal_mul, norm_smul, Complex.norm_real, hψ, mul_one,
      Real.norm_eq_abs, sq_abs]
  have hlin : ∑ i, (s • P + t • Q) i * (⟪ψ, M.phononMomentum k i ψ⟫_ℂ).re
      = s * ∑ i, P i * (⟪ψ, M.phononMomentum k i ψ⟫_ℂ).re
        + t * ∑ i, Q i * (⟪ψ, M.phononMomentum k i ψ⟫_ℂ).re := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  simp only [polaronEnergy, key, hlin]
  have ht : t = 1 - s := by linarith
  subst ht
  ring

variable {m : ℝ} {ω v : κ → ℝ} {k : κ → EuclideanSpace ℝ ι}

/-- **`E(P) - P²/(2m)` is concave.** -/
theorem concaveOn_polaronGroundEnergy (hm : 0 < m) (hω : ∀ j, 0 < ω j) :
    ConcaveOn ℝ Set.univ fun P => polaronGroundEnergy m ω v k P - ‖P‖ ^ 2 / (2 * m) := by
  refine ⟨convex_univ, fun P _ Q _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  rw [le_sub_iff_add_le]
  refine le_polaronGroundEnergy fun ψ hψ => ?_
  have h := (numberModes κ).polaronEnergy_sub_affine k m ω v hψ P Q hst
  have h1 := mul_le_mul_of_nonneg_left
    (sub_le_sub_right (polaronGroundEnergy_le (v := v) (k := k) (P := P) hm hω hψ)
      (‖P‖ ^ 2 / (2 * m))) hs
  have h2 := mul_le_mul_of_nonneg_left
    (sub_le_sub_right (polaronGroundEnergy_le (v := v) (k := k) (P := Q) hm hω hψ)
      (‖Q‖ ^ 2 / (2 * m))) ht
  linarith

/-- `E(P) + E(-P) ≤ 2 E(0) + P²/m`. -/
theorem polaronGroundEnergy_add_neg_le (hm : 0 < m) (hω : ∀ j, 0 < ω j)
    (P : EuclideanSpace ℝ ι) :
    polaronGroundEnergy m ω v k P + polaronGroundEnergy m ω v k (-P)
      ≤ 2 * polaronGroundEnergy m ω v k 0 + ‖P‖ ^ 2 / m := by
  have h := (concaveOn_polaronGroundEnergy (v := v) (k := k) hm hω).2 (Set.mem_univ P)
    (Set.mem_univ (-P)) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have h0 : (1 / 2 : ℝ) • P + (1 / 2 : ℝ) • -P = 0 := by
    rw [smul_neg, add_neg_cancel]
  simp only [h0, norm_neg, norm_zero, smul_eq_mul] at h
  have e : ‖P‖ ^ 2 / m = 2 * (‖P‖ ^ 2 / (2 * m)) := by
    have := hm.ne'
    field_simp
  rw [e]
  have h' : (0 : ℝ) ^ 2 / (2 * m) = 0 := by rw [zero_pow two_ne_zero, zero_div]
  rw [h', sub_zero] at h
  linarith

/-- **The polaron is not lighter than the electron**: if the lowest energy at small momentum is at
least `E(0) + P²/(2M)` up to `o(P²)`, then `M ≥ m`. -/
theorem mass_le_of_dispersion [Nonempty ι] (hm : 0 < m) (hω : ∀ j, 0 < ω j) {M : ℝ} (hM : 0 < M)
    (h : ∀ ε > 0, ∀ᶠ P : EuclideanSpace ℝ ι in 𝓝 0,
      polaronGroundEnergy m ω v k 0 + ‖P‖ ^ 2 / (2 * M) - ε * ‖P‖ ^ 2
        ≤ polaronGroundEnergy m ω v k P) : m ≤ M := by
  have key : ∀ ε > 0, 1 / M - 2 * ε ≤ 1 / m := by
    intro ε hε
    have hneg : Tendsto (fun P : EuclideanSpace ℝ ι => -P) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg (G := EuclideanSpace ℝ ι)).tendsto 0
    have h2 := (h ε hε).and (hneg.eventually (h ε hε))
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h2
    obtain ⟨i⟩ := ‹Nonempty ι›
    classical
    set P : EuclideanSpace ℝ ι := EuclideanSpace.single i (r / 2) with hP
    have hn : ‖P‖ = r / 2 := by
      rw [hP, PiLp.norm_single, Real.norm_of_nonneg (by positivity)]
    have hd : dist P 0 < r := by
      rw [dist_zero_right, hn]
      linarith
    obtain ⟨h3, h4⟩ := hball hd
    rw [norm_neg] at h4
    have h5 := polaronGroundEnergy_add_neg_le (v := v) (k := k) hm hω P
    have hp : 0 < ‖P‖ ^ 2 := pow_pos (hn ▸ by positivity) 2
    have h6 : (1 / M - 2 * ε) * ‖P‖ ^ 2 ≤ 1 / m * ‖P‖ ^ 2 := by
      have e : (1 / M - 2 * ε) * ‖P‖ ^ 2 = 2 * (‖P‖ ^ 2 / (2 * M)) - 2 * (ε * ‖P‖ ^ 2) := by
        have := hM.ne'
        field_simp
      have e' : 1 / m * ‖P‖ ^ 2 = ‖P‖ ^ 2 / m := by ring
      rw [e, e']
      linarith
    exact le_of_mul_le_mul_right h6 hp
  have h1 : 1 / M ≤ 1 / m := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (ε / 2) (by positivity)
    linarith
  exact (one_div_le_one_div hM hm).1 h1

end PhysicsMath.CondensedMatter.ElectronPhonon
