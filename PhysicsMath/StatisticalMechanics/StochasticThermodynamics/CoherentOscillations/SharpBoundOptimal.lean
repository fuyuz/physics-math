module

public import PhysicsMath.Mathematics.CycleSteps
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.RingOfBondAffinities
public import PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SharpBoundEveryRing

/-!
# The price of a clock is the best bound

For every oscillating mode of every ring of `N` states there is a `k` with `3 ≤ k ≤ N` and
`λ_R ≥ 2k sin² (π/k) J coth (A/2k)` (`SharpBoundEveryRing.lean`). Here it is shown that this bound
cannot be improved in terms of `N`, `J` and `A`: for given `N`, `J > 0` and `A > 0`

  **`inf λ_R = min_{3 ≤ k ≤ N} 2k sin² (π/k) J coth (A/2k)`**,

where the infimum is over all oscillating modes of all rings of `N` states with the current `J` and
the affinity `A`.

For the number `k` take a uniform ring of `k` states and put `N - k` further states into one of its
bonds. If their stationary probabilities are very small, the current runs through them without delay
and the ring behaves as a ring of `k` states. In the limit, where these probabilities vanish, the
mode is known explicitly. The ring with positive probabilities has a mode nearby, because the slope
of its discriminant at zero is fixed by the current and the affinity, and a polynomial with a given
slope at a zero has another zero wherever its value is small enough.

The result was not found in the literature in a search in January 2027.

Not covered: whether the infimum is attained if the minimum belongs to a `k < N`. For `k = N` the
uniform ring attains it (`SharpUniformRing.lean`).

## Physical assumptions
The system is a Markov jump process on a single cycle with arbitrary positive rates, in its
stationary state.

## Main definitions
- `SingleCycle.continuedMode`: a mode of `k` states, continued over states without probability

## Main results
- `SingleCycle.exists_ring_of_degenerate`: a mode of a ring in which some states have no probability
  is a limit of modes of rings with positive rates
- `SingleCycle.exists_ring_near_uniform`: **a ring of `N` states can imitate a uniform ring of
  `k ≤ N` states**
- `SingleCycle.exists_ring_lt_sharp_bound`: every one of the numbers is approached
- `SingleCycle.isGLB_decayRate`: **the infimum of `λ_R` for a given current and affinity**

## References
- L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical
  oscillations*, Phys. Rev. E **106**, 014106 (2022)
- A. C. Barato, U. Seifert, *Coherence of biochemical oscillations is bounded by driving force and
  network topology*, Phys. Rev. E **95**, 062409 (2017)
-/

@[expose] public section

open Filter Finset Polynomial Topology

namespace PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle

open Mathematics

variable {N : ℕ} [NeZero N] {J : ℝ} {p α : ZMod N → ℝ}

/-- **States without probability.** Let `p i ≥ 0` be probabilities, some of which may vanish, and
let `u` solve the equation of a mode with the exponent `lam ≠ 0` for the variables `v i / p i`. Then
there are rings with the same current and the same bond affinities, and with positive rates, that
have a mode with an exponent as close to `lam` as one likes. -/
theorem exists_ring_of_degenerate (hN : 3 ≤ N) (hJ : 0 < J) (hα : ∀ i, 0 < α i)
    (hp : ∀ i, 0 ≤ p i) (hsum : ∑ i, p i = 1) {lam : ℂ} (hlam : lam ≠ 0) {u : ZMod N → ℂ}
    (hu : u ≠ 0) (h : ∀ i, (forwardFlux J (α i) * u i - backwardFlux J (α i) * u (i + 1))
      - (forwardFlux J (α (i + 1)) * u (i + 1) - backwardFlux J (α (i + 1)) * u (i + 1 + 1))
        = lam * p (i + 1) * u (i + 1)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : SingleCycle N) (z : ℂ) (v : ZMod N → ℂ), S.current = J ∧ S.affinity = ∑ i, α i
      ∧ IsRelaxationMode S.rates z v ∧ ‖z - lam‖ < δ := by
  have hN0 : (0 : ℝ) < N := Nat.cast_pos.2 (NeZero.pos N)
  have h0 : (bondMatrix J p α lam).det = 0 := by
    refine Matrix.exists_mulVec_eq_zero_iff.1 ⟨u, hu, funext fun i => ?_⟩
    have h1 := cyclicTridiagonal_mulVec hN
      (fun i => lam * p i + forwardFlux J (α i) + backwardFlux J (α (i - 1)))
      (fun i => -(backwardFlux J (α i) : ℂ)) (fun i => -(forwardFlux J (α i) : ℂ)) (i - 1) u
    have h2 := h (i - 1)
    rw [sub_add_cancel] at h1 h2
    rw [bondMatrix, h1, Pi.zero_apply]
    linear_combination -h2
  -- positive probabilities near `p`
  set P : ℝ → ZMod N → ℝ := fun s i => (1 - s) * p i + s * (1 / N) with hP
  have hP1 : ∀ s, ∑ i, P s i = 1 := fun s => by
    simp only [hP]
    rw [sum_add_distrib, ← mul_sum, hsum, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    field_simp
    ring
  have hdet : Continuous fun s => ‖(bondMatrix J (P s) α lam).det‖ := by
    refine (Continuous.matrix_det (continuous_matrix fun i j => ?_)).norm
    simp only [bondMatrix, cyclicTridiagonal_apply, hP]
    split_ifs <;> fun_prop
  have hP0 : P 0 = p := funext fun i => by simp [hP]
  set b := (∏ i, forwardFlux J (α i) - ∏ i, backwardFlux J (α i)) / J with hb
  have hb0 : 0 < b := by
    refine div_pos (sub_pos.2 (prod_lt_prod_of_nonempty₀ (fun i _ => backwardFlux_pos hJ (hα i))
      (fun i _ => ?_) univ_nonempty)) hJ
    linarith [forwardFlux_sub (J := J) (hα i)]
  have hbound : 0 < ‖lam‖ * ((δ / (‖lam‖ + δ)) ^ N * b) := by
    have := norm_pos_iff.2 hlam
    positivity
  have hev := (hdet.tendsto 0).eventually_lt_const (by rwa [hP0, h0, norm_zero])
  obtain ⟨s, hs, hs0, hs1⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (Ioc_mem_nhdsGT (zero_lt_one' ℝ))).exists
  have hpos : ∀ i, 0 < P s i := fun i =>
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hs1) (hp i)) (by positivity)
  set S := ofBonds hN hJ hpos hα with hS
  set f : ℂ[X] := C ((∏ i, P s i : ℝ) : ℂ) * (S.discriminant.map (algebraMap ℝ ℂ)
    - C (aeval (0 : ℂ) S.discriminant)) with hf
  have hf1 : ∀ x, f.eval x = (bondMatrix J (P s) α x).det := fun x => by
    rw [← prod_mul_discriminant_sub hN hJ hpos hα, hf, eval_mul, eval_C, eval_sub, eval_C,
      eval_map_algebraMap]
  have hf2 : f.derivative.eval 0 = b := by
    rw [hf, derivative_C_mul, derivative_sub, derivative_C, sub_zero, derivative_map, eval_mul,
      eval_C, eval_map_algebraMap, hb, ← prod_mul_derivative_discriminant hN hJ hpos hα (hP1 s),
      ← Complex.ofReal_zero, ← Complex.coe_algebraMap, aeval_algebraMap_apply, coe_aeval_eq_eval,
      map_mul]
  obtain ⟨z, hz, hzδ⟩ := exists_root_near_of_lt (f := f) (n := N) (w := lam) (by
      refine (natDegree_C_mul_le _ _).trans ?_
      rw [natDegree_sub_C, natDegree_map, S.natDegree_discriminant])
    (by rw [hf, eval_mul, eval_sub, eval_C, eval_C, eval_map_algebraMap, sub_self, mul_zero]) hδ
    (by rwa [hf1, hf2, Complex.norm_real, Real.norm_of_nonneg hb0.le])
  obtain ⟨v, hv⟩ := S.exists_mode_iff_aeval_discriminant.2 (sub_eq_zero.1 (by
    rw [hf1, ← prod_mul_discriminant_sub hN hJ hpos hα] at hz
    exact (mul_eq_zero.1 hz).resolve_left
      (Complex.ofReal_ne_zero.2 (prod_pos fun i _ => hpos i).ne')))
  exact ⟨S, z, v, current_ofBonds hN hJ hpos hα (hP1 s), affinity_ofBonds hN hJ hpos hα (hP1 s), hv,
    hzδ⟩

/-- The mode of a uniform ring of `k` states, continued over `N - k` states without probability. The
flux through them is constant. -/
noncomputable def continuedMode (k : ℕ) (ω h : ℂ) (x : ℝ) (n : ℕ) : ℂ :=
  if n < k then ω ^ n else h + Real.exp ((n + 1 - k : ℕ) * x) * (ω ^ (k - 1) - h)

omit [NeZero N] in
/-- The flux of this mode over the bond from `n` to `n + 1`. The affinity of a bond is `a` between
the `k` states and `x` elsewhere. -/
theorem flux_continuedMode {k : ℕ} (hk : k ≠ 0) {a x : ℝ} (hx : 0 < x) {ω h : ℂ}
    (hh : J * h = ω ^ (k - 1) * (forwardFlux J a - backwardFlux J a * ω)) (n : ℕ) :
    forwardFlux J (if n + 1 < k then a else x) * continuedMode k ω h x n
      - backwardFlux J (if n + 1 < k then a else x) * continuedMode k ω h x (n + 1)
        = ω ^ min n (k - 1) * (forwardFlux J a - backwardFlux J a * ω) := by
  rcases lt_or_ge (n + 1) k with h1 | h1
  · rw [ite_eq_left h1, continuedMode, continuedMode, ite_eq_left h1,
      ite_eq_left (n.lt_succ_self.trans h1), min_eq_left (by omega)]
    ring
  have e1 : continuedMode k ω h x n
      = h + Real.exp ((n + 1 - k : ℕ) * x) * (ω ^ (k - 1) - h) := by
    rw [continuedMode]
    split_ifs with h2
    · obtain rfl : k = n + 1 := by omega
      simp
    · rfl
  have e2 : continuedMode k ω h x (n + 1)
      = h + Real.exp ((n + 1 - k : ℕ) * x) * Real.exp x * (ω ^ (k - 1) - h) := by
    rw [continuedMode, ite_eq_right h1.not_gt, ← Complex.ofReal_mul, ← Real.exp_add,
      show n + 1 + 1 - k = (n + 1 - k) + 1 by omega]
    push_cast
    ring_nf
  have e3 : (forwardFlux J x : ℂ) - backwardFlux J x = J := by
    rw [← Complex.ofReal_sub, forwardFlux_sub hx]
  have e4 : (forwardFlux J x : ℂ) = Real.exp x * backwardFlux J x := by
    rw [← Complex.ofReal_mul, ← forwardFlux_eq]
  rw [ite_eq_right h1.not_gt, e1, e2, min_eq_right (by omega), ← hh]
  linear_combination h * e3 + Real.exp ((n + 1 - k : ℕ) * x) * (ω ^ (k - 1) - h) * e4

omit [NeZero N] in
/-- After `k + l` bonds this mode returns to its first value, if `l + 1` bonds have the affinity
`a / (l + 1)`. -/
theorem continuedMode_add (hJ : 0 < J) {k : ℕ} (hk : k ≠ 0) {a : ℝ} (ha : 0 < a) {ω h : ℂ}
    (hω : ω ^ k = 1)
    (hh : J * h = ω ^ (k - 1) * (forwardFlux J a - backwardFlux J a * ω)) (l : ℕ) :
    continuedMode k ω h (a / (l + 1)) (k + l) = 1 := by
  have hωk : ω ^ (k - 1) * ω = 1 := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hω]
  have e1 : (k + l + 1 - k : ℕ) * (a / (l + 1)) = a := by
    rw [show k + l + 1 - k = l + 1 by omega]
    push_cast
    field_simp
  have e2 : (backwardFlux J a : ℂ) * (Real.exp a - 1) = J := by
    have h1 := forwardFlux_sub (J := J) ha
    rw [forwardFlux_eq] at h1
    have h2 := congrArg Complex.ofReal h1
    push_cast at h2 ⊢
    linear_combination h2
  have e3 : (forwardFlux J a : ℂ) = Real.exp a * backwardFlux J a := by
    rw [← Complex.ofReal_mul, ← forwardFlux_eq]
  rw [continuedMode, ite_eq_right (by omega), e1]
  refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hJ.ne') ?_
  rw [e3] at hh
  linear_combination (1 - Real.exp a : ℂ) * hh + J * hωk + ω ^ (k - 1) * (ω - Real.exp a) * e2

/-- A sum over `ZMod N` of a function of the representative. -/
private theorem sum_val (f : ℕ → ℝ) : ∑ i : ZMod N, f i.val = ∑ n ∈ range N, f n := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne N)
  exact Fin.sum_univ_eq_sum_range f (n + 1)

/-- If the right neighbour is the state `0`, then the state is the last one. -/
private theorem val_add_one_eq {i : ZMod N} (h : (i + 1).val = 0) : i.val + 1 = N := by
  have h1 : ((i.val + 1 : ℕ) : ZMod N) = 0 := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_one, (ZMod.val_eq_zero _).1 h]
  exact le_antisymm (ZMod.val_lt i)
    (Nat.le_of_dvd i.val.succ_pos ((ZMod.natCast_eq_zero_iff _ _).1 h1))

/-- **A ring of `N` states can be as close as one likes to a uniform ring of `k ≤ N` states** with
the affinity `a` of every bond: for every `k`-th root of unity `ω` it has a mode with an exponent
near `k (ω⁻¹ - 1) (F - G ω)`, where `F` and `G` are the fluxes over a bond. -/
theorem exists_ring_near_uniform (hN : 3 ≤ N) (hJ : 0 < J) {k : ℕ} (hk : k ≠ 0) (hkN : k ≤ N)
    {a : ℝ} (ha : 0 < a) {ω lam : ℂ} (hω : ω ^ k = 1) (hlam : lam ≠ 0)
    (h : lam = k * ((ω ^ (k - 1) - 1) * (forwardFlux J a - backwardFlux J a * ω)))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : SingleCycle N) (z : ℂ) (v : ZMod N → ℂ), S.current = J ∧ S.affinity = k * a
      ∧ IsRelaxationMode S.rates z v ∧ ‖z - lam‖ < δ := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hkN
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have hωk : ω ^ (k - 1) * ω = 1 := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hω]
  obtain ⟨w, hw⟩ : ∃ w, J * w = ω ^ (k - 1) * (forwardFlux J a - backwardFlux J a * ω) :=
    ⟨_, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hJ.ne')⟩
  have hgN := continuedMode_add hJ hk ha hω hw l
  set x := a / (l + 1) with hx
  have hx0 : 0 < x := by positivity
  have hflux := flux_continuedMode hk hx0 hw
  set g := continuedMode k ω w x with hg
  have hg0 : g 0 = 1 := by rw [hg, continuedMode, ite_eq_left (by omega), pow_zero]
  rw [← hg0] at hgN
  have hαsum : ∑ i : ZMod (k + l), (if i.val + 1 < k then a else x) = k * a := by
    rw [sum_val fun n => if n + 1 < k then a else x, show k + l = (k - 1) + (l + 1) by omega,
      sum_range_add, sum_congr rfl fun n hn => ite_eq_left (by have := mem_range.1 hn; omega),
      sum_congr rfl fun n _ => ite_eq_right (by omega), sum_const, sum_const, card_range,
      card_range, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pred (by omega), hx]
    push_cast
    field_simp
    ring
  have hpsum : ∑ i : ZMod (k + l), (if i.val < k then 1 / (k : ℝ) else 0) = 1 := by
    rw [sum_val fun n => if n < k then 1 / (k : ℝ) else 0, sum_range_add,
      sum_congr rfl fun n hn => ite_eq_left (mem_range.1 hn),
      sum_congr rfl fun n _ => ite_eq_right (by omega), sum_const, sum_const_zero, card_range,
      nsmul_eq_mul, add_zero, mul_one_div_cancel hk0]
  refine (exists_ring_of_degenerate hN hJ
    (α := fun i : ZMod (k + l) => if i.val + 1 < k then a else x)
    (p := fun i => if i.val < k then 1 / (k : ℝ) else 0) (u := fun i => g i.val)
    (fun i => by split_ifs <;> assumption) (fun i => by split_ifs <;> positivity) hpsum hlam
    (fun h0 => one_ne_zero (hg0.symm.trans (by simpa using congrFun h0 0))) (fun i => ?_) hδ).imp
      fun S ⟨z, v, h1, h2, h3, h4⟩ => ⟨z, v, h1, h2.trans hαsum, h3, h4⟩
  have f1 := hflux i.val
  have f2 := hflux (i + 1).val
  rw [← apply_val_add_one hgN i] at f1
  rw [← apply_val_add_one hgN (i + 1)] at f2
  rw [f1, f2]
  rcases eq_or_ne (i + 1).val 0 with h0 | h0
  · have hi := val_add_one_eq h0
    rw [h0, min_eq_right (by omega), Nat.zero_min, pow_zero, ite_eq_left (by omega), hg0, h]
    push_cast
    field_simp
  have hi := val_sub_one (r := i + 1) fun h1 => h0 (by rw [h1, ZMod.val_zero])
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero h0
  rw [add_sub_cancel_right, hn, Nat.succ_sub_one] at hi
  rw [hi, hn, Nat.succ_eq_add_one]
  split_ifs with h5
  · rw [min_eq_left (by omega), min_eq_left (by omega), hg, continuedMode, ite_eq_left h5, h]
    push_cast
    field_simp
    linear_combination -(ω ^ n * (forwardFlux J a - backwardFlux J a * ω)) * hωk
  · rw [min_eq_right (by omega), min_eq_right (by omega)]
    simp

/-- **The price of a clock is the best bound**: for every `k` with `3 ≤ k ≤ N`, every current
`J > 0` and every affinity `A > 0` there are rings of `N` states with this current and this affinity
and with an oscillating mode for which `λ_R` is as close to `2k sin² (π/k) J coth (A/2k)` as one
likes. -/
theorem exists_ring_lt_sharp_bound {k : ℕ} (hk : 3 ≤ k) (hkN : k ≤ N) (hJ : 0 < J) {A : ℝ}
    (hA : 0 < A) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : SingleCycle N) (lam : ℂ) (v : ZMod N → ℂ), S.current = J ∧ S.affinity = A
      ∧ IsRelaxationMode S.rates lam v ∧ lam.im ≠ 0
      ∧ -lam.re < 2 * k * Real.sin (Real.pi / k) ^ 2 * (J / Real.tanh (A / (2 * k))) + ε := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.2 (by omega)
  have ha : 0 < A / k := by positivity
  set θ := 2 * Real.pi / k with hθ
  have hsin : 0 < Real.sin θ := by
    refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
    have : (3 : ℝ) ≤ k := by exact_mod_cast hk
    rw [hθ, div_lt_iff₀ hk0, mul_comm]
    exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  set ω : ℂ := ⟨Real.cos θ, Real.sin θ⟩ with hω
  have hωk : ω ^ k = 1 := by
    have h1 : ω = Complex.exp (θ * Complex.I) := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      exact (Complex.mk_eq_add_mul_I _ _)
    rw [h1, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff]
    refine ⟨1, ?_⟩
    rw [hθ]
    push_cast
    field_simp
  have hωinv : ω ^ (k - 1) = ⟨Real.cos θ, -Real.sin θ⟩ := by
    have h1 : ω ^ (k - 1) * ω = 1 := by rw [← pow_succ, Nat.sub_add_cancel (by omega), hωk]
    have h2 : (⟨Real.cos θ, -Real.sin θ⟩ : ℂ) * ω = 1 := by
      apply Complex.ext
      · simp only [hω, Complex.mul_re, Complex.one_re]
        linear_combination Real.sin_sq_add_cos_sq θ
      · simp only [hω, Complex.mul_im, Complex.one_im]
        ring
    exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h1) (h1.trans h2.symm)
  set F := forwardFlux J (A / k)
  set G := backwardFlux J (A / k)
  have hFG : F - G = J := forwardFlux_sub ha
  set lam₀ : ℂ := k * ((ω ^ (k - 1) - 1) * (F - G * ω)) with hlam₀
  have hre : lam₀.re = -(2 * k * Real.sin (Real.pi / k) ^ 2 * (J / Real.tanh (A / (2 * k)))) := by
    have h1 : J / Real.tanh (A / (2 * k)) = F + G := by
      rw [forwardFlux_add ha, div_div, mul_comm]
    have h2 : Real.cos θ = 1 - 2 * Real.sin (Real.pi / k) ^ 2 := by
      rw [hθ, mul_div_assoc, Real.cos_two_mul, Real.cos_sq']
      ring
    rw [h1, hlam₀, hωinv]
    simp only [hω, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linear_combination k * (F + G) * h2 - k * G * Real.sin_sq_add_cos_sq θ
  have him : lam₀.im = -(k * J * Real.sin θ) := by
    rw [hlam₀, hωinv]
    simp only [hω, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.natCast_re, Complex.natCast_im, Complex.one_re, Complex.one_im, Complex.ofReal_re,
      Complex.ofReal_im]
    linear_combination -(k * Real.sin θ) * hFG
  have him0 : 0 < |lam₀.im| := by
    rw [him, abs_neg]
    positivity
  obtain ⟨S, z, v, h1, h2, h3, h4⟩ := exists_ring_near_uniform (N := N) (hk.trans hkN) hJ
    (by omega) hkN ha hωk (fun h => him0.ne' (by rw [h, Complex.zero_im, abs_zero])) hlam₀
    (lt_min hε him0)
  have h5 := (Complex.abs_re_le_norm _).trans_lt h4
  have h6 := (Complex.abs_im_le_norm _).trans_lt h4
  refine ⟨S, z, v, h1, h2.trans (mul_div_cancel₀ _ hk0.ne'), h3, fun h => ?_, ?_⟩
  · rw [Complex.sub_im, h, zero_sub, abs_neg] at h6
    exact (h6.trans_le (min_le_right _ _)).false
  · rw [Complex.sub_re, hre] at h5
    linarith [(abs_lt.1 (h5.trans_le (min_le_left _ _))).1]

/-- **The price of a clock.** For a given current `J > 0` and a given affinity `A > 0` the infimum
of the decay rates `λ_R` of the oscillating modes of all rings of `N` states is the smallest one of
the numbers `2k sin² (π/k) J coth (A/2k)` with `3 ≤ k ≤ N`. -/
theorem isGLB_decayRate (hN : 3 ≤ N) (hJ : 0 < J) {A : ℝ} (hA : 0 < A) :
    IsGLB {r | ∃ (S : SingleCycle N) (lam : ℂ) (v : ZMod N → ℂ), S.current = J ∧ S.affinity = A
        ∧ IsRelaxationMode S.rates lam v ∧ lam.im ≠ 0 ∧ -lam.re = r}
      ((Icc 3 N).inf' (nonempty_Icc.2 hN) fun k : ℕ =>
        2 * k * Real.sin (Real.pi / k) ^ 2 * (J / Real.tanh (A / (2 * k)))) := by
  constructor
  · rintro r ⟨S, lam, v, rfl, rfl, h, him, rfl⟩
    obtain ⟨k, h3, hk, hle⟩ := S.exists_sharp_bound h him
    exact (inf'_le _ (mem_Icc.2 ⟨h3, hk⟩)).trans hle
  · intro m hm
    refine le_inf' _ _ fun k hk => le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨S, lam, v, h1, h2, h3, h4, h5⟩ :=
      exists_ring_lt_sharp_bound (mem_Icc.1 hk).1 (mem_Icc.1 hk).2 hJ hA hε
    exact (hm ⟨S, lam, v, h1, h2, h3, h4, rfl⟩).trans_lt h5

end PhysicsMath.StatisticalMechanics.StochasticThermodynamics.CoherentOscillations.SingleCycle
