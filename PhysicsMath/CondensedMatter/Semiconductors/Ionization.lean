module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import PhysicsMath.CondensedMatter.Semiconductors.Dopants
public import PhysicsMath.CondensedMatter.Semiconductors.ParabolicBands

/-!
# Fully ionized dopants and the freeze-out of carriers

**All dopants ionized** (warm crystals): with Boltzmann's values, `n - p = N = N_d - N_a` and
`n p = n_i²`, so `n = N/2 + √(N²/4 + n_i²)`; the density of the minority carriers falls like
`n_i²/N`. With `sinh u_b = N/(2 n_i)` this is `n = n_i e^{u_b}`, `p = n_i e^{-u_b}`.

**Freeze-out** (cold crystals, holes neglected): the electrons return to the donors. With
`K = ½ N_c e^{-E_b/T}`, `E_b = E_c - E_d` the binding energy,

`n (n + N_a)/(N_d - N_a - n) = K`.

Without acceptors `n → √(N_d K)`: the density is activated with **half** the binding energy. With
acceptors `0 < N_a < N_d`, `n → K (N_d - N_a)/N_a`: with the **full** binding energy.

## Physical assumptions
- Those of `Carriers.lean` and `Dopants.lean`; Boltzmann's values for the densities of the bands.
- For the freeze-out: holes are neglected, and the acceptors are all ionized (their levels lie far
  below the chemical potential): approximations.

## Main results
- `boltzmann_neutrality_iff`, `existsUnique_boltzmann_neutrality`: the densities of a crystal with
  ionized dopants
- `boltzmannElectronDensity_eq_intrinsic_mul_exp`: `n = n_i e^{u_b}`, `p = n_i e^{-u_b}`
- `tendsto_minority`: `p N/n_i² → 1`
- `freezeOut_iff`, `existsUnique_freezeOut`: the density of electrons at low temperature
- `tendsto_freezeOutDensity_uncompensated`, `tendsto_freezeOutDensity_compensated`,
  `tendsto_freezeOutDensity_atTop`

## References
- A. H. Wilson, *The theory of electronic semi-conductors*, Proc. R. Soc. Lond. A **133**, 458
  (1931)
- W. Shockley, *The Theory of p-n Junctions in Semiconductors and p-n Junction Transistors*, Bell
  Syst. Tech. J. **28**, 435 (1949)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real Filter Set
open scoped Topology

/-! ### All dopants ionized -/

/-- The density of electrons `N/2 + √(N²/4 + n_i²)` in a crystal with the net density `N` of
ionized donors. -/
noncomputable def majorityDensity (N ni : ℝ) : ℝ := N / 2 + √(N ^ 2 / 4 + ni ^ 2)

/-- `n - p = N` and `n p = n_i²` have the positive solution `n = N/2 + √(N²/4 + n_i²)` and no
other one. -/
theorem sub_eq_and_mul_eq_iff {n p N ni : ℝ} (hn : 0 < n) (hni : 0 < ni) :
    n - p = N ∧ n * p = ni ^ 2 ↔ n = majorityDensity N ni ∧ p = n - N := by
  have hs : √(N ^ 2 / 4 + ni ^ 2) ^ 2 = N ^ 2 / 4 + ni ^ 2 := sq_sqrt (by positivity)
  have s0 := sqrt_nonneg (N ^ 2 / 4 + ni ^ 2)
  have large : |N| / 2 < √(N ^ 2 / 4 + ni ^ 2) := by
    refine lt_sqrt (by positivity) |>.2 ?_
    rw [div_pow, sq_abs]
    linarith [pow_pos hni 2]
  unfold majorityDensity
  constructor
  · rintro ⟨h1, h2⟩
    have e : (n - N / 2) ^ 2 = N ^ 2 / 4 + ni ^ 2 := by
      rw [← h2, ← h1]
      ring
    have pos : 0 ≤ n - N / 2 := by
      rcases le_or_gt 0 (n - N / 2) with h | h
      · exact h
      · have : 0 < n * (n - N) := by
          have p0 : p = n - N := by linarith
          rw [← p0, h2]
          positivity
        nlinarith
    exact ⟨by rw [← e, sqrt_sq pos]; ring, by linarith⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    rw [h2, h1]
    linear_combination hs

theorem majorityDensity_pos (N : ℝ) {ni : ℝ} (hni : 0 < ni) : 0 < majorityDensity N ni := by
  have : √((N / 2) ^ 2) < √(N ^ 2 / 4 + ni ^ 2) :=
    sqrt_lt_sqrt (sq_nonneg _) (by linarith [pow_pos hni 2])
  rw [sqrt_sq_eq_abs] at this
  have := neg_abs_le (N / 2)
  unfold majorityDensity
  linarith

/-- With `sinh u_b = N/(2 n_i)` the density of electrons is `n_i e^{u_b}`. -/
theorem majorityDensity_eq_mul_exp (N : ℝ) {ni : ℝ} (hni : 0 < ni) :
    majorityDensity N ni = ni * exp (arsinh (N / (2 * ni))) := by
  have e : N ^ 2 / 4 + ni ^ 2 = ni ^ 2 * (1 + (N / (2 * ni)) ^ 2) := by
    field_simp
    ring
  rw [majorityDensity, exp_arsinh, e, sqrt_mul (sq_nonneg _), sqrt_sq hni.le]
  field_simp

theorem majorityDensity_sub (N : ℝ) {ni : ℝ} (hni : 0 < ni) :
    majorityDensity N ni - N = ni * exp (-arsinh (N / (2 * ni))) := by
  have h := majorityDensity_eq_mul_exp (-N) hni
  rw [neg_div, arsinh_neg] at h
  rw [← h, majorityDensity, majorityDensity, neg_sq]
  ring

/-- **The density of the minority carriers falls like `n_i²/N`**: `p N/n_i² → 1`. -/
theorem tendsto_minority {ni : ℝ} (hni : 0 < ni) :
    Tendsto (fun N => ni ^ 2 / majorityDensity N ni * N / ni ^ 2) atTop (𝓝 1) := by
  have h : Tendsto (fun N => 2 / (1 + √(1 + 4 * ni ^ 2 * (N⁻¹) ^ 2))) atTop (𝓝 1) := by
    have inner := (((tendsto_inv_atTop_zero.pow 2).const_mul (4 * ni ^ 2)).const_add 1).sqrt
    have : Tendsto (fun N : ℝ => 2 / (1 + √(1 + 4 * ni ^ 2 * (N⁻¹) ^ 2))) atTop
        (𝓝 (2 / (1 + √(1 + 4 * ni ^ 2 * 0 ^ 2)))) :=
      tendsto_const_nhds.div (inner.const_add 1) (by positivity)
    norm_num at this
    simpa only [inv_pow] using this
  refine h.congr' ((eventually_gt_atTop 0).mono fun N hN => ?_)
  have e : N ^ 2 / 4 + ni ^ 2 = (N / 2) ^ 2 * (1 + 4 * ni ^ 2 * (N⁻¹) ^ 2) := by
    field_simp
    ring
  have h0 : 0 < 1 + √(1 + 4 * ni ^ 2 * (N⁻¹) ^ 2) := by positivity
  dsimp only
  rw [majorityDensity, e, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity)]
  field_simp

variable (B : TwoBands) {T : ℝ}

/-- **The densities of a crystal with ionized dopants**, of the net density `N`, with Boltzmann's
values. -/
theorem boltzmann_neutrality_iff (μ N : ℝ) (hT : 0 < T) :
    boltzmannElectronDensity B μ T - boltzmannHoleDensity B μ T = N
      ↔ boltzmannElectronDensity B μ T = majorityDensity N (intrinsicDensity B T)
        ∧ boltzmannHoleDensity B μ T = boltzmannElectronDensity B μ T - N := by
  have h := sub_eq_and_mul_eq_iff (N := N) (p := boltzmannHoleDensity B μ T)
    (boltzmannElectronDensity_pos B μ hT) (intrinsicDensity_pos B hT)
  rw [← h]
  exact (and_iff_left (boltzmann_massAction B μ hT)).symm

/-- `n = n_i e^{u_b}` and `p = n_i e^{-u_b}` with `sinh u_b = N/(2 n_i)`. -/
theorem boltzmannElectronDensity_eq_intrinsic_mul_exp {μ N : ℝ} (hT : 0 < T)
    (h : boltzmannElectronDensity B μ T - boltzmannHoleDensity B μ T = N) :
    boltzmannElectronDensity B μ T
        = intrinsicDensity B T * exp (arsinh (N / (2 * intrinsicDensity B T)))
      ∧ boltzmannHoleDensity B μ T
        = intrinsicDensity B T * exp (-arsinh (N / (2 * intrinsicDensity B T))) := by
  obtain ⟨hn, hp⟩ := (boltzmann_neutrality_iff B μ N hT).1 h
  have hi := intrinsicDensity_pos B hT
  exact ⟨hn.trans (majorityDensity_eq_mul_exp N hi),
    hp.trans (hn ▸ majorityDensity_sub N hi)⟩

/-- There is exactly one chemical potential with `n - p = N`. -/
theorem existsUnique_boltzmann_neutrality (N : ℝ) (hT : 0 < T) :
    ∃! μ, boltzmannElectronDensity B μ T - boltzmannHoleDensity B μ T = N := by
  have mono : StrictMono fun μ => boltzmannElectronDensity B μ T - boltzmannHoleDensity B μ T := by
    intro a b h
    have e1 := boltzmannElectronDensity_eq_exp_mul B (T := T)
    have e2 := boltzmannHoleDensity_eq_exp_mul B (T := T)
    refine sub_lt_sub ?_ ?_
    · rw [e1 a, e1 b]
      exact mul_lt_mul_of_pos_right (exp_lt_exp.2 (div_lt_div_of_pos_right h hT))
        (boltzmannElectronDensity_pos B 0 hT)
    · rw [e2 a, e2 b]
      exact mul_lt_mul_of_pos_right
        (exp_lt_exp.2 (neg_lt_neg (div_lt_div_of_pos_right h hT)))
        (boltzmannHoleDensity_pos B 0 hT)
  have hi := intrinsicDensity_pos B hT
  have n0 := boltzmannElectronDensity_pos B 0 hT
  set μ := T * log (majorityDensity N (intrinsicDensity B T)
    / boltzmannElectronDensity B 0 T) with hμ
  have m0 := majorityDensity_pos N hi
  have hn : boltzmannElectronDensity B μ T = majorityDensity N (intrinsicDensity B T) := by
    rw [boltzmannElectronDensity_eq_exp_mul, hμ, mul_div_cancel_left₀ _ hT.ne',
      exp_log (div_pos m0 n0), div_mul_cancel₀ _ n0.ne']
  have hp : boltzmannHoleDensity B μ T = boltzmannElectronDensity B μ T - N := by
    have h1 := boltzmann_massAction B μ hT
    have h2 := ((sub_eq_and_mul_eq_iff (N := N) (p := majorityDensity N (intrinsicDensity B T) - N)
      m0 hi).2 ⟨rfl, rfl⟩).2
    rw [← h2, hn] at h1
    rw [hn]
    exact mul_left_cancel₀ m0.ne' h1
  have sol : boltzmannElectronDensity B μ T - boltzmannHoleDensity B μ T = N := by
    rw [hp]
    ring
  exact ⟨μ, sol, fun ν hν => mono.injective (hν.trans sol.symm)⟩

/-! ### Freeze-out -/

/-- The positive solution of `n (n + N_a) = K (N_d - N_a - n)`. -/
noncomputable def freezeOutDensity (Nd Na K : ℝ) : ℝ :=
  (√((Na + K) ^ 2 + 4 * K * (Nd - Na)) - (Na + K)) / 2

/-- The solution written without a difference of large numbers. -/
theorem freezeOutDensity_eq_div {Nd Na K : ℝ} (hNa : 0 ≤ Na) (h : Na ≤ Nd) (hK : 0 < K) :
    freezeOutDensity Nd Na K
      = 2 * K * (Nd - Na) / (Na + K + √((Na + K) ^ 2 + 4 * K * (Nd - Na))) := by
  have d0 : 0 ≤ (Na + K) ^ 2 + 4 * K * (Nd - Na) :=
    add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.2 h))
  have hs := sq_sqrt d0
  have pos : 0 < Na + K + √((Na + K) ^ 2 + 4 * K * (Nd - Na)) := by
    have := sqrt_nonneg ((Na + K) ^ 2 + 4 * K * (Nd - Na))
    linarith
  rw [freezeOutDensity, div_eq_div_iff two_ne_zero pos.ne']
  linear_combination hs

theorem freezeOutDensity_pos {Nd Na K : ℝ} (hNa : 0 ≤ Na) (h : Na < Nd) (hK : 0 < K) :
    0 < freezeOutDensity Nd Na K := by
  rw [freezeOutDensity_eq_div hNa h.le hK]
  have : 0 < Nd - Na := sub_pos.2 h
  have := sqrt_nonneg ((Na + K) ^ 2 + 4 * K * (Nd - Na))
  exact div_pos (by positivity) (by linarith)

/-- **The equation of freeze-out** `n (n + N_a) = K (N_d - N_a - n)` has one positive
solution. -/
theorem freezeOut_iff {n Nd Na K : ℝ} (hn : 0 < n) (hNa : 0 ≤ Na) (h : Na < Nd) (hK : 0 < K) :
    n * (n + Na) = K * (Nd - Na - n) ↔ n = freezeOutDensity Nd Na K := by
  have r0 := freezeOutDensity_pos hNa h hK
  have root : freezeOutDensity Nd Na K * (freezeOutDensity Nd Na K + Na)
      = K * (Nd - Na - freezeOutDensity Nd Na K) := by
    have hs := sq_sqrt (show 0 ≤ (Na + K) ^ 2 + 4 * K * (Nd - Na) from
      add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.2 h.le)))
    unfold freezeOutDensity
    linear_combination hs / 4
  refine ⟨fun e => ?_, fun e => e ▸ root⟩
  have : (n - freezeOutDensity Nd Na K) * (n + freezeOutDensity Nd Na K + Na + K) = 0 := by
    linear_combination e - root
  rcases mul_eq_zero.1 this with h0 | h0
  · exact sub_eq_zero.1 h0
  · linarith

/-- **The density of electrons in the cold**: neutrality `n + N_a = N_d^+` with Boltzmann's
density `n = N_c e^{-(E_c - μ)/T}` of the electrons is the equation of freeze-out with
`K = ½ N_c e^{-(E_c - E_d)/T}`. -/
theorem neutrality_iff_freezeOut {Nd Na Nc Ec Ed μ : ℝ} (hNa : 0 ≤ Na) (h : Na < Nd)
    (hNc : 0 < Nc) (hn : boltzmannElectronDensity B μ T = Nc * exp (-((Ec - μ) / T))) :
    boltzmannElectronDensity B μ T + Na = Nd * ionizedDonorFraction Ed μ T
      ↔ boltzmannElectronDensity B μ T
        = freezeOutDensity Nd Na (Nc / 2 * exp (-((Ec - Ed) / T))) := by
  set n := boltzmannElectronDensity B μ T with hndef
  set K := Nc / 2 * exp (-((Ec - Ed) / T)) with hK
  have K0 : 0 < K := by positivity
  have n0 : 0 < n := hn ▸ by positivity
  have e : 2 * exp ((μ - Ed) / T) = n / K := by
    rw [eq_div_iff K0.ne', hn, hK]
    have : exp (-((Ec - μ) / T)) = exp ((μ - Ed) / T) * exp (-((Ec - Ed) / T)) := by
      rw [← exp_add]
      ring_nf
    rw [this]
    ring
  rw [← freezeOut_iff n0 hNa h K0, ionizedDonorFraction, e, ← div_eq_mul_inv,
    eq_div_iff (by positivity : (1 + n / K) ≠ 0)]
  have h0 := K0.ne'
  constructor <;> intro hh
  · field_simp at hh
    linear_combination hh
  · field_simp
    linear_combination hh

/-- For parabolic bands the freeze-out has exactly one chemical potential. -/
theorem existsUnique_freezeOut {me mh ħ Ec Ev : ℝ} {hme : 0 < me} {hmh : 0 < mh} {hħ : 0 < ħ}
    {gap : Ev < Ec} {Nd Na : ℝ} (hNa : 0 ≤ Na) (h : Na < Nd) (Ed : ℝ) (hT : 0 < T) :
    ∃! μ, boltzmannElectronDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) μ T + Na
      = Nd * ionizedDonorFraction Ed μ T := by
  have Nc0 := effectiveDensity_pos hme hħ hT
  set Nc := effectiveDensity me ħ T
  have hn : ∀ μ, boltzmannElectronDensity (parabolicBands me mh ħ Ec Ev hme hmh hħ gap) μ T
      = Nc * exp (-((Ec - μ) / T)) := fun μ => boltzmannElectronDensity_parabolic μ hT
  have r0 := freezeOutDensity_pos (K := Nc / 2 * exp (-((Ec - Ed) / T))) hNa h (by positivity)
  set r := freezeOutDensity Nd Na (Nc / 2 * exp (-((Ec - Ed) / T)))
  refine (existsUnique_congr fun μ =>
    neutrality_iff_freezeOut _ hNa h Nc0 (hn μ)).2 ⟨Ec + T * log (r / Nc), ?_, fun μ hμ => ?_⟩
  · have e : -((Ec - (Ec + T * log (r / Nc))) / T) = log (r / Nc) := by
      field_simp
      ring
    change boltzmannElectronDensity _ _ T = r
    rw [hn, e, exp_log (div_pos r0 Nc0), mul_div_cancel₀ _ Nc0.ne']
  · change boltzmannElectronDensity _ μ T = r at hμ
    rw [hn] at hμ
    have : exp (-((Ec - μ) / T)) = r / Nc := by
      rw [eq_div_iff Nc0.ne', mul_comm, hμ]
    rw [← this, log_exp]
    field_simp
    ring

/-- **Without acceptors the density is activated with half the binding energy**:
`n/√(N_d K) → 1` for `K → 0`. -/
theorem tendsto_freezeOutDensity_uncompensated {Nd : ℝ} (hNd : 0 < Nd) :
    Tendsto (fun K => freezeOutDensity Nd 0 K / √(Nd * K)) (𝓝[>] 0) (𝓝 1) := by
  have h : Tendsto (fun K => 2 * √Nd / (√K + √(K + 4 * Nd))) (𝓝[>] 0)
      (𝓝 (2 * √Nd / (√0 + √(0 + 4 * Nd)))) := by
    have ne : √0 + √(0 + 4 * Nd) ≠ 0 := by
      rw [sqrt_zero, zero_add, zero_add]
      exact (sqrt_pos.2 (by positivity)).ne'
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
    exact continuousAt_const.div (by fun_prop) ne
  have value : 2 * √Nd / (√0 + √(0 + 4 * Nd)) = 1 := by
    have : √(4 * Nd) = 2 * √Nd := by
      rw [sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]
    rw [sqrt_zero, zero_add, zero_add, this, div_self]
    exact (mul_pos two_pos (sqrt_pos.2 hNd)).ne'
  rw [value] at h
  refine h.congr' (eventually_mem_nhdsWithin.mono fun K (hK : 0 < K) => ?_)
  dsimp only
  have e : (0 + K) ^ 2 + 4 * K * (Nd - 0) = K * (K + 4 * Nd) := by ring
  rw [freezeOutDensity_eq_div le_rfl hNd.le hK, e, sqrt_mul hK.le, sqrt_mul hNd.le, sub_zero,
    zero_add]
  obtain ⟨k, k0, rfl⟩ : ∃ k, 0 < k ∧ K = k ^ 2 := ⟨√K, sqrt_pos.2 hK, (sq_sqrt hK.le).symm⟩
  obtain ⟨d, d0, rfl⟩ : ∃ d, 0 < d ∧ Nd = d ^ 2 := ⟨√Nd, sqrt_pos.2 hNd, (sq_sqrt hNd.le).symm⟩
  rw [sqrt_sq k0.le, sqrt_sq d0.le]
  have := sqrt_nonneg (k ^ 2 + 4 * d ^ 2)
  have h1 : 0 < k + √(k ^ 2 + 4 * d ^ 2) := by linarith
  have h2 : 0 < k ^ 2 + k * √(k ^ 2 + 4 * d ^ 2) := by positivity
  field_simp

/-- **With acceptors the density is activated with the full binding energy**:
`n/(K (N_d - N_a)/N_a) → 1` for `K → 0`. -/
theorem tendsto_freezeOutDensity_compensated {Nd Na : ℝ} (hNa : 0 < Na) (h : Na < Nd) :
    Tendsto (fun K => freezeOutDensity Nd Na K / (K * (Nd - Na) / Na)) (𝓝[>] 0) (𝓝 1) := by
  have lim : Tendsto (fun K => 2 * Na / (Na + K + √((Na + K) ^ 2 + 4 * K * (Nd - Na)))) (𝓝[>] 0)
      (𝓝 (2 * Na / (Na + 0 + √((Na + 0) ^ 2 + 4 * 0 * (Nd - Na))))) := by
    have ne : Na + 0 + √((Na + 0) ^ 2 + 4 * 0 * (Nd - Na)) ≠ 0 := by
      rw [mul_zero, zero_mul, add_zero, add_zero, sqrt_sq hNa.le]
      exact (add_pos hNa hNa).ne'
    refine tendsto_nhdsWithin_of_tendsto_nhds (ContinuousAt.tendsto ?_)
    exact continuousAt_const.div (by fun_prop) ne
  rw [mul_zero, zero_mul, add_zero, add_zero, sqrt_sq hNa.le, ← two_mul,
    div_self (by positivity)] at lim
  refine lim.congr' (eventually_mem_nhdsWithin.mono fun K (hK : 0 < K) => ?_)
  have d0 : 0 < Nd - Na := sub_pos.2 h
  have := sqrt_nonneg ((Na + K) ^ 2 + 4 * K * (Nd - Na))
  have h1 : 0 < Na + K + √((Na + K) ^ 2 + 4 * K * (Nd - Na)) := by linarith
  dsimp only
  rw [freezeOutDensity_eq_div hNa.le h.le hK]
  field_simp

/-- **In the warm all donors are ionized**: `n → N_d - N_a` for `K → ∞`. -/
theorem tendsto_freezeOutDensity_atTop {Nd Na : ℝ} (hNa : 0 ≤ Na) (h : Na < Nd) :
    Tendsto (fun K => freezeOutDensity Nd Na K) atTop (𝓝 (Nd - Na)) := by
  have lim : Tendsto (fun K : ℝ => 2 * (Nd - Na)
      / (Na * K⁻¹ + 1 + √((Na * K⁻¹ + 1) ^ 2 + 4 * (Nd - Na) * K⁻¹))) atTop
      (𝓝 (2 * (Nd - Na) / (Na * 0 + 1 + √((Na * 0 + 1) ^ 2 + 4 * (Nd - Na) * 0)))) := by
    have i : Tendsto (fun K : ℝ => K⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    have a := (i.const_mul Na).add_const 1
    refine tendsto_const_nhds.div (a.add ((a.pow 2).add (i.const_mul _)).sqrt) ?_
    norm_num
  have value : 2 * (Nd - Na) / (Na * 0 + 1 + √((Na * 0 + 1) ^ 2 + 4 * (Nd - Na) * 0))
      = Nd - Na := by
    norm_num
  rw [value] at lim
  refine lim.congr' ((eventually_gt_atTop 0).mono fun K hK => ?_)
  have e : (Na + K) ^ 2 + 4 * K * (Nd - Na)
      = K ^ 2 * ((Na * K⁻¹ + 1) ^ 2 + 4 * (Nd - Na) * K⁻¹) := by
    field_simp
  have s0 := sqrt_nonneg ((Na * K⁻¹ + 1) ^ 2 + 4 * (Nd - Na) * K⁻¹)
  have h1 : 0 < Na * K⁻¹ + 1 + √((Na * K⁻¹ + 1) ^ 2 + 4 * (Nd - Na) * K⁻¹) := by positivity
  have h2 : 0 < Na + K + K * √((Na * K⁻¹ + 1) ^ 2 + 4 * (Nd - Na) * K⁻¹) := by positivity
  dsimp only
  rw [freezeOutDensity_eq_div hNa h.le hK, e, sqrt_mul (sq_nonneg _), sqrt_sq hK.le,
    div_eq_div_iff h1.ne' h2.ne']
  field_simp

end PhysicsMath.CondensedMatter.Semiconductors
