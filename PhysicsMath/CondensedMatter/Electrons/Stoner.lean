module

public import PhysicsMath.CondensedMatter.Electrons.ElectronGas

/-!
# Stoner's criterion

Electrons with the density of states `g` for both spin states together, filled up to the chemical
potentials `μ_↑`, `μ_↓` of the two spins, with an energy `I n_↑ n_↓` of the interaction:

`E = T(μ_↑) + T(μ_↓) + I n_↑ n_↓`, `n_σ = ½ ∫_{-∞}^{μ_σ} g`, `T(μ) = ½ ∫_{-∞}^μ ε g`.

At a fixed number `n_↑ + n_↓` of electrons, the state without magnetization, `μ_↑ = μ_↓ = ε_F`,
is a strict local minimum of the energy if `I g(ε_F)/2 < 1` and is not a local minimum if
`I g(ε_F)/2 > 1`: then the metal is a ferromagnet (**Stoner's criterion**). Below the threshold
the susceptibility is Pauli's, `μ_B² g(ε_F)`, divided by `1 - I g(ε_F)/2`.

Compare with a flat band (`HubbardModel/FlatBand/`), where the density of states at the Fermi
energy is infinite: there ferromagnetism at every `U > 0` is an exact statement about the ground
states, while the present one is a statement about an approximate energy.

## Physical assumptions
- Those of `ElectronGas.lean`, at zero temperature.
- The energy above, the Hartree and Fock approximation for a contact interaction, is an input.
  It is not derived from the Hubbard model, and it is not an upper or lower bound that is proven
  here.
- The Zeeman energy `-μ_B B (n_↑ - n_↓)`, an input.

## Main definitions
- `spinElectrons`, `kineticEnergy`, `stonerEnergy`, `zeemanEnergy`, `fixedNumber`

## Main results
- `eventually_stonerEnergy_lt`: **stable if `I g(ε_F)/2 < 1`**
- `not_isLocalMinOn_stonerEnergy`: **unstable if `I g(ε_F)/2 > 1`**
- `exists_isLocalMinOn_zeemanEnergy`: below the threshold there are local minima in a weak field
- `tendsto_stoner_magnetization_div`: **`M/B → μ_B² g(ε_F)/(1 - I g(ε_F)/2)`**

## Not covered
The size of the magnetization above the threshold, the transition at it, positive temperatures,
spin waves, correlations (which reduce the tendency to ferromagnetism).

## References
- E. C. Stoner, Proc. R. Soc. Lond. A **165**, 372 (1938)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 32
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open MeasureTheory Set Filter
open PhysicsMath.Mathematics
open scoped Topology

/-- The number of electrons of one spin filled up to the chemical potential `μ`. -/
noncomputable def spinElectrons (g : ℝ → ℝ) (μ : ℝ) : ℝ := statesBelow g μ / 2

/-- The kinetic energy of the electrons of one spin filled up to `μ`. -/
noncomputable def kineticEnergy (g : ℝ → ℝ) (μ : ℝ) : ℝ := (∫ ε in Iic μ, ε * g ε) / 2

/-- **Stoner's mean-field energy** of electrons filled up to `p.1` (spin up) and `p.2`
(spin down). -/
noncomputable def stonerEnergy (g : ℝ → ℝ) (I : ℝ) (p : ℝ × ℝ) : ℝ :=
  kineticEnergy g p.1 + kineticEnergy g p.2 + I * spinElectrons g p.1 * spinElectrons g p.2

/-- The energy in a magnetic field `B`. -/
noncomputable def zeemanEnergy (g : ℝ → ℝ) (I μB B : ℝ) (p : ℝ × ℝ) : ℝ :=
  stonerEnergy g I p - μB * B * (spinElectrons g p.1 - spinElectrons g p.2)

/-- The fillings with as many electrons as `μ_↑ = μ_↓ = ε_F`. -/
def fixedNumber (g : ℝ → ℝ) (εF : ℝ) : Set (ℝ × ℝ) :=
  {p | spinElectrons g p.1 + spinElectrons g p.2 = 2 * spinElectrons g εF}

variable {g : ℝ → ℝ} {εF I μB : ℝ}

theorem mem_fixedNumber_iff {p : ℝ × ℝ} :
    p ∈ fixedNumber g εF ↔ statesBelow g p.1 - statesBelow g εF
      = statesBelow g εF - statesBelow g p.2 := by
  simp only [fixedNumber, spinElectrons, mem_ofPred_eq]
  constructor <;> intro h <;> linarith

/-! ### The excess of the energy over that of the Fermi sea -/

/-- `∫_c^x (ε - c) g`, the energy of the states between `c` and `x` counted from `c`. -/
private noncomputable def excess (g : ℝ → ℝ) (c x : ℝ) : ℝ := ∫ ε in c..x, (ε - c) * g ε

private theorem intervalIntegrable_sub_mul (hg : IsCutoffGrowth g) (c a b : ℝ) :
    IntervalIntegrable (fun ε => (ε - c) * g ε) volume a b := by
  simp only [sub_mul]
  exact (hg.id_mul.intervalIntegrable a b).sub ((hg.intervalIntegrable a b).const_mul c)

private theorem statesBelow_sub (hg : IsCutoffGrowth g) (a b : ℝ) :
    statesBelow g b - statesBelow g a = ∫ ε in a..b, g ε :=
  hg.integral_Iic_sub a b

/-- The kinetic energy measured from `c`. -/
private theorem kineticEnergy_sub (hg : IsCutoffGrowth g) (c a x : ℝ) :
    kineticEnergy g x - kineticEnergy g a
      = (c * (statesBelow g x - statesBelow g a) + (excess g c x - excess g c a)) / 2 := by
  have h1 : (∫ ε in Iic x, ε * g ε) - (∫ ε in Iic a, ε * g ε) = ∫ ε in a..x, ε * g ε :=
    hg.id_mul.integral_Iic_sub a x
  have h2 : excess g c x - excess g c a = ∫ ε in a..x, (ε - c) * g ε :=
    intervalIntegral.integral_interval_sub_left (intervalIntegrable_sub_mul hg _ _ _)
      (intervalIntegrable_sub_mul hg _ _ _)
  have h3 : ∫ ε in a..x, ε * g ε
      = c * (∫ ε in a..x, g ε) + ∫ ε in a..x, (ε - c) * g ε := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hg.intervalIntegrable a x).const_mul c)
        (intervalIntegrable_sub_mul hg _ _ _)]
    exact intervalIntegral.integral_congr fun ε _ => by ring
  rw [kineticEnergy, kineticEnergy, statesBelow_sub hg, h2]
  linear_combination (h1 + h3) / 2

private theorem excess_self (c : ℝ) : excess g c c = 0 := intervalIntegral.integral_same

/-- A window around `ε_F` in which the density of states is between `lo > 0` and `hi`. -/
private structure Window (g : ℝ → ℝ) (εF r lo hi : ℝ) : Prop where
  pos : 0 < r
  lo_pos : 0 < lo
  bounds : ∀ ε ∈ Icc (εF - r) (εF + r), lo ≤ g ε ∧ g ε ≤ hi

private theorem exists_window (hc : ContinuousAt g εF) {lo hi : ℝ} (h0 : 0 < lo)
    (h1 : lo < g εF) (h2 : g εF < hi) : ∃ r, Window g εF r lo hi := by
  have h : ∀ᶠ ε in 𝓝 εF, g ε ∈ Ioo lo hi := hc.eventually (Ioo_mem_nhds h1 h2)
  obtain ⟨r, hr, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  refine ⟨r, hr, h0, fun ε hε => ?_⟩
  rw [← Real.closedBall_eq_Icc] at hε
  exact ⟨(near hε).1.le, (near hε).2.le⟩

namespace Window

variable {r lo hi a b c x : ℝ}

private theorem center_mem (w : Window g εF r lo hi) : εF ∈ Icc (εF - r) (εF + r) :=
  ⟨by linarith [w.pos], by linarith [w.pos]⟩

private theorem lo_le_hi (w : Window g εF r lo hi) : lo ≤ hi :=
  (w.bounds εF w.center_mem).1.trans (w.bounds εF w.center_mem).2

private theorem states_bounds (w : Window g εF r lo hi) (hg : IsCutoffGrowth g)
    (ha : a ∈ Icc (εF - r) (εF + r)) (hb : b ∈ Icc (εF - r) (εF + r)) (hab : a ≤ b) :
    lo * (b - a) ≤ statesBelow g b - statesBelow g a
      ∧ statesBelow g b - statesBelow g a ≤ hi * (b - a) := by
  have sub : ∀ ε ∈ Icc a b, ε ∈ Icc (εF - r) (εF + r) := fun ε hε =>
    ⟨ha.1.trans hε.1, hε.2.trans hb.2⟩
  have h1 := intervalIntegral.integral_mono_on hab intervalIntegrable_const
    (hg.intervalIntegrable a b) fun ε hε => (w.bounds ε (sub ε hε)).1
  have h2 := intervalIntegral.integral_mono_on hab (hg.intervalIntegrable a b)
    intervalIntegrable_const fun ε hε => (w.bounds ε (sub ε hε)).2
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h1 h2
  rw [statesBelow_sub hg]
  exact ⟨h1, h2⟩

private theorem abs_states_bounds (w : Window g εF r lo hi) (hg : IsCutoffGrowth g)
    (ha : a ∈ Icc (εF - r) (εF + r)) (hb : b ∈ Icc (εF - r) (εF + r)) :
    lo * |b - a| ≤ |statesBelow g b - statesBelow g a|
      ∧ |statesBelow g b - statesBelow g a| ≤ hi * |b - a| := by
  have key : ∀ a b : ℝ, a ∈ Icc (εF - r) (εF + r) → b ∈ Icc (εF - r) (εF + r) → a ≤ b →
      lo * |b - a| ≤ |statesBelow g b - statesBelow g a|
        ∧ |statesBelow g b - statesBelow g a| ≤ hi * |b - a| := by
    intro a b ha hb hab
    have h := w.states_bounds hg ha hb hab
    have h0 : 0 ≤ statesBelow g b - statesBelow g a :=
      (mul_nonneg w.lo_pos.le (sub_nonneg.2 hab)).trans h.1
    rwa [abs_of_nonneg h0, abs_of_nonneg (sub_nonneg.2 hab)]
  rcases le_total a b with hab | hab
  · exact key a b ha hb hab
  · rw [abs_sub_comm b, abs_sub_comm (statesBelow g b)]
    exact key b a hb ha hab

private theorem excess_bounds (w : Window g εF r lo hi) (hg : IsCutoffGrowth g)
    (hc : c ∈ Icc (εF - r) (εF + r)) (hx : x ∈ Icc (εF - r) (εF + r)) :
    lo * (x - c) ^ 2 / 2 ≤ excess g c x ∧ excess g c x ≤ hi * (x - c) ^ 2 / 2 := by
  have line : ∀ (k a b : ℝ), ∫ ε in a..b, k * (ε - c) = k * ((b - c) ^ 2 - (a - c) ^ 2) / 2 := by
    intro k a b
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right
      (fun t => t), integral_id]
    ring
  have hl : ∀ k a b : ℝ, IntervalIntegrable (fun ε => k * (ε - c)) volume a b := fun k a b =>
    (by fun_prop : Continuous fun ε => k * (ε - c)).intervalIntegrable a b
  have sub : ∀ a b : ℝ, a ∈ Icc (εF - r) (εF + r) → b ∈ Icc (εF - r) (εF + r) →
      ∀ ε ∈ Icc a b, ε ∈ Icc (εF - r) (εF + r) := fun a b ha hb ε hε =>
    ⟨ha.1.trans hε.1, hε.2.trans hb.2⟩
  have hi' := intervalIntegrable_sub_mul hg c
  rcases le_total c x with h | h
  · have h1 := intervalIntegral.integral_mono_on h (hl lo c x) (hi' c x) fun ε hε => by
      rw [mul_comm lo]
      exact mul_le_mul_of_nonneg_left (w.bounds ε (sub c x hc hx ε hε)).1 (sub_nonneg.2 hε.1)
    have h2 := intervalIntegral.integral_mono_on h (hi' c x) (hl hi c x) fun ε hε => by
      rw [mul_comm hi]
      exact mul_le_mul_of_nonneg_left (w.bounds ε (sub c x hc hx ε hε)).2 (sub_nonneg.2 hε.1)
    rw [line, sub_self, zero_pow two_ne_zero, sub_zero] at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := intervalIntegral.integral_mono_on h (hi' x c) (hl lo x c) fun ε hε => by
      rw [mul_comm lo]
      exact mul_le_mul_of_nonpos_left (w.bounds ε (sub x c hx hc ε hε)).1 (sub_nonpos.2 hε.2)
    have h2 := intervalIntegral.integral_mono_on h (hl hi x c) (hi' x c) fun ε hε => by
      rw [mul_comm hi]
      exact mul_le_mul_of_nonpos_left (w.bounds ε (sub x c hx hc ε hε)).2 (sub_nonpos.2 hε.2)
    rw [line, sub_self, zero_pow two_ne_zero, zero_sub, mul_neg, neg_div] at h1 h2
    rw [excess, intervalIntegral.integral_symm]
    exact ⟨le_neg_of_le_neg h1, neg_le_of_neg_le h2⟩

end Window

/-- The energy at fixed number, with `δ` the number of states between `ε_F` and `μ_↑`. -/
private theorem stonerEnergy_sub (hg : IsCutoffGrowth g) {p : ℝ × ℝ}
    (hp : p ∈ fixedNumber g εF) :
    stonerEnergy g I p - stonerEnergy g I (εF, εF)
      = (excess g εF p.1 + excess g εF p.2) / 2
        - I * (statesBelow g p.1 - statesBelow g εF) ^ 2 / 4 := by
  rw [mem_fixedNumber_iff] at hp
  have h1 := kineticEnergy_sub hg εF εF p.1
  have h2 := kineticEnergy_sub hg εF εF p.2
  rw [excess_self, sub_zero] at h1 h2
  have e : statesBelow g p.2 = 2 * statesBelow g εF - statesBelow g p.1 := by linarith
  simp only [stonerEnergy, spinElectrons]
  rw [e] at h2 ⊢
  linear_combination h1 + h2

private theorem center_mem_fixedNumber : (εF, εF) ∈ fixedNumber g εF := by
  rw [mem_fixedNumber_iff, sub_self]

/-- The lower bound of the excess energy in a window. -/
private theorem Window.le_stonerEnergy_sub {r lo hi : ℝ} (w : Window g εF r lo hi)
    (hg : IsCutoffGrowth g) {p : ℝ × ℝ} (hp : p ∈ fixedNumber g εF)
    (h1 : p.1 ∈ Icc (εF - r) (εF + r)) (h2 : p.2 ∈ Icc (εF - r) (εF + r)) :
    (lo / (2 * hi ^ 2) - I / 4) * (statesBelow g p.1 - statesBelow g εF) ^ 2
      ≤ stonerEnergy g I p - stonerEnergy g I (εF, εF) := by
  have hhi : 0 < hi := w.lo_pos.trans_le w.lo_le_hi
  have key : ∀ x ∈ Icc (εF - r) (εF + r),
      lo / (2 * hi ^ 2) * (statesBelow g x - statesBelow g εF) ^ 2 ≤ excess g εF x := by
    intro x hx
    refine le_trans ?_ (w.excess_bounds hg w.center_mem hx).1
    have h := pow_le_pow_left₀ (abs_nonneg _) (w.abs_states_bounds hg w.center_mem hx).2 2
    rw [sq_abs, mul_pow, sq_abs] at h
    refine (mul_le_mul_of_nonneg_left h (div_nonneg w.lo_pos.le (by positivity))).trans_eq ?_
    field_simp
  have hA := key p.1 h1
  have hB := key p.2 h2
  have e : statesBelow g p.2 - statesBelow g εF = -(statesBelow g p.1 - statesBelow g εF) := by
    rw [mem_fixedNumber_iff] at hp
    linarith
  rw [e, neg_sq] at hB
  rw [stonerEnergy_sub hg hp]
  linear_combination (hA + hB) / 2

/-- Below the threshold the excess energy is bounded below by a multiple of `δ²` in a window. -/
private theorem exists_window_stable (hc : ContinuousAt g εF) (hpos : 0 < g εF)
    (hI : I * g εF / 2 < 1) :
    ∃ r lo hi, Window g εF r lo hi ∧ 0 < lo / (2 * hi ^ 2) - I / 4 := by
  set G := g εF with hG
  have hcont : ContinuousAt (fun t : ℝ => (G - t) / (2 * (G + t) ^ 2) - I / 4) 0 := by
    have : 2 * (G + 0) ^ 2 ≠ 0 := by
      rw [add_zero]
      positivity
    fun_prop (disch := assumption)
  have h0 : 0 < (G - 0) / (2 * (G + 0) ^ 2) - I / 4 := by
    have e : (G - 0) / (2 * (G + 0) ^ 2) - I / 4 = (1 - I * G / 2) / (2 * G) := by
      rw [sub_zero, add_zero]
      field_simp
      ring
    rw [e]
    exact div_pos (sub_pos.2 hI) (by positivity)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < (G - t) / (2 * (G + t) ^ 2) - I / 4 ∧ t ∈ Ioo 0 G :=
    ((hcont.eventually_const_lt h0).filter_mono nhdsWithin_le_nhds).and
      (Ioo_mem_nhdsGT hpos)
  obtain ⟨t, h1, h2⟩ := hev.exists
  obtain ⟨r, w⟩ := exists_window hc (lo := G - t) (hi := G + t) (sub_pos.2 h2.2)
    (by rw [← hG]; linarith [h2.1]) (by rw [← hG]; linarith [h2.1])
  exact ⟨r, _, _, w, h1⟩

/-- **Stoner's criterion, stability**: if `I g(ε_F)/2 < 1`, the state without magnetization has
strictly less energy than all others nearby with the same number of electrons. -/
theorem eventually_stonerEnergy_lt (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) (hI : I * g εF / 2 < 1) :
    ∀ᶠ p in 𝓝[fixedNumber g εF \ {(εF, εF)}] (εF, εF),
      stonerEnergy g I (εF, εF) < stonerEnergy g I p := by
  obtain ⟨r, lo, hi, w, hk⟩ := exists_window_stable hc hpos hI
  have hbox : ∀ᶠ p in 𝓝 (εF, εF),
      p ∈ Icc (εF - r) (εF + r) ×ˢ Icc (εF - r) (εF + r) := by
    have h : Icc (εF - r) (εF + r) ∈ 𝓝 εF :=
      Icc_mem_nhds (by linarith [w.pos]) (by linarith [w.pos])
    exact prod_mem_nhds h h
  filter_upwards [hbox.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with p hp hmem
  obtain ⟨hmem, hne⟩ := hmem
  have h := w.le_stonerEnergy_sub (I := I) hg.toIsCutoffGrowth hmem hp.1 hp.2
  have hδ : statesBelow g p.1 - statesBelow g εF ≠ 0 := by
    intro h0
    have ha := (w.abs_states_bounds hg.toIsCutoffGrowth w.center_mem hp.1).1
    have hb := (w.abs_states_bounds hg.toIsCutoffGrowth w.center_mem hp.2).1
    have h0' : statesBelow g p.2 - statesBelow g εF = 0 := by
      rw [mem_fixedNumber_iff] at hmem
      linarith
    rw [h0, abs_zero] at ha
    rw [h0', abs_zero] at hb
    have zero : ∀ x : ℝ, lo * |x - εF| ≤ 0 → x = εF := fun x hx =>
      sub_eq_zero.1 (abs_nonpos_iff.1 (nonpos_of_mul_nonpos_right hx w.lo_pos))
    exact hne (Prod.ext (zero _ ha) (zero _ hb))
  have := mul_pos hk (pow_two_pos_of_ne_zero hδ)
  linarith

/-- Fillings with the same number of electrons and `μ_↑ = a > ε_F` close to `ε_F`. -/
private theorem Window.exists_mem_fixedNumber {r lo hi t : ℝ} (w : Window g εF r lo hi)
    (hg : IsCutoffGrowth g) (ht : 0 < t) (htr : hi * t ≤ lo * r) :
    ∃ b ∈ Icc (εF - r) εF, (εF + t, b) ∈ fixedNumber g εF := by
  have hr := w.pos
  have hhi : 0 < hi := w.lo_pos.trans_le w.lo_le_hi
  have htr' : t ≤ r :=
    le_of_mul_le_mul_left (htr.trans (mul_le_mul_of_nonneg_right w.lo_le_hi hr.le)) hhi
  have ha : εF + t ∈ Icc (εF - r) (εF + r) := ⟨by linarith, by linarith⟩
  have hl : εF - r ∈ Icc (εF - r) (εF + r) := ⟨le_rfl, by linarith⟩
  have h1 := w.states_bounds hg w.center_mem ha (by linarith)
  have h2 := w.states_bounds hg hl w.center_mem (by linarith)
  rw [add_sub_cancel_left] at h1
  rw [sub_sub_cancel] at h2
  have hcont : Continuous (statesBelow g) := hg.continuous_integral_Iic
  have hmem : 2 * statesBelow g εF - statesBelow g (εF + t)
      ∈ Icc (statesBelow g (εF - r)) (statesBelow g εF) := by
    have h3 : 0 ≤ lo * t := mul_nonneg w.lo_pos.le ht.le
    exact ⟨by linarith [h1.2, h2.1], by linarith [h1.1]⟩
  obtain ⟨b, hb, he⟩ := intermediate_value_Icc (by linarith : εF - r ≤ εF) hcont.continuousOn
    hmem
  refine ⟨b, hb, ?_⟩
  rw [mem_fixedNumber_iff, he]
  ring

/-- **Stoner's criterion, instability**: if `I g(ε_F)/2 > 1`, the state without magnetization is
not a local minimum of the energy at fixed number of electrons. -/
theorem not_isLocalMinOn_stonerEnergy (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) (hI : 1 < I * g εF / 2) :
    ¬IsLocalMinOn (stonerEnergy g I) (fixedNumber g εF) (εF, εF) := by
  intro hmin
  set G := g εF with hG
  -- a window in which the upper bound of the excess energy is negative
  have hwin : ∃ r lo hi, Window g εF r lo hi ∧ hi / (2 * lo ^ 2) - I / 4 < 0 := by
    have hcont : ContinuousAt (fun t : ℝ => (G + t) / (2 * (G - t) ^ 2) - I / 4) 0 := by
      have : 2 * (G - 0) ^ 2 ≠ 0 := by
        rw [sub_zero]
        positivity
      fun_prop (disch := assumption)
    have h0 : (G + 0) / (2 * (G - 0) ^ 2) - I / 4 < 0 := by
      have e : (G + 0) / (2 * (G - 0) ^ 2) - I / 4 = (1 - I * G / 2) / (2 * G) := by
        rw [sub_zero, add_zero]
        field_simp
        ring
      rw [e]
      exact div_neg_of_neg_of_pos (sub_neg.2 hI) (by positivity)
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (G + t) / (2 * (G - t) ^ 2) - I / 4 < 0 ∧ t ∈ Ioo 0 G :=
      ((hcont.eventually_lt_const h0).filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hpos)
    obtain ⟨t, h1, h2⟩ := hev.exists
    obtain ⟨r, w⟩ := exists_window hc (lo := G - t) (hi := G + t) (sub_pos.2 h2.2)
      (by rw [← hG]; linarith [h2.1]) (by rw [← hG]; linarith [h2.1])
    exact ⟨r, _, _, w, h1⟩
  obtain ⟨r, lo, hi, w, hk⟩ := hwin
  have hhi : 0 < hi := w.lo_pos.trans_le w.lo_le_hi
  have hcg := hg.toIsCutoffGrowth
  obtain ⟨s, hs, near⟩ := Metric.mem_nhdsWithin_iff.1 hmin
  -- a small step
  set t := min (min (lo * r / hi) (s / 2 * lo / hi)) (s / 2) with ht
  have hr := w.pos
  have hlo := w.lo_pos
  have ht0 : 0 < t := lt_min (lt_min (by positivity) (by positivity)) (half_pos hs)
  have htr : hi * t ≤ lo * r := by
    rw [mul_comm, ← le_div_iff₀ hhi]
    exact (min_le_left _ _).trans (min_le_left _ _)
  have hts : hi * t ≤ s / 2 * lo := by
    rw [mul_comm, ← le_div_iff₀ hhi]
    exact (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨b, hb, hmem⟩ := w.exists_mem_fixedNumber hcg ht0 htr
  have htr' : t ≤ r :=
    le_of_mul_le_mul_left (htr.trans (mul_le_mul_of_nonneg_right w.lo_le_hi hr.le)) hhi
  have ha : εF + t ∈ Icc (εF - r) (εF + r) := ⟨by linarith, by linarith⟩
  have hb' : b ∈ Icc (εF - r) (εF + r) := ⟨hb.1, by linarith [hb.2]⟩
  set δ := statesBelow g (εF + t) - statesBelow g εF with hδ
  have hδt := w.states_bounds hcg w.center_mem ha (by linarith)
  rw [add_sub_cancel_left, ← hδ] at hδt
  have hδ0 : 0 < δ := (mul_pos hlo ht0).trans_le hδt.1
  have hbδ : statesBelow g b - statesBelow g εF = -δ := by
    rw [mem_fixedNumber_iff] at hmem
    linarith
  -- the other chemical potential stays close
  have hbs : lo * |b - εF| ≤ hi * t := by
    have h := (w.abs_states_bounds hcg w.center_mem hb').1
    rw [hbδ, abs_neg, abs_of_pos hδ0] at h
    exact h.trans hδt.2
  have hdist : (εF + t, b) ∈ Metric.ball (εF, εF) s := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    constructor
    · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos ht0]
      exact (min_le_right _ _).trans_lt (half_lt_self hs)
    · rw [Real.dist_eq]
      exact (le_of_mul_le_mul_left (hbs.trans (hts.trans_eq (mul_comm _ _))) hlo).trans_lt
        (half_lt_self hs)
  have hE : stonerEnergy g I (εF, εF) ≤ stonerEnergy g I (εF + t, b) := near ⟨hdist, hmem⟩
  -- the excess energy is negative
  have key : ∀ x ∈ Icc (εF - r) (εF + r),
      excess g εF x ≤ hi / (2 * lo ^ 2) * (statesBelow g x - statesBelow g εF) ^ 2 := by
    intro x hx
    refine (w.excess_bounds hcg w.center_mem hx).2.trans ?_
    have h := pow_le_pow_left₀ (mul_nonneg hlo.le (abs_nonneg _))
      (w.abs_states_bounds hcg w.center_mem hx).1 2
    rw [mul_pow, sq_abs, sq_abs] at h
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (div_nonneg hhi.le
      (by positivity)))
    field_simp
  have hA := key _ ha
  have hB := key _ hb'
  rw [← hδ] at hA
  rw [hbδ, neg_sq] at hB
  have h := stonerEnergy_sub (I := I) hcg hmem
  dsimp only at h
  rw [← hδ] at h
  have := mul_neg_of_neg_of_pos hk (pow_pos hδ0 2)
  linarith

/-! ### The susceptibility -/

private theorem continuous_zeemanEnergy (hg : IsCutoffGrowth g) (I μB B : ℝ) :
    Continuous (zeemanEnergy g I μB B) := by
  have h1 : Continuous (statesBelow g) := hg.continuous_integral_Iic
  have h2 : Continuous fun μ => ∫ ε in Iic μ, ε * g ε := hg.id_mul.continuous_integral_Iic
  have h3 : Continuous (kineticEnergy g) := h2.div_const 2
  have h4 : Continuous (spinElectrons g) := h1.div_const 2
  unfold zeemanEnergy stonerEnergy
  fun_prop

private theorem isClosed_fixedNumber (hg : IsCutoffGrowth g) (εF : ℝ) :
    IsClosed (fixedNumber g εF) := by
  have h1 : Continuous (statesBelow g) := hg.continuous_integral_Iic
  unfold fixedNumber spinElectrons
  exact isClosed_eq (by fun_prop) continuous_const

/-- **Below Stoner's threshold a weak field has a state of equilibrium close to the unmagnetized
one**: local minima of the energy at fixed number that tend to `(ε_F, ε_F)`. -/
theorem exists_isLocalMinOn_zeemanEnergy (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) (hI : I * g εF / 2 < 1) (μB : ℝ) :
    ∃ p : ℝ → ℝ × ℝ, Tendsto p (𝓝 0) (𝓝 (εF, εF)) ∧
      ∀ᶠ B in 𝓝 0, p B ∈ fixedNumber g εF ∧
        IsLocalMinOn (zeemanEnergy g I μB B) (fixedNumber g εF) (p B) := by
  obtain ⟨r, lo, hi, w, hk⟩ := exists_window_stable hc hpos hI
  have hcg := hg.toIsCutoffGrowth
  set K := (Icc (εF - r) (εF + r) ×ˢ Icc (εF - r) (εF + r)) ∩ fixedNumber g εF with hK
  have hKc : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_fixedNumber hcg εF)
  have hne : K.Nonempty :=
    ⟨(εF, εF), ⟨w.center_mem, w.center_mem⟩, center_mem_fixedNumber⟩
  have hex : ∀ B, ∃ p ∈ K, IsMinOn (zeemanEnergy g I μB B) K p := fun B =>
    hKc.exists_isMinOn hne (continuous_zeemanEnergy hcg I μB B).continuousOn
  choose p hpK hmin using hex
  set k := lo / (2 * hi ^ 2) - I / 4 with hkdef
  -- the number of moved states is of first order in `B`
  have hbound : ∀ B, |statesBelow g (p B).1 - statesBelow g εF| ≤ |μB * B| / k := by
    intro B
    set δ := statesBelow g (p B).1 - statesBelow g εF with hδ
    have h1 : zeemanEnergy g I μB B (p B) ≤ zeemanEnergy g I μB B (εF, εF) :=
      hmin B ⟨⟨w.center_mem, w.center_mem⟩, center_mem_fixedNumber⟩
    have h2 := w.le_stonerEnergy_sub (I := I) hcg (hpK B).2 (hpK B).1.1 (hpK B).1.2
    rw [← hkdef, ← hδ] at h2
    have hmem := mem_fixedNumber_iff.1 (hpK B).2
    have e : spinElectrons g (p B).1 - spinElectrons g (p B).2 = δ := by
      simp only [spinElectrons, hδ]
      linarith
    have h3 : k * |δ| ^ 2 ≤ |μB * B| * |δ| := by
      rw [sq_abs]
      refine le_trans ?_ ((le_abs_self (μB * B * δ)).trans_eq (abs_mul _ _))
      simp only [zeemanEnergy, e, sub_self, mul_zero, sub_zero] at h1
      linarith
    rw [le_div_iff₀ hk, mul_comm]
    rcases eq_or_lt_of_le (abs_nonneg δ) with h0 | h0
    · rw [← h0, mul_zero]
      exact abs_nonneg _
    · rw [pow_two, ← mul_assoc] at h3
      exact le_of_mul_le_mul_right h3 h0
  have htend : Tendsto p (𝓝 0) (𝓝 (εF, εF)) := by
    have hb : Tendsto (fun B => |μB * B| / k / lo) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun B => |μB * B| / k / lo := by fun_prop
      simpa using h.tendsto 0
    have close : ∀ (B x : ℝ), x ∈ Icc (εF - r) (εF + r) →
        |statesBelow g x - statesBelow g εF| ≤ |μB * B| / k → dist x εF ≤ |μB * B| / k / lo := by
      intro B x hx h
      rw [Real.dist_eq, le_div_iff₀ w.lo_pos, mul_comm]
      exact (w.abs_states_bounds hcg w.center_mem hx).1.trans h
    refine Tendsto.prodMk_nhds (tendsto_iff_dist_tendsto_zero.2 ?_)
      (tendsto_iff_dist_tendsto_zero.2 ?_)
    · exact squeeze_zero (fun _ => dist_nonneg) (fun B => close B _ (hpK B).1.1 (hbound B)) hb
    · refine squeeze_zero (fun _ => dist_nonneg) (fun B => close B _ (hpK B).1.2 ?_) hb
      have hmem := mem_fixedNumber_iff.1 (hpK B).2
      rw [show statesBelow g (p B).2 - statesBelow g εF
        = -(statesBelow g (p B).1 - statesBelow g εF) by linarith, abs_neg]
      exact hbound B
  refine ⟨p, htend, ?_⟩
  have hbox : Icc (εF - r) (εF + r) ×ˢ Icc (εF - r) (εF + r) ∈ 𝓝 (εF, εF) := by
    have h : Icc (εF - r) (εF + r) ∈ 𝓝 εF :=
      Icc_mem_nhds (by linarith [w.pos]) (by linarith [w.pos])
    exact prod_mem_nhds h h
  filter_upwards [htend.eventually (eventually_mem_nhds_iff.2 hbox)] with B hB
  refine ⟨(hpK B).2, ?_⟩
  have h : K ∈ 𝓝[fixedNumber g εF] (p B) := by
    rw [hK, inter_comm]
    exact inter_mem_nhdsWithin _ hB
  exact IsMinFilter.filter_mono (hmin B) (le_principal_iff.2 h)

/-- The condition of equilibrium: at a local minimum close to `ε_F` the difference of the
chemical potentials is `I (n_↑ - n_↓) + 2 μ_B B`. -/
private theorem Window.sub_eq_of_isLocalMinOn {r lo hi B : ℝ} (w : Window g εF r lo hi)
    (hg : IsCutoffGrowth g) {p : ℝ × ℝ} (h1 : p.1 ∈ Ioo (εF - r) (εF + r))
    (h2 : p.2 ∈ Ioo (εF - r) (εF + r)) (hp : p ∈ fixedNumber g εF)
    (hmin : IsLocalMinOn (zeemanEnergy g I μB B) (fixedNumber g εF) p) :
    p.1 - p.2 = I * (statesBelow g p.1 - statesBelow g p.2) / 2 + 2 * μB * B := by
  obtain ⟨a, b⟩ := p
  dsimp only at h1 h2 ⊢
  have hlo := w.lo_pos
  have hhi : 0 < hi := w.lo_pos.trans_le w.lo_le_hi
  have ha := Ioo_subset_Icc_self h1
  have hb := Ioo_subset_Icc_self h2
  -- the inverse of the number of states near `a` and near `b`
  have hmono : StrictMonoOn (statesBelow g) (Icc (εF - r) (εF + r)) := fun x hx y hy hxy =>
    sub_pos.1 ((mul_pos hlo (sub_pos.2 hxy)).trans_le (w.states_bounds hg hx hy hxy.le).1)
  have hcont : Continuous (statesBelow g) := hg.continuous_integral_Iic
  have hIcc : (εF - r : ℝ) ≤ εF + r := by linarith [w.pos]
  have solve : ∀ x ∈ Ioo (εF - r) (εF + r), ∀ s : ℝ, s ≠ 0 → (s = 1 ∨ s = -1) →
      ∃ y : ℝ → ℝ, Tendsto y (𝓝 0) (𝓝 x) ∧ ∀ᶠ d in 𝓝 0, y d ∈ Icc (εF - r) (εF + r)
        ∧ statesBelow g (y d) - statesBelow g x = s * d := by
    intro x hx s _ hs
    have hx' := Ioo_subset_Icc_self hx
    have hrange : ∀ᶠ d in 𝓝 (0 : ℝ), statesBelow g x + s * d
        ∈ Icc (statesBelow g (εF - r)) (statesBelow g (εF + r)) := by
      have hl : statesBelow g (εF - r) < statesBelow g x :=
        hmono (left_mem_Icc.2 hIcc) hx' hx.1
      have hu : statesBelow g x < statesBelow g (εF + r) :=
        hmono hx' (right_mem_Icc.2 hIcc) hx.2
      have h : Continuous fun d : ℝ => statesBelow g x + s * d := by fun_prop
      exact h.continuousAt.eventually (Icc_mem_nhds (by simpa using hl) (by simpa using hu))
    have hex : ∀ d : ℝ, ∃ y : ℝ, statesBelow g x + s * d
        ∈ Icc (statesBelow g (εF - r)) (statesBelow g (εF + r)) →
        y ∈ Icc (εF - r) (εF + r) ∧ statesBelow g y = statesBelow g x + s * d := by
      intro d
      by_cases h : statesBelow g x + s * d
          ∈ Icc (statesBelow g (εF - r)) (statesBelow g (εF + r))
      · obtain ⟨y, hy, e⟩ := intermediate_value_Icc hIcc hcont.continuousOn h
        exact ⟨y, fun _ => ⟨hy, e⟩⟩
      · exact ⟨x, fun h' => absurd h' h⟩
    choose y hy using hex
    have hev : ∀ᶠ d in 𝓝 0, y d ∈ Icc (εF - r) (εF + r)
        ∧ statesBelow g (y d) - statesBelow g x = s * d :=
      hrange.mono fun d hd => ⟨(hy d hd).1, by rw [(hy d hd).2, add_sub_cancel_left]⟩
    refine ⟨y, tendsto_iff_dist_tendsto_zero.2 ?_, hev⟩
    have hb0 : Tendsto (fun d : ℝ => |d| / lo) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun d : ℝ => |d| / lo := by fun_prop
      simpa using h.tendsto 0
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) (hev.mono fun d hd => ?_) hb0
    rw [Real.dist_eq, le_div_iff₀ hlo, mul_comm]
    refine (w.abs_states_bounds hg hx' hd.1).1.trans_eq ?_
    rcases hs with rfl | rfl
    · rw [hd.2, one_mul]
    · rw [hd.2, neg_one_mul, abs_neg]
  obtain ⟨x, hx, hxe⟩ := solve a h1 1 one_ne_zero (Or.inl rfl)
  obtain ⟨y, hy, hye⟩ := solve b h2 (-1) (by norm_num) (Or.inr rfl)
  set c := a - b - I * (statesBelow g a - statesBelow g b) / 2 - 2 * μB * B with hcdef
  -- along the fillings with `d` states moved from one spin to the other
  have hE : ∀ᶠ d in 𝓝 (0 : ℝ), 0 ≤ d / 2 * c + (hi / (2 * lo ^ 2) - I / 4) * d ^ 2 := by
    have hpath : Tendsto (fun d => (x d, y d)) (𝓝 0) (𝓝[fixedNumber g εF] (a, b)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hx.prodMk_nhds hy, ?_⟩
      filter_upwards [hxe, hye] with d h3 h4
      rw [mem_fixedNumber_iff] at hp ⊢
      dsimp only at hp ⊢
      linarith [h3.2, h4.2]
    filter_upwards [hpath.eventually hmin, hxe, hye] with d h h3 h4
    have key : ∀ c₀ ∈ Icc (εF - r) (εF + r), ∀ z ∈ Icc (εF - r) (εF + r),
        excess g c₀ z ≤ hi / (2 * lo ^ 2) * (statesBelow g z - statesBelow g c₀) ^ 2 := by
      intro c₀ hc₀ z hz
      refine (w.excess_bounds hg hc₀ hz).2.trans ?_
      have h := pow_le_pow_left₀ (mul_nonneg hlo.le (abs_nonneg _))
        (w.abs_states_bounds hg hc₀ hz).1 2
      rw [mul_pow, sq_abs, sq_abs] at h
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (div_nonneg hhi.le
        (by positivity)))
      field_simp
    have hA := key a ha _ h3.1
    have hC := key b hb _ h4.1
    rw [h3.2, one_mul] at hA
    rw [h4.2, neg_one_mul, neg_sq] at hC
    have k1 := kineticEnergy_sub hg a a (x d)
    have k2 := kineticEnergy_sub hg b b (y d)
    rw [excess_self, sub_zero, h3.2, one_mul] at k1
    rw [excess_self, sub_zero, h4.2, neg_one_mul] at k2
    have ex : statesBelow g (x d) = statesBelow g a + d := by linarith [h3.2]
    have ey : statesBelow g (y d) = statesBelow g b - d := by linarith [h4.2]
    have hdiff : zeemanEnergy g I μB B (x d, y d) - zeemanEnergy g I μB B (a, b)
        = d / 2 * c + (excess g a (x d) + excess g b (y d)) / 2 - I * d ^ 2 / 4 := by
      simp only [zeemanEnergy, stonerEnergy, spinElectrons, ex, ey, hcdef]
      linear_combination k1 + k2
    linarith
  -- the linear term must vanish
  have hderiv : HasDerivAt (fun d : ℝ => d / 2 * c + (hi / (2 * lo ^ 2) - I / 4) * d ^ 2)
      (c / 2) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).div_const 2).mul_const c).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (hi / (2 * lo ^ 2) - I / 4))
    exact h.congr_deriv (by simp; ring)
  have hloc : IsLocalMin (fun d : ℝ => d / 2 * c + (hi / (2 * lo ^ 2) - I / 4) * d ^ 2) 0 :=
    hE.mono fun d hd => by simpa using hd
  have h0 := hloc.hasDerivAt_eq_zero hderiv
  rw [hcdef] at h0
  linarith

/-- **Stoner's enhancement of Pauli's susceptibility**: below the threshold, the magnetization
`M = μ_B (n_↑ - n_↓)` of equilibrium states close to the unmagnetized one has
`M/B → μ_B² g(ε_F)/(1 - I g(ε_F)/2)`. -/
theorem tendsto_stoner_magnetization_div (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) (hI : I * g εF / 2 < 1) {p : ℝ → ℝ × ℝ}
    (hp : Tendsto p (𝓝[≠] 0) (𝓝 (εF, εF)))
    (hmin : ∀ᶠ B in 𝓝[≠] 0, p B ∈ fixedNumber g εF ∧
      IsLocalMinOn (zeemanEnergy g I μB B) (fixedNumber g εF) (p B)) :
    Tendsto (fun B => μB * (spinElectrons g (p B).1 - spinElectrons g (p B).2) / B) (𝓝[≠] 0)
      (𝓝 (μB ^ 2 * g εF / (1 - I * g εF / 2))) := by
  have hcg := hg.toIsCutoffGrowth
  obtain ⟨r, w⟩ := exists_window hc (lo := g εF / 2) (hi := 2 * g εF) (half_pos hpos)
    (half_lt_self hpos) (by linarith)
  have hbox : Ioo (εF - r) (εF + r) ∈ 𝓝 εF :=
    Ioo_mem_nhds (by linarith [w.pos]) (by linarith [w.pos])
  have h1 : Tendsto (fun B => (p B).1) (𝓝[≠] 0) (𝓝 εF) := (continuous_fst.tendsto _).comp hp
  have h2 : Tendsto (fun B => (p B).2) (𝓝[≠] 0) (𝓝 εF) := (continuous_snd.tendsto _).comp hp
  set S := fun B => statesBelow g (p B).1 - statesBelow g (p B).2 with hS
  set d := fun B => (p B).1 - (p B).2 with hd
  have hev : ∀ᶠ B in 𝓝[≠] (0 : ℝ), (p B).1 ∈ Ioo (εF - r) (εF + r)
      ∧ (p B).2 ∈ Ioo (εF - r) (εF + r) ∧ d B = I * S B / 2 + 2 * μB * B := by
    filter_upwards [h1.eventually_mem hbox, h2.eventually_mem hbox, hmin] with B ha hb h
    exact ⟨ha, hb, w.sub_eq_of_isLocalMinOn hcg ha hb h.1 h.2⟩
  -- the mean density of states between the two chemical potentials
  set q := fun B => if d B = 0 then g εF else S B / d B with hq
  have hSq : ∀ B, (p B).1 ∈ Ioo (εF - r) (εF + r) → (p B).2 ∈ Ioo (εF - r) (εF + r) →
      S B = q B * d B := by
    intro B ha hb
    simp only [hq]
    split_ifs with h
    · have e : (p B).1 = (p B).2 := sub_eq_zero.1 h
      simp only [hS, e, sub_self, h, mul_zero]
    · rw [div_mul_cancel₀ _ h]
  have hqt : Tendsto q (𝓝[≠] 0) (𝓝 (g εF)) := by
    refine Metric.tendsto_nhds.2 fun η hη => ?_
    obtain ⟨s, hs, near⟩ := Metric.continuousAt_iff.1 hc (η / 2) (half_pos hη)
    filter_upwards [Metric.tendsto_nhds.1 h1 s hs, Metric.tendsto_nhds.1 h2 s hs] with B ha hb
    simp only [hq]
    split_ifs with h
    · rwa [dist_self]
    have bound : ‖∫ ε in (p B).2..(p B).1, (g ε - g εF)‖ ≤ η / 2 * |d B| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun ε hε => ?_
      have hmem : ε ∈ Metric.ball εF s := by
        have hsub : uIcc (p B).2 (p B).1 ⊆ Metric.ball εF s :=
          (convex_ball εF s).ordConnected.uIcc_subset hb ha
        exact hsub (uIoc_subset_uIcc hε)
      rw [← dist_eq_norm]
      exact (near hmem).le
    have e : ∫ ε in (p B).2..(p B).1, (g ε - g εF) = S B - g εF * d B := by
      rw [intervalIntegral.integral_sub (hcg.intervalIntegrable _ _) intervalIntegrable_const,
        ← statesBelow_sub hcg, intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [e, Real.norm_eq_abs] at bound
    have hd0 : 0 < |d B| := abs_pos.2 h
    have e' : S B / d B - g εF = (S B - g εF * d B) / d B := by
      rw [eq_div_iff h, sub_mul, div_mul_cancel₀ _ h]
    rw [Real.dist_eq, e', abs_div, div_lt_iff₀ hd0]
    exact bound.trans_lt (mul_lt_mul_of_pos_right (half_lt_self hη) hd0)
  have hden : 1 - I * g εF / 2 ≠ 0 := (sub_pos.2 hI).ne'
  have hlim : Tendsto (fun B => μB ^ 2 * q B / (1 - I * q B / 2)) (𝓝[≠] 0)
      (𝓝 (μB ^ 2 * g εF / (1 - I * g εF / 2))) :=
    (hqt.const_mul _).div (((hqt.const_mul I).div_const 2).const_sub 1) hden
  refine hlim.congr' ?_
  have hne : ∀ᶠ B in 𝓝[≠] (0 : ℝ), 1 - I * q B / 2 ≠ 0 :=
    (((hqt.const_mul I).div_const 2).const_sub 1).eventually_ne hden
  filter_upwards [hev, hne, eventually_mem_nhdsWithin] with B h h3 (hB : B ≠ 0)
  obtain ⟨ha, hb, heq⟩ := h
  have hSB := hSq B ha hb
  have hspin : spinElectrons g (p B).1 - spinElectrons g (p B).2 = S B / 2 := by
    simp only [spinElectrons, hS]
    ring
  have hdB : d B * (1 - I * q B / 2) = 2 * μB * B := by
    rw [hSB] at heq
    linear_combination heq
  rw [hspin, hSB, div_eq_div_iff h3 hB]
  linear_combination (-(μB * q B) / 2) * hdB

end PhysicsMath.CondensedMatter.Electrons
