module

public import PhysicsMath.CondensedMatter.Electrons.ElectronGas
public import PhysicsMath.Mathematics.PrimitiveBounds

/-!
# Stoner's mean-field energy

Electrons with the density of states `g` for both spin states together, filled up to the chemical
potentials `μ_↑`, `μ_↓` of the two spins, with an energy `I n_↑ n_↓` of the interaction:

`E = T(μ_↑) + T(μ_↓) + I n_↑ n_↓`, `n_σ = ½ ∫_{-∞}^{μ_σ} g`, `T(μ) = ½ ∫_{-∞}^μ ε g`.

The definitions and the bounds of the energy near the Fermi energy. The consequences are in
`StonerCriterion.lean` and `Stoner.lean`.

## Physical assumptions
- Those of `ElectronGas.lean`, at zero temperature.
- The energy above, the Hartree and Fock approximation for a contact interaction, is an input.
  It is not derived from the Hubbard model, and it is not an upper or lower bound that is proven
  here.
- The Zeeman energy `-μ_B B (n_↑ - n_↓)`, an input.

## Main definitions
- `spinElectrons`, `kineticEnergy`, `stonerEnergy`, `zeemanEnergy`, `fixedNumber`
- `FermiWindow`: bounds of the density of states near the Fermi energy

## Main results
- `FermiWindow.le_stonerEnergy_sub`: the lower bound of the energy at fixed number

## References
- E. C. Stoner, *Collective electron ferromagnetism*, Proc. R. Soc. Lond. A **165**, 372 (1938)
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
noncomputable def excess (g : ℝ → ℝ) (c x : ℝ) : ℝ := ∫ ε in c..x, (ε - c) * g ε

/-- `(ε - c) g` is integrable over every interval. -/
theorem intervalIntegrable_sub_mul (hg : IsCutoffGrowth g) (c a b : ℝ) :
    IntervalIntegrable (fun ε => (ε - c) * g ε) volume a b := by
  simp only [sub_mul]
  exact (hg.id_mul.intervalIntegrable a b).sub ((hg.intervalIntegrable a b).const_mul c)

/-- The number of states between `a` and `b`. -/
theorem statesBelow_sub (hg : IsCutoffGrowth g) (a b : ℝ) :
    statesBelow g b - statesBelow g a = ∫ ε in a..b, g ε :=
  hg.integral_Iic_sub a b

/-- The kinetic energy measured from `c`. -/
theorem kineticEnergy_sub (hg : IsCutoffGrowth g) (c a x : ℝ) :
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

/-- There are no states between `c` and `c`. -/
theorem excess_self (c : ℝ) : excess g c c = 0 := intervalIntegral.integral_same

/-- A window around `ε_F` in which the density of states is between `lo > 0` and `hi`. -/
structure FermiWindow (g : ℝ → ℝ) (εF r lo hi : ℝ) : Prop where
  pos : 0 < r
  lo_pos : 0 < lo
  bounds : ∀ ε ∈ Icc (εF - r) (εF + r), lo ≤ g ε ∧ g ε ≤ hi

/-- A continuous density of states is bounded in a window around `ε_F`. -/
theorem exists_fermiWindow (hc : ContinuousAt g εF) {lo hi : ℝ} (h0 : 0 < lo)
    (h1 : lo < g εF) (h2 : g εF < hi) : ∃ r, FermiWindow g εF r lo hi := by
  have h : ∀ᶠ ε in 𝓝 εF, g ε ∈ Ioo lo hi := hc.eventually (Ioo_mem_nhds h1 h2)
  obtain ⟨r, hr, near⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
  refine ⟨r, hr, h0, fun ε hε => ?_⟩
  rw [← Real.closedBall_eq_Icc] at hε
  exact ⟨(near hε).1.le, (near hε).2.le⟩

/-- A window of small width in which a continuous function of the bounds `(lo, hi)`, positive
at `(g ε_F, g ε_F)`, stays positive. -/
theorem exists_fermiWindow_pos (hc : ContinuousAt g εF) (hpos : 0 < g εF) {φ : ℝ × ℝ → ℝ}
    (hφ : ContinuousAt φ (g εF, g εF)) (h0 : 0 < φ (g εF, g εF)) :
    ∃ r lo hi, FermiWindow g εF r lo hi ∧ 0 < φ (lo, hi) := by
  have ht : ContinuousAt (fun t => φ (g εF - t, g εF + t)) 0 :=
    ContinuousAt.comp (g := φ) (f := fun t => (g εF - t, g εF + t))
      (by simpa only [sub_zero, add_zero] using hφ) (by fun_prop)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < φ (g εF - t, g εF + t) ∧ t ∈ Ioo 0 (g εF) :=
    ((ht.eventually_const_lt (by simpa only [sub_zero, add_zero] using h0)).filter_mono
      nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT hpos)
  obtain ⟨t, h1, h2⟩ := hev.exists
  obtain ⟨r, w⟩ := exists_fermiWindow hc (lo := g εF - t) (hi := g εF + t) (sub_pos.2 h2.2)
    (by linarith [h2.1]) (by linarith [h2.1])
  exact ⟨r, _, _, w, h1⟩

namespace FermiWindow

variable {r lo hi a b c x : ℝ}

/-- The Fermi energy lies in the window. -/
theorem center_mem (w : FermiWindow g εF r lo hi) : εF ∈ Icc (εF - r) (εF + r) :=
  ⟨by linarith [w.pos], by linarith [w.pos]⟩

/-- The bounds are ordered. -/
theorem lo_le_hi (w : FermiWindow g εF r lo hi) : lo ≤ hi :=
  (w.bounds εF w.center_mem).1.trans (w.bounds εF w.center_mem).2

/-- The bounds hold between two points of the window. -/
theorem uIcc_bounds (w : FermiWindow g εF r lo hi) (ha : a ∈ Icc (εF - r) (εF + r))
    (hb : b ∈ Icc (εF - r) (εF + r)) : ∀ t ∈ uIcc a b, g t ∈ Icc lo hi := fun t ht =>
  w.bounds t (uIcc_subset_Icc ha hb ht)

/-- The number of states between two points of the window. -/
theorem states_bounds (w : FermiWindow g εF r lo hi) (hg : IsCutoffGrowth g)
    (ha : a ∈ Icc (εF - r) (εF + r)) (hb : b ∈ Icc (εF - r) (εF + r)) (hab : a ≤ b) :
    lo * (b - a) ≤ statesBelow g b - statesBelow g a
      ∧ statesBelow g b - statesBelow g a ≤ hi * (b - a) := by
  rw [statesBelow_sub hg]
  exact integral_bounds hab (hg.intervalIntegrable a b) fun t ht =>
    w.uIcc_bounds ha hb t (Icc_subset_uIcc ht)

/-- The same, without an order of the two points. -/
theorem abs_states_bounds (w : FermiWindow g εF r lo hi) (hg : IsCutoffGrowth g)
    (ha : a ∈ Icc (εF - r) (εF + r)) (hb : b ∈ Icc (εF - r) (εF + r)) :
    lo * |b - a| ≤ |statesBelow g b - statesBelow g a|
      ∧ |statesBelow g b - statesBelow g a| ≤ hi * |b - a| := by
  rw [statesBelow_sub hg]
  exact abs_integral_bounds w.lo_pos.le (hg.intervalIntegrable a b) (w.uIcc_bounds ha hb)

/-- The excess energy between two points of the window. -/
theorem excess_bounds (w : FermiWindow g εF r lo hi) (hg : IsCutoffGrowth g)
    (hc : c ∈ Icc (εF - r) (εF + r)) (hx : x ∈ Icc (εF - r) (εF + r)) :
    lo * (x - c) ^ 2 / 2 ≤ excess g c x ∧ excess g c x ≤ hi * (x - c) ^ 2 / 2 :=
  sq_integral_sub_mul_bounds (hg.intervalIntegrable c x) (w.uIcc_bounds hc hx)

/-- The excess energy in terms of the number of states. -/
theorem excess_le_sq (w : FermiWindow g εF r lo hi) (hg : IsCutoffGrowth g)
    (hc : c ∈ Icc (εF - r) (εF + r)) (hx : x ∈ Icc (εF - r) (εF + r)) :
    excess g c x ≤ hi / (2 * lo ^ 2) * (statesBelow g x - statesBelow g c) ^ 2 := by
  have hlo := w.lo_pos
  have hhi : 0 < hi := hlo.trans_le w.lo_le_hi
  refine (w.excess_bounds hg hc hx).2.trans ?_
  have h := pow_le_pow_left₀ (mul_nonneg hlo.le (abs_nonneg _))
    (w.abs_states_bounds hg hc hx).1 2
  rw [mul_pow, sq_abs, sq_abs] at h
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h (div_nonneg hhi.le (by positivity)))
  field_simp

/-- The window is a neighbourhood of `(ε_F, ε_F)`. -/
theorem prod_mem_nhds (w : FermiWindow g εF r lo hi) :
    Icc (εF - r) (εF + r) ×ˢ Icc (εF - r) (εF + r) ∈ 𝓝 (εF, εF) := by
  have h : Icc (εF - r) (εF + r) ∈ 𝓝 εF :=
    Icc_mem_nhds (by linarith [w.pos]) (by linarith [w.pos])
  exact _root_.prod_mem_nhds h h

end FermiWindow

/-- The energy at fixed number, with `δ` the number of states between `ε_F` and `μ_↑`. -/
theorem stonerEnergy_sub (hg : IsCutoffGrowth g) {p : ℝ × ℝ}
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

/-- The unmagnetized state has the right number of electrons. -/
theorem center_mem_fixedNumber : (εF, εF) ∈ fixedNumber g εF := by
  rw [mem_fixedNumber_iff, sub_self]

/-- The lower bound of the excess energy in a window. -/
theorem FermiWindow.le_stonerEnergy_sub {r lo hi : ℝ} (w : FermiWindow g εF r lo hi)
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
theorem exists_fermiWindow_stable (hc : ContinuousAt g εF) (hpos : 0 < g εF)
    (hI : I * g εF / 2 < 1) :
    ∃ r lo hi, FermiWindow g εF r lo hi ∧ 0 < lo / (2 * hi ^ 2) - I / 4 := by
  refine exists_fermiWindow_pos hc hpos (φ := fun p => p.1 / (2 * p.2 ^ 2) - I / 4) ?_ ?_
  · have : 2 * g εF ^ 2 ≠ 0 := by positivity
    fun_prop (disch := assumption)
  · have e : g εF / (2 * g εF ^ 2) - I / 4 = (1 - I * g εF / 2) / (2 * g εF) := by
      field_simp
      ring
    rw [e]
    exact div_pos (sub_pos.2 hI) (by positivity)

end PhysicsMath.CondensedMatter.Electrons
