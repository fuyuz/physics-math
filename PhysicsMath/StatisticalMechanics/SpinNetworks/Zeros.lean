module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Convex.Deriv
public import PhysicsMath.Mathematics.LimitZerosDerivative
public import PhysicsMath.Mathematics.LimitZerosLogDeriv
public import PhysicsMath.StatisticalMechanics.SpinNetworks.Basic

/-!
# The zeros of the weight of a ferromagnetic network of spins

The weight of a network with the spins `a`, `c` at its ends depends only on `t = a·c`. For
ferromagnetic couplings it is the restriction of an entire function of `t`, and the question is
where the complex zeros of this function are. The theorem: **they are all real and less than
`-1`**, so they lie outside the physical interval `-1 ≤ a·c ≤ 1`, for
- plane rotators (`N = 2`) and classical Heisenberg spins (`N = 3`), on every network that is
  built from bonds in series and in parallel, and
- spins with any number `N ≥ 2` of components on chains, on rings, and on any number of chains in
  parallel between the two end sites.

For the interaction `V(a·c) = log weight` that the network mediates between its ends this means:
it is ferromagnetic (`V' ≥ 0`), its strength `V'` decreases when the end spins turn towards each
other (`V'' ≤ 0`), and all higher derivatives have alternating signs.

## Physical assumptions
None beyond the input named in `Basic.lean`: the network, non-negative couplings, the Boltzmann
factor and the uniform distribution of one spin.

## Main definitions
- `TwoTerminalNetwork.IsChain`, `TwoTerminalNetwork.IsChainBundle`: bonds in series; such chains in
  parallel
- `TwoTerminalNetwork.IsContinuation N A W`: `W` is the entire function of `a·c` that continues
  the weight
- `TwoTerminalNetwork.IsMediatedInteraction N A V`: the weight is `exp (V (a·c))`

## Main results
- `TwoTerminalNetwork.exists_isContinuation`: the entire function exists
- `TwoTerminalNetwork.im_eq_zero_and_re_lt_neg_one`: **all its zeros are real and less than `-1`**
- `TwoTerminalNetwork.exists_isMediatedInteraction`,
  `TwoTerminalNetwork.neg_one_pow_mul_iteratedDeriv_nonneg`: **the derivatives of the mediated
  interaction have alternating signs**
- `TwoTerminalNetwork.monotoneOn_mediatedInteraction`,
  `TwoTerminalNetwork.concaveOn_mediatedInteraction`

## Not covered
- Networks with `N ≥ 4` in which a parallel connection is put in series with something else, and
  graphs that are not built from connections in series and in parallel. For every `N ≥ 2` and
  every finite graph with two terminals the location of the zeros is claimed by Damböck, as a
  consequence of a theorem of D'Ambrosio.
- Inequalities between correlations; see Zhang for networks of this kind. They do not follow from
  the location of the zeros by interlacing (`ZonalConvolutionInterlacing.lean`).

## References
- T. S. Tomar, *Positive correlation of bond energies in the O(3) and O(4) models*, preprint
  (November 2026, version 5), Lemma 4.6 (`N = 2`), Section 4.4 (chains
  for even `N`) and Conjecture 4.11 (`N = 4`),
  https://www.alphaxiv.org/abs/2612.bond-energy-correlation-o3-o4
- I. D'Ambrosio, *Partition function zeros of ferromagnetic classical rotors with any number of
  components are purely imaginary*, preprint (December 2026, version 2), Theorem 4.1,
  https://hexagonmath.org/abs/2612.05780v2
- J. Damböck, *Series closure for all entire inputs via the sphere contraction theorem, in every
  dimension at least two*, public note (December 2026),
  https://github.com/OpenRSI-Foundation/physics-commons/issues/10434
- J. Zhang, *Positive bond correlations on series-parallel O(n) networks for every n ≥ 3*, public
  note (December 2026), https://github.com/powerofjinbo/rotor-series-parallel and
  https://github.com/OpenRSI-Foundation/physics-commons/issues/774
- T. D. Lee, C. N. Yang, *Statistical Theory of Equations of State and Phase Transitions. II.
  Lattice Gas and Ising Model*, Phys. Rev. **87**, 410 (1952)
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology ContDiff

namespace PhysicsMath.StatisticalMechanics.SpinNetworks.TwoTerminalNetwork

open PhysicsMath.Mathematics
open PhysicsMath.StatisticalMechanics.VectorSpins (Spin)

/-- The network is a chain: bonds in series. -/
def IsChain : TwoTerminalNetwork → Prop
  | bond _ => True
  | series A B => A.IsChain ∧ B.IsChain
  | parallel _ _ => False

/-- The network consists of chains between the two end sites. A ring with two marked sites is the
case of two chains. -/
def IsChainBundle : TwoTerminalNetwork → Prop
  | bond _ => True
  | series A B => A.IsChain ∧ B.IsChain
  | parallel A B => A.IsChainBundle ∧ B.IsChainBundle

/-- `W` is an entire function whose value at `a·c` is the weight of the network with the spins `a`
and `c` at its ends. -/
structure IsContinuation (N : ℕ) (A : TwoTerminalNetwork) (W : ℂ → ℂ) : Prop where
  /-- The function is entire. -/
  differentiable : Differentiable ℂ W
  /-- It continues the weight. -/
  apply_inner : ∀ a c : Spin N, ‖a‖ = 1 → ‖c‖ = 1 → W ⟪a, c⟫_ℝ = A.weight a c

/-- The network acts between its end spins as the interaction energy `-V(a·c)`, in units of the
temperature. -/
def IsMediatedInteraction (N : ℕ) (A : TwoTerminalNetwork) (V : ℝ → ℝ) : Prop :=
  ∀ a c : Spin N, ‖a‖ = 1 → ‖c‖ = 1 → A.weight a c = Real.exp (V ⟪a, c⟫_ℝ)

variable {N : ℕ} {A : TwoTerminalNetwork} {W W' : ℂ → ℂ} {V : ℝ → ℝ}

/-- The continuation of two networks in series, from the convolution of the continuations. -/
private theorem apply_series [NeZero N] {B : TwoTerminalNetwork} {W₁ W₂ : ℂ → ℂ}
    (h₁ : A.IsContinuation N W₁) (h₂ : B.IsContinuation N W₂) {a c : Spin N} (ha : ‖a‖ = 1)
    (hc : ‖c‖ = 1) : ⨍ b, W₁ ⟪a, b⟫_ℝ * W₂ ⟪c, b⟫_ℝ ∂unitSphereMeasure N
      = (series A B).weight a c := by
  rw [weight_series, ← integral_uniformSpin, ← integral_uniformSpin, ← integral_complex_ofReal]
  refine integral_congr_ae ((ae_norm_uniformSpin N).mono fun b hb => ?_)
  simp only [Complex.ofReal_mul, ← h₁.apply_inner a b ha hb, ← h₂.apply_inner b c hb hc,
    real_inner_comm b c]

/-- The weight of a chain of spins with `N₀ + 2m` components is an `m`-th derivative of a function
that is a limit of polynomials with real zeros at most `-1`. -/
theorem IsChain.exists_limitZerosDerivative {N₀ m : ℕ} (hN₀ : N₀ = 2 ∨ N₀ = 3)
    (hN : N = N₀ + 2 * m) (hA : A.IsChain) (hJ : A.Ferromagnetic) :
    ∃ W, LimitZerosDerivative m W ∧ A.IsContinuation N W := by
  have : NeZero N := ⟨by omega⟩
  induction A with
  | bond J =>
    have h := LimitZerosDerivative.exp m hJ
    exact ⟨_, h, h.limitZerosLeNegOne.differentiable, fun a c _ _ => by simp⟩
  | series A B ihA ihB =>
    obtain ⟨W₁, h₁, hW₁⟩ := ihA hA.1 hJ.1
    obtain ⟨W₂, h₂, hW₂⟩ := ihB hA.2 hJ.2
    obtain ⟨W, h, hW⟩ := h₁.exists_average_eq hN₀ hN h₂
    exact ⟨W, h, h.limitZerosLeNegOne.differentiable, fun a c ha hc =>
      (hW a c ha hc).trans (apply_series hW₁ hW₂ ha hc)⟩
  | parallel A B => exact hA.elim

private theorem exists_parallel [NeZero N] {B : TwoTerminalNetwork}
    (hA : ∃ W, LimitZerosLeNegOne W ∧ A.IsContinuation N W)
    (hB : ∃ W, LimitZerosLeNegOne W ∧ B.IsContinuation N W) :
    ∃ W, LimitZerosLeNegOne W ∧ (parallel A B).IsContinuation N W := by
  obtain ⟨W₁, h₁, hW₁⟩ := hA
  obtain ⟨W₂, h₂, hW₂⟩ := hB
  refine ⟨_, h₁.mul h₂, (h₁.mul h₂).differentiable, fun a c ha hc => ?_⟩
  rw [weight_parallel, Complex.ofReal_mul, hW₁.apply_inner a c ha hc, hW₂.apply_inner a c ha hc]

/-- **The continuation belongs to the class** of `LimitZerosLeNegOne.lean`, for every ferromagnetic
network if `N = 2` or `N = 3`, and for chains in parallel if `N ≥ 2`. -/
theorem exists_limitZerosLeNegOne (hN : N = 2 ∨ N = 3 ∨ 2 ≤ N ∧ A.IsChainBundle)
    (hJ : A.Ferromagnetic) : ∃ W, LimitZerosLeNegOne W ∧ A.IsContinuation N W := by
  rw [← or_assoc] at hN
  rcases hN with hN | ⟨hN, hA⟩
  · have : NeZero N := ⟨by omega⟩
    induction A with
    | bond J =>
      have h := LimitZerosLeNegOne.exp hJ
      exact ⟨_, h, h.differentiable, fun a c _ _ => by simp⟩
    | series A B ihA ihB =>
      obtain ⟨W₁, h₁, hW₁⟩ := ihA hJ.1
      obtain ⟨W₂, h₂, hW₂⟩ := ihB hJ.2
      obtain ⟨W, h, hW⟩ := h₁.exists_average_eq hN h₂
      exact ⟨W, h, h.differentiable, fun a c ha hc =>
        (hW a c ha hc).trans (apply_series hW₁ hW₂ ha hc)⟩
    | parallel A B ihA ihB => exact exists_parallel (ihA hJ.1) (ihB hJ.2)
  · have : NeZero N := ⟨by omega⟩
    have hchain : ∀ {B : TwoTerminalNetwork}, B.IsChain → B.Ferromagnetic →
        ∃ W, LimitZerosLeNegOne W ∧ B.IsContinuation N W := fun hB hJ => by
      obtain ⟨m, hm⟩ : ∃ m, N = 2 + 2 * m ∨ N = 3 + 2 * m := ⟨(N - 2) / 2, by omega⟩
      rcases hm with hm | hm
      · obtain ⟨W, h, hW⟩ := hB.exists_limitZerosDerivative (.inl rfl) hm hJ
        exact ⟨W, h.limitZerosLeNegOne, hW⟩
      · obtain ⟨W, h, hW⟩ := hB.exists_limitZerosDerivative (.inr rfl) hm hJ
        exact ⟨W, h.limitZerosLeNegOne, hW⟩
    induction A with
    | bond J => exact hchain trivial hJ
    | series A B => exact hchain (B := series A B) hA hJ
    | parallel A B ihA ihB => exact exists_parallel (ihA hJ.1 hA.1) (ihB hJ.2 hA.2)

/-- The weight has at most one continuation. -/
theorem IsContinuation.unique (hN : 2 ≤ N) (h : A.IsContinuation N W)
    (h' : A.IsContinuation N W') : W = W' := by
  have h1 : ∀ t ∈ Ioo (-1 : ℝ) 1, W t = W' t := fun t ht => by
    obtain ⟨a, c, ha, hc, rfl⟩ := exists_unit_inner_eq hN (Ioo_subset_Icc_self ht)
    rw [h.apply_inner a c ha hc, h'.apply_inner a c ha hc]
  have h2 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), W z = W' z := by
    have h3 : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2
        ⟨(Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero).mono_left nhdsWithin_le_nhds,
          eventually_mem_nhdsWithin.mono fun t ht => Complex.ofReal_ne_zero.2 ht⟩
    refine h3.frequently (Eventually.frequently ?_)
    filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) one_pos)]
      with t ht using h1 t ht
  exact (h.differentiable.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq
    (h'.differentiable.differentiableOn.analyticOnNhd isOpen_univ) h2

/-- **The weight has an entire continuation.** -/
theorem exists_isContinuation (hN : N = 2 ∨ N = 3 ∨ 2 ≤ N ∧ A.IsChainBundle)
    (hJ : A.Ferromagnetic) : ∃ W, A.IsContinuation N W :=
  (exists_limitZerosLeNegOne hN hJ).imp fun _ h => h.2

/-- **The zeros of a ferromagnetic network**: all complex zeros of the weight, as a function of the
scalar product of the two end spins, are real and less than `-1`. This holds for every network if
`N = 2` or `N = 3`, and for chains in parallel if `N ≥ 2`. -/
theorem im_eq_zero_and_re_lt_neg_one (hN : N = 2 ∨ N = 3 ∨ 2 ≤ N ∧ A.IsChainBundle)
    (hJ : A.Ferromagnetic) (hW : A.IsContinuation N W) {t : ℂ} (ht : W t = 0) :
    t.im = 0 ∧ t.re < -1 := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨W', h, hW'⟩ := exists_limitZerosLeNegOne hN hJ
  obtain ⟨h1, h2⟩ : t.im = 0 ∧ t.re ≤ -1 := by
    by_contra h0
    exact h.ne_zero h0 (by rw [← hW.unique (by omega) hW', ht])
  refine ⟨h1, h2.lt_of_ne fun h3 => ?_⟩
  -- the weight is positive when the end spins are antiparallel
  obtain ⟨a, c, ha, hc, hac⟩ := exists_unit_inner_eq (by omega : 2 ≤ N) (left_mem_Icc.2
    (by norm_num : (-1 : ℝ) ≤ 1))
  have h4 : t = (⟪a, c⟫_ℝ : ℂ) := by
    rw [hac]
    exact Complex.ext (by rw [h3, Complex.ofReal_re]) (by rw [h1, Complex.ofReal_im])
  rw [h4, hW.apply_inner a c ha hc, Complex.ofReal_eq_zero] at ht
  exact (A.weight_pos a c).ne' ht

/-- **The network acts as an interaction that depends only on the scalar product** of its end
spins. -/
theorem exists_isMediatedInteraction (hN : N = 2 ∨ N = 3 ∨ 2 ≤ N ∧ A.IsChainBundle)
    (hJ : A.Ferromagnetic) : ∃ V, A.IsMediatedInteraction N V := by
  have : NeZero N := ⟨by omega⟩
  obtain ⟨W, -, hW⟩ := exists_limitZerosLeNegOne hN hJ
  refine ⟨fun t => Real.log (W t).re, fun a c ha hc => ?_⟩
  simp only [hW.apply_inner a c ha hc, Complex.ofReal_re, Real.exp_log (A.weight_pos a c)]

/-- The mediated interaction is the logarithm of the continuation. -/
private theorem IsMediatedInteraction.eqOn (hN : 2 ≤ N) (hV : A.IsMediatedInteraction N V)
    (hW : A.IsContinuation N W) :
    EqOn V (fun t => Real.log (W t).re) (Ioo (-1) 1) := fun t ht => by
  obtain ⟨a, c, ha, hc, rfl⟩ := exists_unit_inner_eq hN (Ioo_subset_Icc_self ht)
  simp only [hW.apply_inner a c ha hc, Complex.ofReal_re, hV a c ha hc, Real.log_exp]

/-- **The derivatives of the mediated interaction have alternating signs**: the interaction is
ferromagnetic, its strength decreases when the end spins turn towards each other, and so on. -/
theorem neg_one_pow_mul_iteratedDeriv_nonneg (hN : N = 2 ∨ N = 3 ∨ 2 ≤ N ∧ A.IsChainBundle)
    (hJ : A.Ferromagnetic) (hV : A.IsMediatedInteraction N V) (k : ℕ) {t : ℝ}
    (ht : t ∈ Ioo (-1 : ℝ) 1) : 0 ≤ (-1) ^ k * iteratedDeriv (k + 1) V t := by
  obtain ⟨W, h, hW⟩ := exists_limitZerosLeNegOne hN hJ
  have h1 := (hV.eqOn (by omega) hW).eventuallyEq_of_mem (Ioo_mem_nhds ht.1 ht.2)
  rw [h1.iteratedDeriv_eq]
  exact h.neg_one_pow_mul_iteratedDeriv_log_nonneg k ht.1

/-- The mediated interaction is smooth between the two parallel positions of the end spins. -/
theorem contDiffOn_mediatedInteraction (hN : N = 2 ∨ N = 3 ∨ 2 ≤ N ∧ A.IsChainBundle)
    (hJ : A.Ferromagnetic) (hV : A.IsMediatedInteraction N V) :
    ContDiffOn ℝ ∞ V (Ioo (-1) 1) := by
  obtain ⟨W, h, hW⟩ := exists_limitZerosLeNegOne hN hJ
  refine ContDiffOn.congr (fun t ht => ?_) (hV.eqOn (by omega) hW)
  have h1 : ContDiff ℝ ∞ fun t : ℝ => (W t).re :=
    Complex.reCLM.contDiff.comp ((hW.differentiable.contDiff.restrict_scalars ℝ).comp
      Complex.ofRealCLM.contDiff)
  exact (h1.contDiffAt.log (h.re_pos ht.1).ne').contDiffWithinAt

/-- **The mediated interaction is ferromagnetic**: it favours parallel end spins. -/
theorem monotoneOn_mediatedInteraction (hN : N = 2 ∨ N = 3 ∨ 2 ≤ N ∧ A.IsChainBundle)
    (hJ : A.Ferromagnetic) (hV : A.IsMediatedInteraction N V) : MonotoneOn V (Ioo (-1) 1) := by
  have h := contDiffOn_mediatedInteraction hN hJ hV
  refine monotoneOn_of_deriv_nonneg (convex_Ioo _ _) h.continuousOn ?_ fun t ht => ?_
  · exact (h.differentiableOn (by simp)).mono interior_subset
  · rw [interior_Ioo] at ht
    simpa using neg_one_pow_mul_iteratedDeriv_nonneg hN hJ hV 0 ht

/-- **The mediated interaction is concave** in the scalar product of the end spins. -/
theorem concaveOn_mediatedInteraction (hN : N = 2 ∨ N = 3 ∨ 2 ≤ N ∧ A.IsChainBundle)
    (hJ : A.Ferromagnetic) (hV : A.IsMediatedInteraction N V) :
    ConcaveOn ℝ (Ioo (-1) 1) V := by
  have h := contDiffOn_mediatedInteraction hN hJ hV
  refine concaveOn_of_deriv2_nonpos' (convex_Ioo _ _) (h.differentiableOn (by simp))
    ((h.deriv_of_isOpen isOpen_Ioo (m := 1) (by simp)).differentiableOn (by simp)) fun t ht => ?_
  have h1 := neg_one_pow_mul_iteratedDeriv_nonneg hN hJ hV 1 ht
  rw [iteratedDeriv_eq_iterate] at h1
  linarith

end PhysicsMath.StatisticalMechanics.SpinNetworks.TwoTerminalNetwork
