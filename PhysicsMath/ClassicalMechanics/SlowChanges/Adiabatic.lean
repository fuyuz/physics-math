module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The adiabatic invariant of an oscillator whose parameters change slowly

An oscillator `(m x')' = -m ω² x` whose mass `m(εt)` and frequency `ω(εt)` change slowly. The
action `J = (p²/(mω) + mω x²)/2`, with the momentum `p = m x'`, is constant up to `O(ε)` during the
whole time `0 ≤ t ≤ 1/ε`, in which the parameters change by a finite amount. For `m = 1` this is
`J = (x'² + ω² x²)/(2ω)`. For the pendulum whose length is slowly shortened the amplitude of the
angle grows like `ℓ^{-3/4}`.

## Physical assumptions
Newton's equation (balance of momentum or of angular momentum). The dependence `m(εt)`, `ω(εt)`
on time is given from outside. For the pendulum the oscillations are small (`sin θ ≈ θ`, an
approximation); the length is changed by pulling the string through a fixed point.

## Main definitions
- `IsSlowOscillation`, `action`, `amplitudeSq`

## Main results
- `abs_action_sub_le`: `|J(t) - J(0)| ≤ C ε J(0)` with an explicit `C`
- `exists_abs_action_sub_le`: such a `C` exists for all `m, ω` which are positive and `C²`
- `exists_pendulum_amplitude`: `amplitude² ℓ^{3/2}` is constant up to `O(ε)`

## References
- Lord Rayleigh, *On the pressure of vibrations*, Philos. Mag. **3**, 338 (1902),
  doi 10.1080/14786440209462769
- M. Kruskal, *Asymptotic Theory of Hamiltonian and other Systems with all Solutions Nearly
  Periodic*, J. Math. Phys. **3**, 806 (1962), doi 10.1063/1.1724285
-/

@[expose] public section

open Real Set

namespace PhysicsMath.ClassicalMechanics.SlowChanges

/-- A motion with position `x` and momentum `p` of the oscillator with mass `m(εt)` and frequency
`ω(εt)` during the times `0 ≤ t ≤ 1/ε`. -/
structure IsSlowOscillation (m ω : ℝ → ℝ) (ε : ℝ) (x p : ℝ → ℝ) : Prop where
  /-- `p` is the momentum `m x'`. -/
  hasDerivWithinAt_position : ∀ t ∈ Icc 0 (1 / ε),
    HasDerivWithinAt x (p t / m (ε * t)) (Icc 0 (1 / ε)) t
  /-- Newton's equation `p' = -m ω² x`. -/
  hasDerivWithinAt_momentum : ∀ t ∈ Icc 0 (1 / ε),
    HasDerivWithinAt p (-(m (ε * t) * ω (ε * t) ^ 2 * x t)) (Icc 0 (1 / ε)) t

/-- The action `(p²/k + k x²)/2` with `k = mω`: the energy divided by the frequency. -/
noncomputable def action (k x p : ℝ) : ℝ := (p ^ 2 / k + k * x ^ 2) / 2

/-- The motion at rest. -/
theorem isSlowOscillation_zero (m ω : ℝ → ℝ) (ε : ℝ) : IsSlowOscillation m ω ε 0 0 := by
  constructor <;> intro t _
  · exact (hasDerivWithinAt_const t _ (0 : ℝ)).congr_deriv (by simp)
  · exact (hasDerivWithinAt_const t _ (0 : ℝ)).congr_deriv (by simp)

private theorem abs_mul_le_action {k x p : ℝ} (hk : 0 < k) : |x * p| ≤ action k x p := by
  have h : ∀ y : ℝ, y ^ 2 = x ^ 2 → y * p ≤ action k x p := fun y hy => by
    have : action k x p - y * p = (p - k * y) ^ 2 / (2 * k) := by
      rw [action, ← hy]
      field_simp
      ring
    linarith [div_nonneg (sq_nonneg (p - k * y)) (by positivity : (0 : ℝ) ≤ 2 * k)]
  exact abs_le.2 ⟨by linarith [h (-x) (neg_sq x)], h x rfl⟩

/-- A differential inequality `|f'| ≤ b` bounds the change of `f`. -/
private theorem abs_sub_le_of_abs_deriv_le {f f' : ℝ → ℝ} {T b t : ℝ}
    (hf : ∀ s ∈ Icc 0 T, HasDerivWithinAt f (f' s) (Icc 0 T) s) (hb : ∀ s ∈ Icc 0 T, |f' s| ≤ b)
    (ht : t ∈ Icc 0 T) : |f t - f 0| ≤ b * t := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 (ht.1.trans ht.2)
  have := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hf
    (fun s hs => (norm_eq_abs _).trans_le (hb s hs)) h0 ht
  rwa [norm_eq_abs, norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at this

/-- **The adiabatic invariant**: with `k = mω`, `h = k'/(2kω)` and bounds `|k'/k| ≤ K`,
`|h| ≤ G`, `|h'| ≤ H` on `[0, 1]`, every motion keeps its action during `0 ≤ t ≤ 1/ε` up to
`(e^K (G + H) + G) ε J(0)`. -/
theorem abs_action_sub_le {m ω k' h' : ℝ → ℝ} {ε K G H t : ℝ} {x p : ℝ → ℝ}
    (hm : ∀ s ∈ Icc (0 : ℝ) 1, 0 < m s) (hω : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ω s)
    (hk : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (fun s => m s * ω s) (k' s) (Icc 0 1) s)
    (hh : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s => k' s / (2 * (m s * ω s) * ω s)) (h' s) (Icc 0 1) s)
    (hK : ∀ s ∈ Icc (0 : ℝ) 1, |k' s / (m s * ω s)| ≤ K)
    (hG : ∀ s ∈ Icc (0 : ℝ) 1, |k' s / (2 * (m s * ω s) * ω s)| ≤ G)
    (hH : ∀ s ∈ Icc (0 : ℝ) 1, |h' s| ≤ H) (hε : 0 < ε) (hx : IsSlowOscillation m ω ε x p)
    (ht : t ∈ Icc 0 (1 / ε)) :
    |action (m (ε * t) * ω (ε * t)) (x t) (p t) - action (m 0 * ω 0) (x 0) (p 0)|
      ≤ (exp K * (G + H) + G) * ε * action (m 0 * ω 0) (x 0) (p 0) := by
  set T := 1 / ε with hT
  have hT0 : 0 ≤ T := by positivity
  have h0 : (0 : ℝ) ∈ Icc 0 T := left_mem_Icc.2 hT0
  have maps : MapsTo (fun s => ε * s) (Icc 0 T) (Icc 0 1) := fun s hs =>
    ⟨mul_nonneg hε.le hs.1, by
      have := mul_le_mul_of_nonneg_left hs.2 hε.le
      rwa [hT, mul_one_div_cancel hε.ne'] at this⟩
  set k := fun s => m s * ω s with hkd
  have kpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < k s := fun s hs => mul_pos (hm s hs) (hω s hs)
  set J := fun s => action (k (ε * s)) (x s) (p s) with hJ
  set g := fun s => k' s / (2 * k s * ω s) with hg
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have K0 : 0 ≤ K := (abs_nonneg _).trans (hK 0 h01)
  have G0 : 0 ≤ G := (abs_nonneg _).trans (hG 0 h01)
  have H0 : 0 ≤ H := (abs_nonneg _).trans (hH 0 h01)
  have J0 : ∀ s ∈ Icc 0 T, 0 ≤ J s := fun s hs =>
    (abs_nonneg _).trans (abs_mul_le_action (kpos _ (maps hs)))
  have inner : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => ε * s) ε (Icc 0 T) s := fun s _ => by
    simpa using ((hasDerivAt_id s).const_mul ε).hasDerivWithinAt
  have dk : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => k (ε * s)) (k' (ε * s) * ε) (Icc 0 T) s :=
    fun s hs => (hk _ (maps hs)).comp s (inner s hs) maps
  have dg : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => g (ε * s)) (h' (ε * s) * ε) (Icc 0 T) s :=
    fun s hs => (hh _ (maps hs)).comp s (inner s hs) maps
  -- the derivative of the action
  set J' := fun s => ε * k' (ε * s) * (x s ^ 2 - p s ^ 2 / k (ε * s) ^ 2) / 2 with hJ'
  have dJ : ∀ s ∈ Icc 0 T, HasDerivWithinAt J (J' s) (Icc 0 T) s := fun s hs => by
    have k0 := (kpos _ (maps hs)).ne'
    have m0 := (hm _ (maps hs)).ne'
    have w0 := (hω _ (maps hs)).ne'
    refine (((((hx.hasDerivWithinAt_momentum s hs).pow 2).div (dk s hs) k0).add
      ((dk s hs).mul ((hx.hasDerivWithinAt_position s hs).pow 2))).div_const 2).congr_deriv ?_
    simp only [hJ', hkd, Pi.pow_apply]
    field_simp
    ring
  have J'le : ∀ s ∈ Icc 0 T, |J' s| ≤ ε * K * J s := fun s hs => by
    have k0 := kpos _ (maps hs)
    have e : J' s = ε * (k' (ε * s) / k (ε * s))
        * ((k (ε * s) * x s ^ 2 - p s ^ 2 / k (ε * s)) / 2) := by
      simp only [hJ']
      have := k0.ne'
      field_simp
    have b : |(k (ε * s) * x s ^ 2 - p s ^ 2 / k (ε * s)) / 2| ≤ J s := by
      have a1 : 0 ≤ k (ε * s) * x s ^ 2 := mul_nonneg k0.le (sq_nonneg _)
      have a2 : 0 ≤ p s ^ 2 / k (ε * s) := div_nonneg (sq_nonneg _) k0.le
      simp only [hJ, action]
      rw [abs_le]
      constructor <;> linarith
    rw [e, abs_mul, abs_mul, abs_of_pos hε]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hK _ (maps hs)) hε.le) b (abs_nonneg _)
      (mul_nonneg hε.le K0)
  have Jle : ∀ s ∈ Icc 0 T, J s ≤ exp K * J 0 := fun s hs => by
    have dE : ∀ r ∈ Icc 0 T, HasDerivWithinAt (fun r => J r * exp (-(ε * K * r)))
        ((J' r - ε * K * J r) * exp (-(ε * K * r))) (Icc 0 T) r := fun r hr => by
      have he : HasDerivAt (fun r => exp (-(ε * K * r))) (exp (-(ε * K * r)) * -(ε * K)) r := by
        simpa using (((hasDerivAt_id r).const_mul (ε * K)).neg).exp
      refine ((dJ r hr).mul he.hasDerivWithinAt).congr_deriv ?_
      ring
    have anti : AntitoneOn (fun r => J r * exp (-(ε * K * r))) (Icc 0 T) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
        (fun r hr => (dE r hr).continuousWithinAt)
        (fun r hr => (dE r (interior_subset hr)).mono interior_subset)
        fun r hr => mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.2 ((le_abs_self _).trans (J'le r (interior_subset hr)))) (exp_pos _).le
    have h := anti h0 hs hs.1
    simp only [mul_zero, neg_zero, exp_zero, mul_one] at h
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)] at h
    refine h.trans ?_
    rw [mul_comm (exp K)]
    refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (J0 0 h0)
    have := mul_le_mul_of_nonneg_left (maps hs).2 K0
    linarith
  -- the corrected action
  have dI : ∀ s ∈ Icc 0 T, HasDerivWithinAt (fun s => J s + ε * g (ε * s) * (x s * p s))
      (ε * (h' (ε * s) * ε) * (x s * p s)) (Icc 0 T) s := fun s hs => by
    have k0 := (kpos _ (maps hs)).ne'
    have m0 := (hm _ (maps hs)).ne'
    have w0 := (hω _ (maps hs)).ne'
    refine ((dJ s hs).add (((dg s hs).const_mul ε).mul ((hx.hasDerivWithinAt_position s hs).mul
      (hx.hasDerivWithinAt_momentum s hs)))).congr_deriv ?_
    simp only [hJ', hg, hkd, Pi.mul_apply]
    field_simp
    ring
  have I'le : ∀ s ∈ Icc 0 T, |ε * (h' (ε * s) * ε) * (x s * p s)|
      ≤ ε ^ 2 * H * (exp K * J 0) := fun s hs => by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hε,
      show ε * (|h' (ε * s)| * ε) = ε ^ 2 * |h' (ε * s)| by ring]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hH _ (maps hs)) (sq_nonneg _))
      ((abs_mul_le_action (kpos _ (maps hs))).trans (Jle s hs)) (abs_nonneg _)
      (mul_nonneg (sq_nonneg _) H0)
  have corr : ∀ s ∈ Icc 0 T, |ε * g (ε * s) * (x s * p s)| ≤ ε * G * J s := fun s hs => by
    rw [abs_mul, abs_mul, abs_of_pos hε]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hG _ (maps hs)) hε.le)
      (abs_mul_le_action (kpos _ (maps hs))) (abs_nonneg _) (mul_nonneg hε.le G0)
  have main := abs_sub_le_of_abs_deriv_le dI I'le ht
  have c0 := corr 0 h0
  have ct := (corr t ht).trans
    (mul_le_mul_of_nonneg_left (Jle t ht) (mul_nonneg hε.le G0))
  have main' : ε ^ 2 * H * (exp K * J 0) * t ≤ ε * H * (exp K * J 0) := by
    have h1 : ε * t ≤ 1 := (maps ht).2
    have nn : 0 ≤ ε * H * (exp K * J 0) :=
      mul_nonneg (mul_nonneg hε.le H0) (mul_nonneg (exp_pos _).le (J0 0 h0))
    calc ε ^ 2 * H * (exp K * J 0) * t = ε * H * (exp K * J 0) * (ε * t) := by ring
      _ ≤ ε * H * (exp K * J 0) := mul_le_of_le_one_right nn h1
  have e0 : action (m 0 * ω 0) (x 0) (p 0) = J 0 := by simp only [hJ, hkd, mul_zero]
  have et : action (m (ε * t) * ω (ε * t)) (x t) (p t) = J t := rfl
  rw [e0, et]
  have a := abs_le.1 (main.trans main')
  have b := abs_le.1 c0
  have c := abs_le.1 ct
  rw [abs_le]
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

/-- **The adiabatic invariant** for every mass and frequency which are positive and twice
continuously differentiable on `[0, 1]`: the action changes by `O(ε)` during `0 ≤ t ≤ 1/ε`,
uniformly over all motions. -/
theorem exists_abs_action_sub_le {m ω : ℝ → ℝ} (hm : ContDiffOn ℝ 2 m (Icc 0 1))
    (hω : ContDiffOn ℝ 2 ω (Icc 0 1)) (m0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < m s)
    (ω0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ω s) :
    ∃ C, ∀ ε > 0, ∀ x p, IsSlowOscillation m ω ε x p → ∀ t ∈ Icc 0 (1 / ε),
      |action (m (ε * t) * ω (ε * t)) (x t) (p t) - action (m 0 * ω 0) (x 0) (p 0)|
        ≤ C * ε * action (m 0 * ω 0) (x 0) (p 0) := by
  have U : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc one_pos
  set k := fun s => m s * ω s with hk
  set k' := derivWithin k (Icc 0 1) with hk'
  set g := fun s => k' s / (2 * k s * ω s) with hg
  have ck : ContDiffOn ℝ 2 k (Icc 0 1) := hm.mul hω
  have ck' : ContDiffOn ℝ 1 k' (Icc 0 1) := ck.derivWithin U (by norm_num)
  have kne : ∀ s ∈ Icc (0 : ℝ) 1, k s ≠ 0 := fun s hs => (mul_pos (m0 s hs) (ω0 s hs)).ne'
  have den : ∀ s ∈ Icc (0 : ℝ) 1, 2 * k s * ω s ≠ 0 := fun s hs =>
    mul_ne_zero (mul_ne_zero two_ne_zero (kne s hs)) (ω0 s hs).ne'
  have cg : ContDiffOn ℝ 1 g (Icc 0 1) :=
    ck'.div ((contDiffOn_const.mul (ck.of_le one_le_two)).mul (hω.of_le one_le_two)) den
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (ck'.continuousOn.div ck.continuousOn kne)
  obtain ⟨G, hG⟩ := isCompact_Icc.exists_bound_of_continuousOn cg.continuousOn
  obtain ⟨H, hH⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (cg.continuousOn_derivWithin U le_rfl)
  refine ⟨exp K * (G + H) + G, fun ε hε x p hx t ht => ?_⟩
  exact abs_action_sub_le (k' := k') (h' := derivWithin g (Icc 0 1)) m0 ω0
    (fun s hs => (ck.differentiableOn two_ne_zero s hs).hasDerivWithinAt)
    (fun s hs => (cg.differentiableOn one_ne_zero s hs).hasDerivWithinAt)
    hK hG hH hε hx ht

/-! ### The pendulum whose length is slowly shortened -/

/-- The square of the amplitude `θ² + θ'² ℓ/g` of the small oscillation of a pendulum of length
`ℓ`, with angle `θ` and angular momentum `p = ℓ² θ'` per mass. -/
noncomputable def amplitudeSq (g ℓ θ p : ℝ) : ℝ := θ ^ 2 + (p / ℓ ^ 2) ^ 2 * (ℓ / g)

/-- **The amplitude of a slowly shortened pendulum grows like `ℓ^{-3/4}`.** With the length
`ℓ(εt)`, the mass `ℓ²` (moment of inertia) and the frequency `√(g/ℓ)`, the square of the amplitude
of the angle times `ℓ^{3/2}` is constant up to `O(ε)`. -/
theorem exists_pendulum_amplitude {ℓ : ℝ → ℝ} {g : ℝ} (hg : 0 < g)
    (hℓ : ContDiffOn ℝ 2 ℓ (Icc 0 1)) (ℓ0 : ∀ s ∈ Icc (0 : ℝ) 1, 0 < ℓ s) :
    ∃ C, ∀ ε > 0, ∀ θ p, IsSlowOscillation (fun s => ℓ s ^ 2) (fun s => √(g / ℓ s)) ε θ p →
      ∀ t ∈ Icc 0 (1 / ε),
        |amplitudeSq g (ℓ (ε * t)) (θ t) (p t) * ℓ (ε * t) ^ (3 / 2 : ℝ)
            - amplitudeSq g (ℓ 0) (θ 0) (p 0) * ℓ 0 ^ (3 / 2 : ℝ)|
          ≤ C * ε * (amplitudeSq g (ℓ 0) (θ 0) (p 0) * ℓ 0 ^ (3 / 2 : ℝ)) := by
  have q : ∀ s ∈ Icc (0 : ℝ) 1, 0 < g / ℓ s := fun s hs => div_pos hg (ℓ0 s hs)
  obtain ⟨C, hC⟩ := exists_abs_action_sub_le (m := fun s => ℓ s ^ 2)
    (ω := fun s => √(g / ℓ s)) (hℓ.pow 2)
    ((contDiffOn_const.div hℓ fun s hs => (ℓ0 s hs).ne').sqrt fun s hs => (q s hs).ne')
    (fun s hs => pow_pos (ℓ0 s hs) 2) fun s hs => sqrt_pos.2 (q s hs)
  refine ⟨C, fun ε hε θ p h t ht => ?_⟩
  have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x y : ℝ,
      amplitudeSq g (ℓ s) x y * ℓ s ^ (3 / 2 : ℝ)
        = 2 / √g * action (ℓ s ^ 2 * √(g / ℓ s)) x y := fun s hs x y => by
    have l0 := ℓ0 s hs
    obtain ⟨a, a0, ha⟩ : ∃ a : ℝ, 0 < a ∧ ℓ s = a ^ 2 :=
      ⟨√(ℓ s), sqrt_pos.2 l0, (sq_sqrt l0.le).symm⟩
    obtain ⟨b, b0, hb⟩ : ∃ b : ℝ, 0 < b ∧ g = b ^ 2 :=
      ⟨√g, sqrt_pos.2 hg, (sq_sqrt hg.le).symm⟩
    have e1 : √(g / ℓ s) = b / a := by
      rw [ha, hb, ← div_pow, sqrt_sq (div_pos b0 a0).le]
    have e2 : ℓ s ^ (3 / 2 : ℝ) = a ^ 3 := by
      rw [ha, ← rpow_natCast_mul a0.le]
      norm_num
    have e3 : √g = b := by rw [hb, sqrt_sq b0.le]
    rw [amplitudeSq, e1, e2, e3, ha, hb, action]
    have := a0.ne'
    have := b0.ne'
    field_simp
    ring
  have ht' : ε * t ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hε.le ht.1, by
    have := mul_le_mul_of_nonneg_left ht.2 hε.le
    rwa [mul_one_div_cancel hε.ne'] at this⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have k0 := key 0 h01 (θ 0) (p 0)
  rw [key _ ht', k0, ← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / √g),
    mul_left_comm (C * ε)]
  exact mul_le_mul_of_nonneg_left (hC ε hε θ p h t ht) (by positivity)

end PhysicsMath.ClassicalMechanics.SlowChanges
