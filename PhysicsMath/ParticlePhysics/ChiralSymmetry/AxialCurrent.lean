module

public import PhysicsMath.ParticlePhysics.DiracEquation.Gamma5
public import PhysicsMath.ParticlePhysics.DiracEquation.PlaneWaves

/-!
# The axial current of the nucleon and the relation of Goldberger and Treiman

Between nucleon states of momenta `p` and `p'` the axial current is
`ū' (g_A γ^μ γ₅ + g_P q^μ γ₅) u` with `q = p' - p`, and its divergence is
`(2 m_N g_A + q² g_P) ū' γ₅ u`. If the current is conserved and `g_P` has the pole of a massless
pion, `g_P = -2 f g/q² + regular`, then at `q² → 0`: `g_A m_N = f g`.

## Physical assumptions
Inputs: the form of the matrix element with real form factors `g_A(q²)`, `g_P(q²)`; the
**conservation** of the axial current (chiral limit); the **pion pole** of `g_P`, with `g` the
pion–nucleon coupling in `i g N̄ γ₅ τ^a N π^a` and `f` the pion decay constant in
`⟨0|A^a_μ|π^b⟩ = i f q_μ δ^ab` (`f ≈ 92 MeV`, the isovector current having `τ^a/2`); the
regularity of `g_A` and of the rest of `g_P` at `q² → 0`. The nucleons are on the mass shell,
`p̸ u = m_N u`. The relation itself is exact given these inputs.

## Main definitions
- `diracAdjoint γ u`: `ū = u† γ⁰`
- `axialElement γ g_A g_P q u u'`: the matrix element

## Main results
- `axialDivergence_eq`: the divergence
- `exists_pseudoscalar_ne_zero`: for every `q² < 0` there are nucleon states with `ū' γ₅ u ≠ 0`
- `goldberger_treiman`: **the relation of Goldberger and Treiman**

## References
- M. L. Goldberger, S. B. Treiman, *Decay of the Pi Meson*, Phys. Rev. 110, 1178 (1958)
- M. Gell-Mann, M. Lévy, *The axial vector current in beta decay*, Nuovo Cimento 16, 705 (1960)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.ChiralSymmetry

open Matrix Complex Filter PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation
open scoped Topology

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ} {mN : ℝ}

/-- `ū = u† γ⁰`, as a row. -/
def diracAdjoint (γ : Fin 4 → Matrix n n ℂ) (u : n → ℂ) : n → ℂ := star u ᵥ* γ 0

/-- The matrix element `ū' (g_A γ^μ γ₅ + g_P q^μ γ₅) u` of the axial current. -/
def axialElement (γ : Fin 4 → Matrix n n ℂ) (gA gP : ℝ) (q : FourVector) (u u' : n → ℂ)
    (μ : Fin 4) : ℂ :=
  diracAdjoint γ u' ⬝ᵥ ((((gA : ℂ) • γ μ + ((gP * q μ : ℝ) : ℂ) • 1) * gamma5 γ) *ᵥ u)

/-- `(p̸)† γ⁰ = γ⁰ p̸`. -/
private theorem conjTranspose_slash_mul (h : IsGammaFamily γ) (p : FourVector) :
    (slash γ p)ᴴ * γ 0 = γ 0 * slash γ p := by
  have hμ : ∀ μ, (γ μ)ᴴ * γ 0 = γ 0 * γ μ := by
    intro μ
    rw [h.conjTranspose_eq, Matrix.smul_mul]
    rcases eq_or_ne μ 0 with rfl | hμ
    · simp [metricSign]
    have hm : metricSign μ = -1 := by
      revert hμ
      fin_cases μ <;> simp [metricSign]
    rw [hm, h.toIsClifford.mul_eq_neg hμ, ofReal_neg, ofReal_one, neg_smul, one_smul, neg_neg]
  rw [slash, conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, hμ, Complex.star_def, conj_ofReal]

/-- The equation of the adjoint spinor, `ū p̸ = m ū`. -/
theorem diracAdjoint_vecMul_slash (h : IsGammaFamily γ) {p : FourVector} {u : n → ℂ}
    (hu : u ∈ amplitudes γ mN p) :
    diracAdjoint γ u ᵥ* slash γ p = (mN : ℂ) • diracAdjoint γ u := by
  rw [mem_amplitudes] at hu
  rw [diracAdjoint, vecMul_vecMul, ← conjTranspose_slash_mul h, ← vecMul_vecMul,
    ← star_mulVec, hu, star_smul, Complex.star_def, conj_ofReal, smul_vecMul]

/-- **The divergence of the axial current** between nucleon states of the same mass:
`q_μ J^μ = (2 m_N g_A + q² g_P) ū' γ₅ u`. -/
theorem axialDivergence_eq (h : IsGammaFamily γ) (gA gP : ℝ) {p p' : FourVector} {u u' : n → ℂ}
    (hu : u ∈ amplitudes γ mN p) (hu' : u' ∈ amplitudes γ mN p') :
    ∑ μ, ((metricSign μ * (p' - p) μ : ℝ) : ℂ) * axialElement γ gA gP (p' - p) u u' μ
      = ((2 * mN * gA + minkowski (p' - p) (p' - p) * gP : ℝ) : ℂ)
        * (diracAdjoint γ u' ⬝ᵥ (gamma5 γ *ᵥ u)) := by
  set q := p' - p with hq
  -- the contraction of the two terms
  have h1 : ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ) * axialElement γ gA gP q u u' μ
      = (gA : ℂ) * (diracAdjoint γ u' ⬝ᵥ ((slash γ q * gamma5 γ) *ᵥ u))
        + (minkowski q q * gP : ℝ) * (diracAdjoint γ u' ⬝ᵥ (gamma5 γ *ᵥ u)) := by
    have hm : ((minkowski q q * gP : ℝ) : ℂ)
        = ∑ μ, ((metricSign μ * q μ : ℝ) : ℂ) * ((gP * q μ : ℝ) : ℂ) := by
      rw [minkowski_apply, Fin.sum_univ_four]
      simp [metricSign]
      ring
    rw [hm, slash, Matrix.sum_mul, sum_mulVec, dotProduct_sum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [axialElement, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.one_mul, add_mulVec, smul_mulVec, smul_mulVec, smul_mulVec, dotProduct_add,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul]
    ring
  have h2 : diracAdjoint γ u' ⬝ᵥ ((slash γ q * gamma5 γ) *ᵥ u)
      = 2 * mN * (diracAdjoint γ u' ⬝ᵥ (gamma5 γ *ᵥ u)) := by
    have hsub : slash γ q = slash γ p' - slash γ p := by
      simp only [slash, hq, Pi.sub_apply, ← Finset.sum_sub_distrib, ← sub_smul, mul_sub,
        ofReal_sub]
    have hl : diracAdjoint γ u' ⬝ᵥ ((slash γ p' * gamma5 γ) *ᵥ u)
        = mN * (diracAdjoint γ u' ⬝ᵥ (gamma5 γ *ᵥ u)) := by
      rw [← mulVec_mulVec, dotProduct_mulVec, diracAdjoint_vecMul_slash h hu', smul_dotProduct,
        smul_eq_mul]
    have hr : diracAdjoint γ u' ⬝ᵥ ((slash γ p * gamma5 γ) *ᵥ u)
        = -(mN * (diracAdjoint γ u' ⬝ᵥ (gamma5 γ *ᵥ u))) := by
      rw [h.toIsClifford.slash_mul_gamma5, neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
        (mem_amplitudes u).1 hu, mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [hsub, Matrix.sub_mul, sub_mulVec, dotProduct_sub, hl, hr]
    ring
  rw [h1, h2]
  push_cast
  ring

/-- The trace of `p̸' p̸` is `dim · (p · p')`. -/
private theorem trace_slash_mul_slash (h : IsClifford γ) (p p' : FourVector) :
    (slash γ p' * slash γ p).trace = (Fintype.card n : ℂ) * minkowski p' p := by
  have h' := congrArg Matrix.trace (h.slash_mul_slash_add p' p)
  rw [trace_add, trace_mul_comm (slash γ p), trace_smul, trace_one, smul_eq_mul] at h'
  push_cast at h'
  linear_combination h' / 2

/-- For two on-shell momenta with `p · p' ≠ m²` there are states with `ū' γ₅ u ≠ 0`. -/
private theorem exists_pseudoscalar_ne_zero_of [Nonempty n] (h : IsGammaFamily γ)
    {p p' : FourVector} (hp : minkowski p p = mN ^ 2) (hp' : minkowski p' p' = mN ^ 2)
    (hpp : minkowski p' p ≠ mN ^ 2) :
    ∃ u ∈ amplitudes γ mN p, ∃ u' ∈ amplitudes γ mN p',
      diracAdjoint γ u' ⬝ᵥ (gamma5 γ *ᵥ u) ≠ 0 := by
  have hc := h.toIsClifford
  set P : FourVector → Matrix n n ℂ := fun k => slash γ k + (mN : ℂ) • 1 with hP
  have hsol : ∀ k, minkowski k k = mN ^ 2 → ∀ v, P k *ᵥ v ∈ amplitudes γ mN k := by
    intro k hk v
    rw [mem_amplitudes, mulVec_mulVec, ← smul_mulVec]
    congr 1
    simp only [hP, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, hc.slash_mul_self, hk, smul_add,
      smul_smul]
    rw [add_comm, pow_two, ofReal_mul]
  by_contra hcon
  push Not at hcon
  -- then the matrix between the two projections vanishes
  have hbil : ∀ v w : n → ℂ, star w ⬝ᵥ ((γ 0 * (P p' * gamma5 γ * P p)) *ᵥ v) = 0 := by
    intro v w
    have h0 := hcon _ (hsol p hp v) _ (hsol p' hp' w)
    have hH : (P p')ᴴ * γ 0 = γ 0 * P p' := by
      simp only [hP, conjTranspose_add, conjTranspose_smul, conjTranspose_one, Matrix.add_mul,
        Matrix.mul_add, conjTranspose_slash_mul h, Complex.star_def, conj_ofReal, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [diracAdjoint, star_mulVec, vecMul_vecMul, hH, ← dotProduct_mulVec, mulVec_mulVec] at h0
    simpa only [Matrix.mul_assoc, mulVec_mulVec] using h0
  have hzero : γ 0 * (P p' * gamma5 γ * P p) = 0 := by
    refine Matrix.ext fun i j => ?_
    have h0 := hbil (Pi.single j 1) (Pi.single i 1)
    rw [← Pi.single_star, star_one, single_one_dotProduct, mulVec_single_one] at h0
    exact h0
  have h2 : P p' * gamma5 γ * P p = 0 := by
    have h' := congrArg (γ 0 * ·) hzero
    simpa only [← Matrix.mul_assoc (γ 0) (γ 0), hc.gamma_zero_mul_self, Matrix.one_mul,
      Matrix.mul_zero] using h'
  -- move `γ₅` to the left and cancel it
  have h3 : P p' * gamma5 γ = gamma5 γ * ((mN : ℂ) • 1 - slash γ p') := by
    simp only [hP, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, hc.slash_mul_gamma5]
    abel
  have h4 : ((mN : ℂ) • 1 - slash γ p') * P p = 0 := by
    have h' := congrArg (gamma5 γ * ·) h2
    simpa only [h3, ← Matrix.mul_assoc, hc.gamma5_mul_self, Matrix.one_mul, Matrix.mul_zero]
      using h'
  have h5 := congrArg Matrix.trace h4
  have htr : ∀ k, (slash γ k).trace = 0 := fun k => by
    rw [slash, trace_sum]
    exact Finset.sum_eq_zero fun μ _ => by rw [trace_smul, hc.trace_eq_zero, smul_zero]
  simp only [hP, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, trace_sub, trace_add, trace_smul, trace_one, trace_zero,
    htr, trace_slash_mul_slash hc, smul_eq_mul] at h5
  have h6 : (Fintype.card n : ℂ) * ((mN ^ 2 - minkowski p' p : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination h5
  rcases mul_eq_zero.1 h6 with h7 | h7
  · exact Fintype.card_ne_zero (Nat.cast_eq_zero.1 h7)
  · exact hpp (sub_eq_zero.1 (ofReal_eq_zero.1 h7)).symm

/-- **For every momentum transfer `t < 0` there are nucleon states with `ū' γ₅ u ≠ 0`**, so that
the form factors are tested by the matrix element. -/
theorem exists_pseudoscalar_ne_zero [Nonempty n] (h : IsGammaFamily γ) {t : ℝ} (ht : t < 0) :
    ∃ p p' : FourVector, minkowski (p' - p) (p' - p) = t
      ∧ ∃ u ∈ amplitudes γ mN p, ∃ u' ∈ amplitudes γ mN p',
        diracAdjoint γ u' ⬝ᵥ (gamma5 γ *ᵥ u) ≠ 0 := by
  -- the frame in which the momentum of the nucleon is reversed
  set k := √(-t) / 2 with hk
  have hk2 : 4 * k ^ 2 = -t := by
    rw [hk, div_pow, Real.sq_sqrt (neg_nonneg.2 ht.le)]
    ring
  set E := √(mN ^ 2 + k ^ 2) with hE
  have hE2 : E ^ 2 = mN ^ 2 + k ^ 2 := Real.sq_sqrt (by positivity)
  set p : FourVector := ![E, 0, 0, -k] with hp
  set p' : FourVector := ![E, 0, 0, k] with hp'
  have hm : ∀ a b : FourVector, minkowski a b
      = a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3 := fun a b => minkowski_apply a b
  have hpp : minkowski p p = mN ^ 2 := by
    rw [hm]
    simp [hp]
    linear_combination hE2
  have hpp' : minkowski p' p' = mN ^ 2 := by
    rw [hm]
    simp [hp']
    linear_combination hE2
  refine ⟨p, p', ?_, exists_pseudoscalar_ne_zero_of h hpp hpp' ?_⟩
  · rw [hm]
    simp [hp, hp']
    linear_combination (-1 : ℝ) * hk2
  · rw [hm]
    simp [hp, hp']
    intro hc
    have : k ^ 2 = 0 := by linear_combination (hc - hE2) / 2
    linarith

/-- **The relation of Goldberger and Treiman**, `m_N g_A(0) = f g`: from the conservation of the
axial current and the pole of the massless pion in `g_P`. -/
theorem goldberger_treiman [Nonempty n] (h : IsGammaFamily γ) {f g gA0 r0 : ℝ}
    {gA gP r : ℝ → ℝ}
    (hcons : ∀ (p p' : FourVector) (u u' : n → ℂ), u ∈ amplitudes γ mN p →
      u' ∈ amplitudes γ mN p' →
      ∑ μ, ((metricSign μ * (p' - p) μ : ℝ) : ℂ)
        * axialElement γ (gA (minkowski (p' - p) (p' - p))) (gP (minkowski (p' - p) (p' - p)))
          (p' - p) u u' μ = 0)
    (hpole : ∀ t < 0, gP t = -(2 * f * g) / t + r t)
    (hgA : Tendsto gA (𝓝[<] 0) (𝓝 gA0)) (hr : Tendsto r (𝓝[<] 0) (𝓝 r0)) :
    mN * gA0 = f * g := by
  have heq : ∀ t < 0, 2 * mN * gA t + t * r t = 2 * (f * g) := by
    intro t ht
    obtain ⟨p, p', hq, u, hu, u', hu', hne⟩ := exists_pseudoscalar_ne_zero (mN := mN) h ht
    have h0 := hcons p p' u u' hu hu'
    rw [axialDivergence_eq h _ _ hu hu', mul_eq_zero, or_iff_left hne, ofReal_eq_zero, hq,
      hpole t ht] at h0
    have h1 : t * (-(2 * f * g) / t) = -(2 * f * g) := mul_div_cancel₀ _ ht.ne
    linear_combination h0 - h1
  have hid : Tendsto (fun t : ℝ => t) (𝓝[<] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hlim := (hgA.const_mul (2 * mN)).add (hid.mul hr)
  have hconst : Tendsto (fun t => 2 * mN * gA t + t * r t) (𝓝[<] 0) (𝓝 (2 * (f * g))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (heq t ht).symm
  have := tendsto_nhds_unique hlim hconst
  linear_combination this / 2

end PhysicsMath.ParticlePhysics.ChiralSymmetry
