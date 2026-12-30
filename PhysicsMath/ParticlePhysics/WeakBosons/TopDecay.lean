module

public import PhysicsMath.ParticlePhysics.DecaysAndCollisions.NeutrinoElectron
public import PhysicsMath.ParticlePhysics.WeakBosons.Chirality
public import PhysicsMath.ParticlePhysics.WeakBosons.Polarizations
public import PhysicsMath.ParticlePhysics.WeakBosons.TwoBodyRates

/-!
# The decay of the top quark, `t → b W`

The top quark is heavier than the W boson and decays into a real W boson and a bottom quark, whose
mass is neglected, with the amplitude `(g/√2) V_tb ε_μ ū_b γ^μ P_L u_t`. Averaged over the spin of
the top quark,

`Γ = (G m_t³/(8√2 π)) |V_tb|² (1 - x)² (1 + 2x)`, `x = m_W²/m_t² < 1`,

and the fraction of longitudinal W bosons is `1/(1 + 2x)`.

## Physical assumptions
The golden rule; the free Dirac equation for the two quarks; the polarizations of the W boson. The
amplitude `topAmplitude` with the mixing element `V_tb` is an input; its coupling `g` is that of
`Electroweak/`, and `G = 1/(√2 v²)` is `fermiCouplingOfW`.

## Main definitions
- `topAmplitude`, `topSquare`, `topLongitudinalSquare`

## Main results
- `sum_normSq_topAmplitude`: the sum over the spins of the quarks
- `isDecayRate_top_iff`: **the rate**
- `isDecayRate_topLongitudinal_iff`, `top_longitudinal_fraction`: **`Γ_L/Γ = 1/(1 + 2x)`**

## Not covered
The mass of the bottom quark, the corrections of the strong interaction (about `-9%`), the other
decays `t → s W`, `t → d W`.

## References
- I. Bigi, Y. Dokshitzer, V. Khoze, J. Kühn, P. Zerwas, *Production and decay properties of
  ultra-heavy quarks*, Phys. Lett. B **181**, 157 (1986)
- G. L. Kane, G. A. Ladinsky, C.-P. Yuan, *Using the top quark for testing standard-model
  polarization and CP predictions*, Phys. Rev. D **45**, 124 (1992)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.WeakBosons

open Matrix Complex Real PhysicsMath.SpaceTime.Minkowski
  PhysicsMath.ParticlePhysics.DiracEquation PhysicsMath.ParticlePhysics.DecaysAndCollisions
  PhysicsMath.ParticlePhysics.Electroweak

variable {n : Type*} [Fintype n] [DecidableEq n] {γ : Fin 4 → Matrix n n ℂ}

/-- The amplitude `(g/√2) V ε_μ ū_b γ^μ P_L u_t`. -/
noncomputable def topAmplitude (γ : Fin 4 → Matrix n n ℂ) (g : ℝ) (V : ℂ) (ε : FourVector)
    (ub ut : n → ℂ) : ℂ :=
  ((g / √2 : ℝ) : ℂ) * V * diracBar γ ub (slash γ ε * chiralVertex γ 1 0) ut

/-- **The sum over the spins of both quarks** for one polarization, with the momenta `a` of the
bottom and `b` of the top quark: `g² |V|² (2 (ε·a)(ε·b) - (ε·ε)(a·b))`. -/
theorem sum_normSq_topAmplitude (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (g : ℝ)
    (V : ℂ) (ε a b : FourVector) (M M' : ℂ) {ub ut : Fin 2 → n → ℂ}
    (hb : spinSum γ ub = slash γ a + M • 1) (ht : spinSum γ ut = slash γ b + M' • 1) :
    ∑ s, ∑ t, normSq (topAmplitude γ g V ε (ub s) (ut t))
      = g ^ 2 * normSq V
        * (2 * (minkowski ε a * minkowski ε b) - minkowski ε ε * minkowski a b) := by
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have hv : ∀ x y : n → ℂ, diracBar γ x (slash γ ε * chiralVertex γ 1 0) y
      = (2 : ℂ)⁻¹ * diracBar γ x (slash γ ε * (1 - gamma5 γ)) y := by
    intro x y
    have : slash γ ε * chiralVertex γ 1 0 = (2 : ℂ)⁻¹ • (slash γ ε * (1 - gamma5 γ)) := by
      rw [chiralVertex, zero_div, ofReal_zero, zero_smul, add_zero, Matrix.mul_smul, one_div,
        ofReal_inv, ofReal_ofNat]
    rw [this]
    simp only [diracBar, Matrix.mul_smul, smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h1 : ∀ x y : n → ℂ, normSq (topAmplitude γ g V ε x y)
      = g ^ 2 * normSq V / 8 * normSq (diracBar γ x (slash γ ε * (1 - gamma5 γ)) y) := by
    intro x y
    rw [topAmplitude, hv, normSq_mul, normSq_mul, normSq_mul, normSq_ofReal, normSq_inv,
      normSq_ofNat, ← sq, div_pow, h2]
    ring
  simp only [h1, ← Finset.mul_sum]
  rw [sum_normSq_leftCurrent h hcard ε a b M M' hb ht]
  ring

/-- The square of the amplitude, averaged over the spin of the top quark and summed over the spin
of the bottom quark (momentum `p`) and the polarizations of the W boson (momentum `q`). -/
noncomputable def topSquare (γ : Fin 4 → Matrix n n ℂ) (g : ℝ) (V : ℂ)
    (ε : Momentum → Fin 3 → FourVector) (ub : Momentum → Fin 2 → n → ℂ) (ut : Fin 2 → n → ℂ)
    (p q : Momentum) : ℝ :=
  2⁻¹ * ∑ i, ∑ s, ∑ t, normSq (topAmplitude γ g V (ε q i) (ub p s) (ut t))

/-- The same for a longitudinal W boson only. -/
noncomputable def topLongitudinalSquare (γ : Fin 4 → Matrix n n ℂ) (g : ℝ) (V : ℂ) (m : ℝ)
    (ub : Momentum → Fin 2 → n → ℂ) (ut : Fin 2 → n → ℂ) (p q : Momentum) : ℝ :=
  2⁻¹ * ∑ s, ∑ t, normSq (topAmplitude γ g V (longitudinalPolarization m q) (ub p s) (ut t))

/-- The spin sum of the top quark at rest. -/
private theorem spinSum_atRest (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) {M : ℝ}
    {ut : Fin 2 → n → ℂ} (ht : IsSpinorPair γ M (fourMomentum M 0) ut) :
    spinSum γ ut = slash γ (fourMomentum M 0) + (M : ℂ) • 1 :=
  spinSum_fourMomentum h hcard (by rfl) ht

/-- The square of the amplitude for the momenta `p` of the bottom quark and `-p` of the W
boson. -/
private theorem topSquare_back_to_back (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (g : ℝ) (V : ℂ) {M m : ℝ} (hM : 0 ≤ M) (hm : m ≠ 0) {ε : Momentum → Fin 3 → FourVector}
    (hε : ∀ q, IsPolarizationTriple (fourMomentum m q) m (ε q))
    {ub : Momentum → Fin 2 → n → ℂ} (hb : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (ub p))
    {ut : Fin 2 → n → ℂ} (ht : IsSpinorPair γ M (fourMomentum M 0) ut) (p : Momentum) :
    topSquare γ g V ε ub ut p (-p)
      = ‖p‖ * (g ^ 2 * normSq V / 2 * M
        * (1 + 2 * particleEnergy m p * (particleEnergy m p + ‖p‖) / m ^ 2)) := by
  set a := fourMomentum 0 p with ha
  set b := fourMomentum M 0 with hbdef
  set q := fourMomentum m (-p) with hq
  have hqq : minkowski q q = m ^ 2 := minkowski_fourMomentum_self _ _
  have hab : minkowski a b = ‖p‖ * M := by
    rw [ha, hbdef, minkowski_fourMomentum, particleEnergy_massless, particleEnergy_at_rest hM,
      inner_zero_right, sub_zero]
  have haq : minkowski a q = ‖p‖ * (particleEnergy m p + ‖p‖) := by
    rw [ha, hq, minkowski_fourMomentum, particleEnergy_massless, particleEnergy_neg,
      inner_neg_right, real_inner_self_eq_norm_sq]
    ring
  have hbq : minkowski b q = M * particleEnergy m p := by
    rw [hbdef, hq, minkowski_fourMomentum, particleEnergy_at_rest hM, particleEnergy_neg,
      inner_zero_left, sub_zero]
  have h1 : ∀ i, ∑ s, ∑ t, normSq (topAmplitude γ g V (ε (-p) i) (ub p s) (ut t))
      = g ^ 2 * normSq V * (2 * (minkowski a (ε (-p) i) * minkowski b (ε (-p) i))
        - minkowski (ε (-p) i) (ε (-p) i) * minkowski a b) := fun i => by
    rw [sum_normSq_topAmplitude h hcard g V (ε (-p) i) a b 0 M
      (by rw [spinSum_massless h hcard (hb p), zero_smul, add_zero]) (spinSum_atRest h hcard ht),
      minkowski_comm (ε (-p) i) a, minkowski_comm (ε (-p) i) b]
  have h2 : ∑ i, (2 * (minkowski a (ε (-p) i) * minkowski b (ε (-p) i))
        - minkowski (ε (-p) i) (ε (-p) i) * minkowski a b)
      = minkowski a b + 2 * (minkowski a q * minkowski b q) / m ^ 2 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
      (hε (-p)).sum_minkowski_mul hm hqq, (hε (-p)).sum_minkowski_self]
    ring
  rw [topSquare, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, h2, hab, haq, hbq]
  field_simp

/-- The same for a longitudinal W boson. -/
private theorem topLongitudinalSquare_back_to_back (h : IsGammaFamily γ)
    (hcard : Fintype.card n = 4) (g : ℝ) (V : ℂ) {M m : ℝ} (hM : 0 ≤ M) (hm : 0 < m)
    {ub : Momentum → Fin 2 → n → ℂ} (hb : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (ub p))
    {ut : Fin 2 → n → ℂ} (ht : IsSpinorPair γ M (fourMomentum M 0) ut) {p : Momentum}
    (hp : p ≠ 0) :
    topLongitudinalSquare γ g V m ub ut p (-p)
      = ‖p‖ * (g ^ 2 * normSq V / 2 * M
        * (1 + 2 * ‖p‖ * (particleEnergy m p + ‖p‖) / m ^ 2)) := by
  set a := fourMomentum 0 p with ha
  set b := fourMomentum M 0 with hbdef
  set e := longitudinalPolarization m (-p) with he
  have hr : ‖p‖ ≠ 0 := norm_ne_zero_iff.2 hp
  have hE : particleEnergy m p ^ 2 = ‖p‖ ^ 2 + m ^ 2 := Mathematics.shellEnergy_sq _ _
  have hab : minkowski a b = ‖p‖ * M := by
    rw [ha, hbdef, minkowski_fourMomentum, particleEnergy_massless, particleEnergy_at_rest hM,
      inner_zero_right, sub_zero]
  have hee : minkowski e e = -1 := by
    rw [he, longitudinalPolarization, minkowski_fourVec, particleEnergy_neg, norm_neg,
      real_inner_self_eq_norm_sq, norm_smul, norm_neg, mul_pow, Real.norm_eq_abs, sq_abs]
    have := hm.ne'
    field_simp
    linear_combination -hE
  have hae : minkowski e a = ‖p‖ * (particleEnergy m p + ‖p‖) / m := by
    rw [he, ha, longitudinalPolarization, fourMomentum_eq_fourVec, minkowski_fourVec,
      particleEnergy_massless, particleEnergy_neg, norm_neg, real_inner_smul_left,
      inner_neg_left, real_inner_self_eq_norm_sq]
    have := hm.ne'
    field_simp
    ring
  have hbe : minkowski e b = M * ‖p‖ / m := by
    rw [he, hbdef, longitudinalPolarization, fourMomentum_eq_fourVec, minkowski_fourVec,
      particleEnergy_at_rest hM, inner_zero_right, sub_zero, norm_neg]
    ring
  rw [topLongitudinalSquare, ← he, sum_normSq_topAmplitude h hcard g V e a b 0 M
    (by rw [spinSum_massless h hcard (hb p), zero_smul, add_zero]) (spinSum_atRest h hcard ht),
    hee, hae, hbe, hab]
  field_simp
  ring

/-- The momentum `|p| = M(1 - x)/2` and the energy of the W boson, `M(1 + x)/2`. -/
private theorem top_energy {M m : ℝ} (hm : 0 < m) (hM : m < M) :
    particleEnergy m ((!₂[(M ^ 2 - m ^ 2) / (2 * M), 0, 0] : Momentum))
        = (M ^ 2 + m ^ 2) / (2 * M)
      ∧ ‖(!₂[(M ^ 2 - m ^ 2) / (2 * M), 0, 0] : Momentum)‖ = (M ^ 2 - m ^ 2) / (2 * M) := by
  have hM0 : 0 < M := hm.trans hM
  have hr : 0 ≤ (M ^ 2 - m ^ 2) / (2 * M) :=
    div_nonneg (sub_nonneg.2 (pow_le_pow_left₀ hm.le hM.le 2)) (mul_pos two_pos hM0).le
  have hn : ‖(!₂[(M ^ 2 - m ^ 2) / (2 * M), 0, 0] : Momentum)‖
      = (M ^ 2 - m ^ 2) / (2 * M) := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs,
      sq_abs]
    rw [zero_pow two_ne_zero, add_zero, add_zero, sqrt_sq hr]
  refine ⟨?_, hn⟩
  rw [particleEnergy, hn, Mathematics.shellEnergy,
    show ((M ^ 2 - m ^ 2) / (2 * M)) ^ 2 + m ^ 2 = ((M ^ 2 + m ^ 2) / (2 * M)) ^ 2 by
      field_simp
      ring,
    sqrt_sq (by positivity)]

/-- **The rate of `t → b W`** for `0 < m < M`:
`Γ = |V|² (g² M³/(64 π m²)) (1 - x)² (1 + 2x)` with `x = m²/M²`. -/
theorem isDecayRate_top_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4) (g : ℝ) (V : ℂ)
    {M m Γ : ℝ} (hm : 0 < m) (hM : m < M) {ε : Momentum → Fin 3 → FourVector}
    (hε : ∀ q, IsPolarizationTriple (fourMomentum m q) m (ε q))
    {ub : Momentum → Fin 2 → n → ℂ} (hb : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (ub p))
    {ut : Fin 2 → n → ℂ} (ht : IsSpinorPair γ M (fourMomentum M 0) ut) :
    IsDecayRate₂ M 0 m (topSquare γ g V ε ub ut) Γ
      ↔ Γ = g ^ 2 * normSq V * M ^ 3 / (64 * π * m ^ 2)
          * (1 - m ^ 2 / M ^ 2) ^ 2 * (1 + 2 * (m ^ 2 / M ^ 2)) := by
  have hM0 : 0 < M := hm.trans hM
  rw [isDecayRate₂_massless_massive_iff (h := fun r => g ^ 2 * normSq V / 2 * M
      * (1 + 2 * Mathematics.shellEnergy m r * (Mathematics.shellEnergy m r + r) / m ^ 2))
    hm hM (by fun_prop) (fun p _ => by
      rw [topSquare_back_to_back h hcard g V hM0.le hm.ne' hε hb ht]
      simp only [particleEnergy])]
  obtain ⟨hE, hn⟩ := top_energy hm hM
  rw [particleEnergy, hn] at hE
  refine Eq.congr_right ?_
  rw [hE]
  have := pi_ne_zero
  have := hM0.ne'
  have := hm.ne'
  field_simp
  ring

/-- **The rate into a longitudinal W boson**: `Γ_L = |V|² (g² M³/(64 π m²)) (1 - x)²`. -/
theorem isDecayRate_topLongitudinal_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    (g : ℝ) (V : ℂ) {M m Γ : ℝ} (hm : 0 < m) (hM : m < M)
    {ub : Momentum → Fin 2 → n → ℂ} (hb : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (ub p))
    {ut : Fin 2 → n → ℂ} (ht : IsSpinorPair γ M (fourMomentum M 0) ut) :
    IsDecayRate₂ M 0 m (topLongitudinalSquare γ g V m ub ut) Γ
      ↔ Γ = g ^ 2 * normSq V * M ^ 3 / (64 * π * m ^ 2) * (1 - m ^ 2 / M ^ 2) ^ 2 := by
  have hM0 : 0 < M := hm.trans hM
  rw [isDecayRate₂_massless_massive_iff (h := fun r => g ^ 2 * normSq V / 2 * M
      * (1 + 2 * r * (Mathematics.shellEnergy m r + r) / m ^ 2))
    hm hM (by fun_prop) (fun p hp => by
      rw [topLongitudinalSquare_back_to_back h hcard g V hM0.le hm hb ht hp]
      simp only [particleEnergy])]
  obtain ⟨hE, hn⟩ := top_energy hm hM
  rw [particleEnergy, hn] at hE
  refine Eq.congr_right ?_
  rw [hE]
  have := pi_ne_zero
  have := hM0.ne'
  have := hm.ne'
  field_simp
  ring

/-- **The rate with the Fermi constant**, `m_W = g v/2`:
`Γ = (G m_t³/(8√2 π)) |V|² (1 - x)² (1 + 2x)`. -/
theorem isDecayRate_top_fermi_iff (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {g v : ℝ} (hgv : 0 < wMass g v) (V : ℂ) {M Γ : ℝ}
    (hM : wMass g v < M) {ε : Momentum → Fin 3 → FourVector}
    (hε : ∀ q, IsPolarizationTriple (fourMomentum (wMass g v) q) (wMass g v) (ε q))
    {ub : Momentum → Fin 2 → n → ℂ} (hb : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (ub p))
    {ut : Fin 2 → n → ℂ} (ht : IsSpinorPair γ M (fourMomentum M 0) ut) :
    IsDecayRate₂ M 0 (wMass g v) (topSquare γ g V ε ub ut) Γ
      ↔ Γ = fermiCouplingOfW g v * M ^ 3 / (8 * √2 * π) * normSq V
          * (1 - wMass g v ^ 2 / M ^ 2) ^ 2 * (1 + 2 * (wMass g v ^ 2 / M ^ 2)) := by
  have hg : g ≠ 0 := fun h0 => by simp [h0, wMass] at hgv
  rw [isDecayRate_top_iff h hcard g V hgv hM hε hb ht]
  refine Eq.congr_right ?_
  have h2 : √2 ^ 2 = (2 : ℝ) := sq_sqrt zero_le_two
  have : (√2 : ℝ) ≠ 0 := (sqrt_pos.2 two_pos).ne'
  have hw : wMass g v ≠ 0 := hgv.ne'
  have hG : g ^ 2 = 4 * √2 * fermiCouplingOfW g v * wMass g v ^ 2 := by
    rw [fermiCouplingOfW]
    field_simp
    rw [h2]
    ring
  have := pi_ne_zero
  have := (hgv.trans hM).ne'
  rw [hG]
  field_simp
  rw [h2]
  ring

/-- **The fraction of longitudinal W bosons** is `1/(1 + 2x)` with `x = m_W²/m_t²`. -/
theorem top_longitudinal_fraction (h : IsGammaFamily γ) (hcard : Fintype.card n = 4)
    {g : ℝ} (hg : g ≠ 0) {V : ℂ} (hV : V ≠ 0) {M m Γ ΓL : ℝ} (hm : 0 < m) (hM : m < M)
    {ε : Momentum → Fin 3 → FourVector}
    (hε : ∀ q, IsPolarizationTriple (fourMomentum m q) m (ε q))
    {ub : Momentum → Fin 2 → n → ℂ} (hb : ∀ p, IsSpinorPair γ 0 (fourMomentum 0 p) (ub p))
    {ut : Fin 2 → n → ℂ} (ht : IsSpinorPair γ M (fourMomentum M 0) ut)
    (hΓ : IsDecayRate₂ M 0 m (topSquare γ g V ε ub ut) Γ)
    (hΓL : IsDecayRate₂ M 0 m (topLongitudinalSquare γ g V m ub ut) ΓL) :
    ΓL / Γ = 1 / (1 + 2 * (m ^ 2 / M ^ 2)) := by
  rw [isDecayRate_top_iff h hcard g V hm hM hε hb ht] at hΓ
  rw [isDecayRate_topLongitudinal_iff h hcard g V hm hM hb ht] at hΓL
  have hM0 : 0 < M := hm.trans hM
  have hx : m ^ 2 / M ^ 2 < 1 :=
    (div_lt_one (pow_pos hM0 2)).2 (pow_lt_pow_left₀ hM hm.le two_ne_zero)
  have h1 : g ^ 2 * normSq V * M ^ 3 / (64 * π * m ^ 2) * (1 - m ^ 2 / M ^ 2) ^ 2 ≠ 0 := by
    refine mul_ne_zero (div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hg)
      (normSq_pos.2 hV).ne') (pow_ne_zero 3 hM0.ne')) ?_) (pow_ne_zero 2 (sub_pos.2 hx).ne')
    exact mul_ne_zero (by positivity) (pow_ne_zero 2 hm.ne')
  rw [hΓ, hΓL, div_mul_cancel_left₀ h1, one_div]

end PhysicsMath.ParticlePhysics.WeakBosons
