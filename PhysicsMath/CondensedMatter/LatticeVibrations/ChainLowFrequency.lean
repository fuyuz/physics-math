module

public import PhysicsMath.CondensedMatter.LatticeVibrations.Chain
public import PhysicsMath.CondensedMatter.LatticeVibrations.ModeCounting
public import PhysicsMath.Mathematics.UniformAverageBounded

/-!
# Low frequencies of a chain that is not periodic

A chain with masses `m j` and springs `K j` (between the masses `j` and `j+1`), and its periodic
approximants: the ring of the first `N` masses and springs. Suppose that `m` is bounded away from
zero and `K` is bounded and bounded away from zero, and that the averages of `m` and of `1/K` over
`ℓ` consecutive sites tend to `⟨m⟩` and `⟨1/K⟩` as `ℓ → ∞`, **uniformly in where the block
starts** (`HasUniformAverage`; then `m` is bounded too). Then at low frequency the chain cannot
be told from a uniform one with sound speed
`c = 1/√(⟨m⟩⟨1/K⟩)`: the fraction `n_N(ω)` of modes with frequency at most `ω` satisfies

`n_N(ω)/ω → √(⟨m⟩⟨1/K⟩)/π`,

where first `N → ∞` and then `ω → 0`; the limit of `n_N(ω)` as `N → ∞` for fixed `ω` is not claimed
to exist.

The uniformity cannot be replaced by the existence of the averages `(1/N) ∑_{j<N}` alone: in a
chain made of ever longer stretches of two materials these may exist although a mode of a fixed low
frequency sees one material only, over many wavelengths. (This remark is not proved here.)

The proof uses two facts. A state of low energy varies slowly, so the masses can be replaced by
their average. The duality of `Chain.lean` exchanges masses and springs, so the springs can be
replaced as well.

## Physical assumptions
- The principle of stationary action (through `OscillatingSystem`).

## Not covered
Higher frequencies, where the spectrum of a quasiperiodic chain can be a Cantor set; chains in which
the averages exist only on average or almost surely (disorder); phasons; higher dimensions.

## Main results
- `eventually_chainCount_average`: homogenization of the masses
- `eventually_chain_low_frequency`
- `eventually_mechanical_chain_low_frequency`: chains built on a mechanical word, in particular the
  Fibonacci chain (`eventually_fibonacci_chain_low_frequency`)

## References
- M. Lothaire, *Algebraic Combinatorics on Words*, ch. 2 (mechanical words)
-/

@[expose] public section

open Real Filter MeasureTheory PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.Oscillations
open scoped Topology

namespace PhysicsMath.CondensedMatter.LatticeVibrations

/-- A sum over the ring is the sum over the first `N` integers. -/
private theorem sum_zmod_eq {N : ℕ} [NeZero N] (g : ZMod N → ℝ) :
    ∑ j, g j = ∑ j ∈ Finset.range N, g (j : ZMod N) := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := NeZero.ne N; omega⟩
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => congrArg g (ZMod.natCast_zmod_val j).symm

/-- On a ring of at least `ℓ₀` sites, the kinetic energy with masses `m j` differs little from that
with the average mass, for displacements of low potential energy. -/
private theorem exists_abs_ringMass_sub_le {m : ℕ → ℝ} {a M : ℝ} (hm : HasUniformAverage m a)
    (hM : ∀ j, |m j - a| ≤ M) {ε : ℝ} (hε : 0 < ε) :
    ∃ ℓ₀ : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) [NeZero N], ℓ₀ ≤ N → ∀ q : Site 1 N → ℝ,
      |ringMass (fun j => m j.val) q - ringMass (fun _ => a) q|
        ≤ ε * ringMass (fun _ => 1) q + C * ringStiffness (fun _ => 1) q := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  set δ := ε / 4 with hδ
  set η := ε / (2 * (M + 1)) with hη
  have hδ0 : 0 < δ := by positivity
  have hη0 : 0 < η := by positivity
  obtain ⟨ℓ₁, h₁⟩ := hm δ hδ0
  set ℓ := ℓ₁ + 1 with hℓ
  refine ⟨ℓ, (2 * δ + M * (1 + 1 / η)) * (2 * ℓ : ℝ) ^ 2, by positivity, fun N _ hN q => ?_⟩
  set q' : ℕ → ℝ := fun j => q (ringSite (j : ZMod N)) with hq'
  have h := abs_sum_sub_mul_sq_le (f := m) (q := q') (ℓ := ℓ) (by omega) hM hη0 hδ0.le
    (fun L hL s => h₁ L (by omega) s) hN
  have e1 : ringMass (fun j => m j.val) q - ringMass (fun _ => a) q
      = ∑ j ∈ Finset.range N, (m j - a) * q' j ^ 2 := by
    rw [ringMass, ringMass, ← Finset.sum_sub_distrib, sum_zmod_eq]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [ZMod.val_cast_of_lt (Finset.mem_range.1 hj), hq']
    ring
  have e2 : ringMass (fun _ => 1) q = ∑ j ∈ Finset.range N, q' j ^ 2 := by
    rw [ringMass, sum_zmod_eq]
    exact Finset.sum_congr rfl fun j _ => one_mul _
  have e3 : ∑ j ∈ Finset.range (N - 1), (q' (j + 1) - q' j) ^ 2
      ≤ ringStiffness (fun _ => 1) q := by
    rw [ringStiffness, sum_zmod_eq]
    simp only [one_mul, hq', Nat.cast_add, Nat.cast_one]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le _ _))
      fun _ _ _ => sq_nonneg _
  rw [e1, e2]
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)) ?_)
  · have : M * η ≤ ε / 2 := by
      rw [hη, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    rw [hδ]
    linarith
  · rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left e3 (sq_nonneg _)) (by positivity)

/-- **Homogenization of the masses**: at low frequency, the masses `m j` can be replaced by their
uniform average `a`, whatever the springs, as long as they are bounded below. The frequencies change
by a factor close to one. -/
theorem eventually_chainCount_average {m : ℕ → ℝ} {a m₁ κ : ℝ} (hm : HasUniformAverage m a)
    (hm₁ : 0 < m₁) (hlo : ∀ j, m₁ ≤ m j) (hκ : 0 < κ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t₀ > 0, ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → ∀ k : ZMod N → ℝ, (∀ j, κ ≤ k j) →
      ∀ t, 0 ≤ t → t ≤ t₀ →
        chainCount (fun j => m j.val) k t ≤ chainCount (fun _ => a) k ((1 + ε) * t) ∧
          chainCount (fun _ => a) k t ≤ chainCount (fun j => m j.val) k ((1 + ε) * t) := by
  have ha : 0 < a := hm₁.trans_le (hm.le_of_forall_le hlo)
  obtain ⟨M, hM⟩ := hm.exists_abs_sub_le
  set m₂ := a + M with hm₂def
  have hhi : ∀ j, m j ≤ m₂ := fun j => by linarith [(abs_le.1 (hM j)).2]
  have hm₂ : 0 < m₂ := hm₁.trans_le ((hlo 0).trans (hhi 0))
  -- the size of the error that is allowed
  set e := min (ε * a / (2 * (1 + ε))) (a / 4) with he
  have he0 : 0 < e := lt_min (by positivity) (by positivity)
  have he1 : e ≤ ε * a / (2 * (1 + ε)) := min_le_left _ _
  have he2 : e ≤ a / 4 := min_le_right _ _
  have he3 : 2 * e * (1 + ε) ≤ ε * a := by
    rw [le_div_iff₀ (by positivity)] at he1
    linarith
  obtain ⟨N₀, C, hC, h⟩ := exists_abs_ringMass_sub_le hm hM (half_pos he0)
  set T := max m₂ a with hT
  have hT0 : 0 < T := lt_max_of_lt_right ha
  set t₀ := e * κ / (2 * ((C + 1) * T)) with ht₀
  refine ⟨t₀, by positivity, N₀, fun N _ hN k hk t ht htt => ?_⟩
  -- for a state of low energy the two kinetic energies are close
  have close : ∀ (q : Site 1 N → ℝ) (b : ℝ), 0 ≤ b → b ≤ T →
      ringStiffness k q ≤ t * (b * ringMass (fun _ => 1) q) →
      |ringMass (fun j => m j.val) q - ringMass (fun _ => a) q|
        ≤ e * ringMass (fun _ => 1) q := by
    intro q b hb0 hb hq
    set Q := ringMass (fun _ => 1) q with hQ
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ => mul_nonneg zero_le_one (sq_nonneg _)
    set D := ringStiffness (fun _ => 1) q with hD
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ => mul_nonneg zero_le_one (sq_nonneg _)
    have h1 : κ * D ≤ ringStiffness k q := by
      rw [hD, ringStiffness, ringStiffness, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (hk j) (sq_nonneg _)
    have h2 : κ * D ≤ t₀ * (T * Q) :=
      h1.trans (hq.trans (mul_le_mul htt (mul_le_mul_of_nonneg_right hb hQ0)
        (mul_nonneg hb0 hQ0) (ht.trans htt)))
    have h3 : C * D ≤ e / 2 * Q := by
      have h4 : t₀ * (T * Q) = e * κ / (2 * (C + 1)) * Q := by
        rw [ht₀]
        have := hT0.ne'
        field_simp
      have h5 : D ≤ e / (2 * (C + 1)) * Q := by
        refine le_of_mul_le_mul_left ?_ hκ
        refine (h2.trans_eq h4).trans_eq ?_
        ring
      refine (mul_le_mul_of_nonneg_left h5 hC).trans ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hQ0
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    exact (h N hN q).trans (by linarith)
  have hconst : ∀ q : Site 1 N → ℝ, ringMass (fun _ => a) q = a * ringMass (fun _ => 1) q := by
    intro q
    rw [ringMass, ringMass, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [one_mul]
  constructor
  · refine formCount_le_of_injective ringMass_zero ringStiffness_zero LinearMap.id
      Function.injective_id fun q hq => ?_
    rw [LinearMap.id_apply]
    have hQ0 : 0 ≤ ringMass (fun _ => 1) q :=
      Finset.sum_nonneg fun j _ => mul_nonneg zero_le_one (sq_nonneg _)
    have hup : ringMass (fun j => m j.val) q ≤ m₂ * ringMass (fun _ => 1) q := by
      rw [ringMass, ringMass, Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right (hhi _) (sq_nonneg _)
    have hc := abs_le.1 (close q m₂ hm₂.le (le_max_left _ _)
      (hq.trans (mul_le_mul_of_nonneg_left hup ht)))
    refine hq.trans ?_
    rw [hconst, mul_comm (1 + ε), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht
    rw [hconst] at hc
    have hee : e ≤ ε * a := by
      refine he1.trans ?_
      rw [div_le_iff₀ (by positivity)]
      have h0 : 0 ≤ ε * a := by positivity
      nlinarith [mul_nonneg h0 hε.le]
    nlinarith [hc.2, mul_le_mul_of_nonneg_right hee hQ0]
  · refine formCount_le_of_injective ringMass_zero ringStiffness_zero LinearMap.id
      Function.injective_id fun q hq => ?_
    rw [LinearMap.id_apply]
    have hQ0 : 0 ≤ ringMass (fun _ => 1) q :=
      Finset.sum_nonneg fun j _ => mul_nonneg zero_le_one (sq_nonneg _)
    rw [hconst] at hq
    have hc := abs_le.1 (close q a ha.le (le_max_right _ _) hq)
    refine hq.trans ?_
    rw [mul_comm (1 + ε), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ ht
    rw [hconst] at hc
    have key : a ≤ (1 + ε) * (a - e) := by nlinarith
    nlinarith [hc.1, mul_le_mul_of_nonneg_right key hQ0]

/-- The ring with equal masses and springs is the uniform crystal in one dimension. -/
theorem ringSystem_const {N : ℕ} [NeZero N] {a : ℝ} (ha : 0 < a) (K : ℝ) :
    ringSystem (N := N) (fun _ => a) (fun _ => ha) (fun _ => K) = crystal 1 ha K := by
  unfold ringSystem crystal
  rfl

/-- The modes of the uniform ring. -/
theorem chainCount_const {N : ℕ} [NeZero N] {a K : ℝ} (ha : 0 < a) (hK : 0 ≤ K) {v : ℝ}
    (hv : 0 ≤ v) :
    chainCount (fun _ : ZMod N => a) (fun _ => K) (v ^ 2)
      = Nat.card {k : Site 1 N // dispersion √(K / a) (latticePoint k) ≤ v} := by
  obtain ⟨n, hn⟩ : ∃ n : NormalModes (ringSystem (N := N) (fun _ => a) (fun _ => ha) fun _ => K)
      (Site 1 N), ∀ k, n.eigenvalue k = (crystalModes 1 N ha K).eigenvalue k := by
    rw [ringSystem_const ha K]
    exact ⟨crystalModes 1 N ha K, fun _ => rfl⟩
  rw [chainCount_eq_modes (fun _ => ha) n]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun k => ?_)
  rw [hn, eigenvalue_crystalModes_eq ha K hK,
    sq_le_sq₀ (dispersion_nonneg (Real.sqrt_nonneg _) _) hv]

theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  have h : Gamma ((1 : ℝ) / 2 + 1) = √π / 2 := by
    rw [Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have hπ : √π ≠ 0 := (Real.sqrt_pos.2 pi_pos).ne'
  rw [unitBallVolume, measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin,
    ENNReal.ofReal_one, one_pow, one_mul, pow_one, Nat.cast_one, h,
    ENNReal.toReal_ofReal (by positivity)]
  field_simp

/-- The density of modes of the uniform chain with the mass `a` and the compliance `κ` per site,
at low frequency. -/
private theorem tendsto_integratedDensity_chain {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) :
    Tendsto (fun x => integratedDensity 1 (√(κ⁻¹ / a)) x / x) (𝓝[>] 0) (𝓝 (√(a * κ) / π)) := by
  have hπ := pi_pos
  have hc0 : 0 < √(κ⁻¹ / a) := Real.sqrt_pos.2 (div_pos (inv_pos.2 hκ) ha)
  have h := tendsto_integratedDensity_div (d := 1) hc0
  have e : unitBallVolume 1 / (2 * π * √(κ⁻¹ / a)) ^ 1 = √(a * κ) / π := by
    have h1 : √(a * κ) * √(κ⁻¹ / a) = 1 := by
      rw [← Real.sqrt_mul (mul_nonneg ha.le hκ.le)]
      have : a * κ * (κ⁻¹ / a) = 1 := by
        have := ha.ne'
        have := hκ.ne'
        field_simp
      rw [this, Real.sqrt_one]
    rw [unitBallVolume_one, pow_one, div_eq_div_iff (by positivity) hπ.ne']
    linear_combination (-2 * π) * h1
  simpa only [pow_one, ← e] using h

/-- **The count of a chain lies between those of the uniform chain** at the frequencies
`w/(1+e)` and `(1+e)w`, if the masses of the chain and the masses of its dual may be replaced by
their averages `a` and `κ` at the cost of a factor `1 + e` in `ω²`. -/
private theorem chainCount_between_uniform {M : ℕ} [NeZero M] {mN KN : ZMod M → ℝ}
    {a κ e w : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hKN : ∀ j, 0 < KN j) (he : 0 ≤ e) (hw : 0 ≤ w)
    (h₁ : ∀ t, 0 ≤ t → t ≤ (1 + e) * w ^ 2 →
      chainCount mN KN t ≤ chainCount (fun _ => a) KN ((1 + e) * t) ∧
        chainCount (fun _ => a) KN t ≤ chainCount mN KN ((1 + e) * t))
    (h₂ : ∀ t, 0 ≤ t → t ≤ (1 + e) * w ^ 2 →
      chainCount (fun j => (KN j)⁻¹) (fun _ => a⁻¹) t
          ≤ chainCount (fun _ : ZMod M => κ) (fun _ => a⁻¹) ((1 + e) * t) ∧
        chainCount (fun _ : ZMod M => κ) (fun _ => a⁻¹) t
          ≤ chainCount (fun j => (KN j)⁻¹) (fun _ => a⁻¹) ((1 + e) * t)) :
    chainCount (fun _ : ZMod M => a) (fun _ => κ⁻¹) ((w / (1 + e)) ^ 2) ≤ chainCount mN KN (w ^ 2)
      ∧ chainCount mN KN (w ^ 2)
        ≤ chainCount (fun _ : ZMod M => a) (fun _ => κ⁻¹) (((1 + e) * w) ^ 2) := by
  have h1e : 0 < 1 + e := by linarith
  set lo := w / (1 + e) with hlo
  have hlo0 : 0 ≤ lo := div_nonneg hw h1e.le
  have hlow : lo ≤ w := div_le_self hw (by linarith)
  have hainv : ∀ _ : ZMod M, 0 < a⁻¹ := fun _ => inv_pos.2 ha
  have hw2e : w ^ 2 ≤ (1 + e) * w ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by linarith)
  have hsq_up : (1 + e) * ((1 + e) * w ^ 2) = ((1 + e) * w) ^ 2 := by ring
  have hsq_lo : (1 + e) * ((1 + e) * lo ^ 2) = w ^ 2 := by
    rw [hlo]
    have := h1e.ne'
    field_simp
  have hlo2 : lo ^ 2 ≤ (1 + e) * w ^ 2 := (pow_le_pow_left₀ hlo0 hlow 2).trans hw2e
  have hlo3 : (1 + e) * lo ^ 2 ≤ (1 + e) * w ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlo0 hlow 2) h1e.le
  constructor
  · refine (chainCount_le_chainCount_dual (fun _ => ha) (fun _ => inv_pos.2 hκ) _).trans ?_
    simp only [inv_inv]
    refine ((h₂ (lo ^ 2) (sq_nonneg _) hlo2).2).trans ?_
    refine (chainCount_le_chainCount_dual (fun j => inv_pos.2 (hKN j)) hainv _).trans ?_
    simp only [inv_inv]
    refine (chainCount_shift_le a KN _).trans ?_
    rw [← hsq_lo]
    exact (h₁ ((1 + e) * lo ^ 2) (by positivity) hlo3).2
  · refine ((h₁ (w ^ 2) (sq_nonneg _) hw2e).1).trans ?_
    refine (chainCount_le_chainCount_dual (fun _ => ha) hKN _).trans ?_
    refine ((h₂ ((1 + e) * w ^ 2) (by positivity) le_rfl).1).trans ?_
    rw [hsq_up]
    refine (chainCount_le_chainCount_dual (fun _ => hκ) hainv _).trans_eq ?_
    simp only [inv_inv]

/-- **The uniform chain in a narrow window of frequencies**: there is a factor `1 + e` close to one
such that the counts at the frequencies `w/(1+e)` and `(1+e)w`, divided by `w`, are within `ε` of
`√(aκ)/π`. -/
private theorem exists_uniform_chain_window {a κ ε : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hε : 0 < ε) :
    ∃ e > 0, ∃ w₁ > 0, ∀ w, 0 < w → w < w₁ → ∀ᶠ N : ℕ in atTop,
      √(a * κ) / π - ε < (chainCount (fun _ : ZMod (N + 1) => a) (fun _ => κ⁻¹)
          ((w / (1 + e)) ^ 2) : ℝ) / ((N : ℝ) + 1) / w ∧
        (chainCount (fun _ : ZMod (N + 1) => a) (fun _ => κ⁻¹) (((1 + e) * w) ^ 2) : ℝ)
          / ((N : ℝ) + 1) / w < √(a * κ) / π + ε := by
  set c := √(κ⁻¹ / a) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (div_pos (inv_pos.2 hκ) ha)
  set L := √(a * κ) / π with hL
  have hL0 : 0 < L := div_pos (Real.sqrt_pos.2 (mul_pos ha hκ)) pi_pos
  have hdens : Tendsto (fun x => integratedDensity 1 c x / x) (𝓝[>] 0) (𝓝 L) :=
    tendsto_integratedDensity_chain ha hκ
  -- the factor by which the frequencies may change
  set e := min 1 (ε / (4 * (L + ε))) with he
  have he0 : 0 < e := lt_min one_pos (by positivity)
  have he1 : e * (4 * (L + ε)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h1e : 0 < 1 + e := by linarith
  -- the density of the uniform chain near zero
  obtain ⟨x₀, hx₀, hx⟩ : ∃ x₀ > 0, ∀ x, 0 < x → x < x₀ →
      |integratedDensity 1 c x / x - L| < ε / 4 := by
    have h := Metric.tendsto_nhdsWithin_nhds.1 hdens (ε / 4) (by positivity)
    obtain ⟨δ, hδ, h⟩ := h
    refine ⟨δ, hδ, fun x hx0 hxδ => ?_⟩
    have := h (Set.mem_Ioi.2 hx0) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hx0])
    rwa [Real.dist_eq] at this
  refine ⟨e, he0, x₀ / (1 + e), div_pos hx₀ h1e, fun w hw hw1 => ?_⟩
  set up := (1 + e) * w with hup
  set lo := w / (1 + e) with hlo
  have hup0 : 0 < up := mul_pos h1e hw
  have hlo0 : 0 < lo := div_pos hw h1e
  have hupx : up < x₀ := by
    rw [hup, mul_comm]
    exact (lt_div_iff₀ h1e).1 hw1
  have hlox : lo < x₀ :=
    lt_of_le_of_lt ((div_le_self hw.le (by linarith)).trans
      (le_mul_of_one_le_left hw.le (by linarith))) hupx
  -- the limits of the uniform counts
  have hA := abs_lt.1 (hx up hup0 hupx)
  have hB := abs_lt.1 (hx lo hlo0 hlox)
  have hupper : integratedDensity 1 c up / w < L + ε := by
    have h : integratedDensity 1 c up / w = (1 + e) * (integratedDensity 1 c up / up) := by
      rw [hup]
      have := h1e.ne'
      have := hw.ne'
      field_simp
    rw [h]
    refine lt_of_lt_of_le (mul_lt_mul_of_pos_left (by linarith [hA.2] :
      integratedDensity 1 c up / up < L + ε / 4) h1e) ?_
    nlinarith
  have hlower : L - ε < integratedDensity 1 c lo / w := by
    have h : integratedDensity 1 c lo / w = (integratedDensity 1 c lo / lo) / (1 + e) := by
      rw [hlo]
      have := h1e.ne'
      have := hw.ne'
      field_simp
    rw [h, lt_div_iff₀ h1e]
    refine lt_of_le_of_lt ?_ (by linarith [hB.1] : L - ε / 4 < integratedDensity 1 c lo / lo)
    nlinarith
  have hfu := (tendsto_modeFraction (d := 1) hc0 up).div_const w
  have hfl := (tendsto_modeFraction (d := 1) hc0 lo).div_const w
  filter_upwards [hfu.eventually_lt_const hupper, hfl.eventually_const_lt hlower]
    with N hNu hNl
  have huni (v : ℝ) (hv : 0 ≤ v) :
      chainCount (fun _ : ZMod (N + 1) => a) (fun _ => κ⁻¹) (v ^ 2)
        = Nat.card {k : Site 1 (N + 1) // dispersion c (latticePoint k) ≤ v} :=
    chainCount_const ha (inv_nonneg.2 hκ.le) hv
  rw [pow_one] at hNu hNl
  rw [huni up hup0.le, huni lo hlo0.le]
  exact ⟨hNl, hNu⟩

/-- **A chain at low frequency is a uniform chain** with the average mass and the average
compliance: `n_N(ω)/ω → √(⟨m⟩⟨1/K⟩)/π`, first `N → ∞`, then `ω → 0`. Here `N + 1` is the number of
sites of the ring and `chainCount` counts its modes with `ω² ≤ t`. -/
theorem eventually_chain_low_frequency {m K : ℕ → ℝ} {a κ m₁ K₁ K₂ : ℝ}
    (hm : HasUniformAverage m a) (hK : HasUniformAverage (fun j => (K j)⁻¹) κ)
    (hm₁ : 0 < m₁) (hmlo : ∀ j, m₁ ≤ m j)
    (hK₁ : 0 < K₁) (hKlo : ∀ j, K₁ ≤ K j) (hKhi : ∀ j, K j ≤ K₂) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ > 0, ∀ w, 0 < w → w < w₀ → ∀ᶠ N : ℕ in atTop,
      |(chainCount (fun j : ZMod (N + 1) => m j.val) (fun j => K j.val) (w ^ 2) : ℝ)
          / ((N : ℝ) + 1) / w - √(a * κ) / π| < ε := by
  have hK₂ : 0 < K₂ := hK₁.trans_le ((hKlo 0).trans (hKhi 0))
  have hKpos : ∀ j, 0 < K j := fun j => hK₁.trans_le (hKlo j)
  have ha : 0 < a := hm₁.trans_le (hm.le_of_forall_le hmlo)
  have hκ : 0 < κ := (inv_pos.2 hK₂).trans_le
    (hK.le_of_forall_le fun j => inv_anti₀ (hKpos j) (hKhi j))
  obtain ⟨e, he0, w₁, hw₁, huni⟩ := exists_uniform_chain_window ha hκ hε
  have h1e : 0 < 1 + e := by linarith
  obtain ⟨t₁, ht₁, N₁, h₁⟩ := eventually_chainCount_average (κ := min K₁ a⁻¹) hm hm₁ hmlo
    (lt_min hK₁ (inv_pos.2 ha)) he0
  obtain ⟨t₂, ht₂, N₂, h₂⟩ := eventually_chainCount_average (κ := a⁻¹) (m₁ := K₂⁻¹) (a := κ) hK
    (inv_pos.2 hK₂) (fun j => inv_anti₀ (hKpos j) (hKhi j)) (inv_pos.2 ha) he0
  set T := min t₁ t₂ / (1 + e) with hT
  have hT0 : 0 < T := div_pos (lt_min ht₁ ht₂) h1e
  refine ⟨min w₁ √T, lt_min hw₁ (Real.sqrt_pos.2 hT0), fun w hw hww => ?_⟩
  have hw2 : w ^ 2 < T := (Real.lt_sqrt hw.le).1 (hww.trans_le (min_le_right _ _))
  have hwT : (1 + e) * w ^ 2 ≤ min t₁ t₂ := by
    rw [mul_comm]
    exact (le_div_iff₀ h1e).1 hw2.le
  filter_upwards [huni w hw (hww.trans_le (min_le_left _ _)), eventually_ge_atTop N₁,
    eventually_ge_atTop N₂] with N hN hN1 hN2
  have hN1' : N₁ ≤ N + 1 := by omega
  have hN2' : N₂ ≤ N + 1 := by omega
  obtain ⟨lower, upper⟩ := chainCount_between_uniform (mN := fun j : ZMod (N + 1) => m j.val)
    (KN := fun j => K j.val) ha hκ (fun j => hKpos _) he0.le hw.le
    (fun t ht htw => h₁ (N + 1) hN1' _ (fun j => (min_le_left _ _).trans (hKlo _)) t ht
      (htw.trans (hwT.trans (min_le_left _ _))))
    (fun t ht htw => h₂ (N + 1) hN2' (fun _ => a⁻¹) (fun _ => le_rfl) t ht
      (htw.trans (hwT.trans (min_le_right _ _))))
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have mono {p q : ℕ} (h : p ≤ q) : (p : ℝ) / ((N : ℝ) + 1) / w ≤ q / ((N : ℝ) + 1) / w :=
    div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.2 h) hNpos.le) hw.le
  rw [abs_sub_lt_iff]
  constructor
  · linarith [(mono upper).trans_lt hN.2]
  · linarith [hN.1.trans_le (mono lower)]

/-! ### Chains built on a mechanical word -/

/-- The sequence that takes the value `B` where the mechanical word of slope `α` has the letter one,
and `A` elsewhere. -/
noncomputable def twoLetter (α A B : ℝ) (j : ℕ) : ℝ := if mechanicalWord α j = 1 then B else A

theorem twoLetter_eq {α : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1) (A B : ℝ) :
    twoLetter α A B = fun j => A + (B - A) * mechanicalWord α j := by
  funext j
  rcases mechanicalWord_eq_zero_or_one h0 h1 j with h | h <;> simp [twoLetter, h]

private theorem le_twoLetter (α A B : ℝ) (j : ℕ) : min A B ≤ twoLetter α A B j := by
  unfold twoLetter
  split_ifs
  exacts [min_le_right _ _, min_le_left _ _]

private theorem twoLetter_le (α A B : ℝ) (j : ℕ) : twoLetter α A B j ≤ max A B := by
  unfold twoLetter
  split_ifs
  exacts [le_max_right _ _, le_max_left _ _]

/-- **Two masses and two springs arranged along a mechanical word** of slope `α`, a fraction `α` of
`B`s: at low frequency, a uniform chain with mass `(1-α) m_A + α m_B` and compliance
`(1-α)/K_A + α/K_B`. -/
theorem eventually_mechanical_chain_low_frequency {α mA mB KA KB : ℝ} (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (hmA : 0 < mA) (hmB : 0 < mB) (hKA : 0 < KA) (hKB : 0 < KB) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ > 0, ∀ w, 0 < w → w < w₀ → ∀ᶠ N : ℕ in atTop,
      |(chainCount (fun j : ZMod (N + 1) => twoLetter α mA mB j.val)
          (fun j => twoLetter α KA KB j.val) (w ^ 2) : ℝ) / ((N : ℝ) + 1) / w
        - √(((1 - α) * mA + α * mB) * ((1 - α) / KA + α / KB)) / π| < ε := by
  have hm : HasUniformAverage (twoLetter α mA mB) ((1 - α) * mA + α * mB) := by
    rw [twoLetter_eq h0 h1, show (1 - α) * mA + α * mB = mA + (mB - mA) * α by ring]
    exact (hasUniformAverage_mechanical α).affine _ _
  have hK : HasUniformAverage (fun j => (twoLetter α KA KB j)⁻¹) ((1 - α) / KA + α / KB) := by
    have e : (fun j => (twoLetter α KA KB j)⁻¹) = twoLetter α KA⁻¹ KB⁻¹ := by
      funext j
      unfold twoLetter
      split_ifs <;> rfl
    rw [e, twoLetter_eq h0 h1,
      show (1 - α) / KA + α / KB = KA⁻¹ + (KB⁻¹ - KA⁻¹) * α by ring]
    exact (hasUniformAverage_mechanical α).affine _ _
  exact eventually_chain_low_frequency hm hK (lt_min hmA hmB) (le_twoLetter α mA mB)
    (lt_min hKA hKB) (le_twoLetter α KA KB) (twoLetter_le α KA KB) hε

/-- The fraction `1/φ² = (3 - √5)/2` of the rarer letter in the Fibonacci word, `φ` the golden
ratio. -/
noncomputable def fibonacciSlope : ℝ := (3 - √5) / 2

theorem fibonacciSlope_mem : 0 ≤ fibonacciSlope ∧ fibonacciSlope ≤ 1 := by
  have h1 : (1 : ℝ) ≤ √5 := Real.one_le_sqrt.2 (by norm_num)
  have h2 : √5 ≤ 3 := (Real.sqrt_le_left (by norm_num)).2 (by norm_num)
  unfold fibonacciSlope
  constructor <;> linarith

/-- **The Fibonacci chain**: the masses and springs `A`, `B` arranged along the Fibonacci word
`ABAABABA…`, here the mechanical word of slope `1/φ²`. -/
theorem eventually_fibonacci_chain_low_frequency {mA mB KA KB : ℝ} (hmA : 0 < mA) (hmB : 0 < mB)
    (hKA : 0 < KA) (hKB : 0 < KB) {ε : ℝ} (hε : 0 < ε) :
    ∃ w₀ > 0, ∀ w, 0 < w → w < w₀ → ∀ᶠ N : ℕ in atTop,
      |(chainCount (fun j : ZMod (N + 1) => twoLetter fibonacciSlope mA mB j.val)
          (fun j => twoLetter fibonacciSlope KA KB j.val) (w ^ 2) : ℝ) / ((N : ℝ) + 1) / w
        - √(((1 - fibonacciSlope) * mA + fibonacciSlope * mB)
            * ((1 - fibonacciSlope) / KA + fibonacciSlope / KB)) / π| < ε :=
  eventually_mechanical_chain_low_frequency fibonacciSlope_mem.1 fibonacciSlope_mem.2
    hmA hmB hKA hKB hε

end PhysicsMath.CondensedMatter.LatticeVibrations
