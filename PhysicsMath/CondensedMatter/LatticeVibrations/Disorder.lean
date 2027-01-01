module

public import PhysicsMath.CondensedMatter.LatticeVibrations.HeatCapacity
public import PhysicsMath.CondensedMatter.LatticeVibrations.MinMax

/-!
# The heat capacity without periodicity

On the cubic lattice let the masses lie in `[m₁, m₂]` and the spring constants in `[K₁, K₂]`, all
positive, and be otherwise arbitrary: periodic, quasiperiodic or random. By the min–max principle
the squared frequencies, in increasing order, lie between `K₁/m₂` and `K₂/m₁` times those of the
uniform crystal with unit masses and springs. As the heat capacity of a mode decreases with its
frequency, the heat capacity per site lies between those of two uniform crystals, for **every** `N`.
So it lies between two multiples of `T^d` at low temperature (uniformly in `N`, up to an error that
vanishes as `N → ∞`) and tends to one per mode at high temperature.

This uses nothing about the arrangement: no property special to quasicrystals follows from it.

## Physical assumptions
- The principle of stationary action (through `OscillatingSystem`).
- The principle of maximum entropy and the energy levels of each mode, as in `HeatCapacity.lean`.

## Not covered
Graphs other than the cubic lattice, such as the vertices of a quasiperiodic tiling; phasons;
anharmonicity. The existence of a limit of the heat capacity as `N → ∞`.

## Main results
- `sorted_eigenvalue_bounds`
- `card_eigenvalue_zero`: exactly one mode, the uniform motion, has frequency zero
- `hasDerivAt_disorderedEnergy`: `C = ∂U/∂T`
- `disorderedHeatCapacity_bounds`
- `eventually_disorderedHeatCapacity_low`, `eventually_disorderedHeatCapacity_high`

## References
- R. Courant, D. Hilbert, *Methods of Mathematical Physics*, vol. I, ch. VI
-/

@[expose] public section

open Real Filter PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.Oscillations
open scoped Topology

namespace PhysicsMath.CondensedMatter.LatticeVibrations

variable {d N : ℕ} [NeZero N]

/-- Masses in `[m₁, m₂]` and spring constants in `[K₁, K₂]`, otherwise arbitrary. -/
structure BoundedLattice (d N : ℕ) (m₁ m₂ K₁ K₂ : ℝ) where
  /-- The mass at a site. -/
  m : Site d N → ℝ
  /-- The spring constant of the bond from `x` to `x + eᵢ`. -/
  K : Site d N → Fin d → ℝ
  pos_m₁ : 0 < m₁
  pos_K₁ : 0 < K₁
  le_m : ∀ x, m₁ ≤ m x
  m_le : ∀ x, m x ≤ m₂
  le_K : ∀ x i, K₁ ≤ K x i
  K_le : ∀ x i, K x i ≤ K₂

namespace BoundedLattice

variable {m₁ m₂ K₁ K₂ : ℝ} (L : BoundedLattice d N m₁ m₂ K₁ K₂)

include L

omit [NeZero N] in
theorem pos_m (x : Site d N) : 0 < L.m x := L.pos_m₁.trans_le (L.le_m x)

omit [NeZero N] in
theorem pos_m₂ : 0 < m₂ := (L.pos_m 0).trans_le (L.m_le 0)

/-- The oscillating system. -/
noncomputable def system : OscillatingSystem (Site d N → ℝ) := latticeSystem L.m L.pos_m L.K

omit [NeZero N] in
theorem pos_K₂ [NeZero d] : 0 < K₂ :=
  have i : Fin d := ⟨0, Nat.pos_of_neZero d⟩
  L.pos_K₁.trans_le ((L.le_K 0 i).trans (L.K_le 0 i))

private theorem energies (q : Site d N → ℝ) :
    m₁ * (crystal d one_pos 1).mass q q ≤ L.system.mass q q ∧
      L.system.mass q q ≤ m₂ * (crystal d one_pos 1).mass q q ∧
      K₁ * (crystal d one_pos 1).stiffness q q ≤ L.system.stiffness q q ∧
      L.system.stiffness q q ≤ K₂ * (crystal d one_pos 1).stiffness q q := by
  simp only [system, crystal, latticeSystem_mass_apply, latticeSystem_stiffness_apply,
    Finset.mul_sum, one_mul]
  have hm : ∀ (a : ℝ) x, a * (q x * q x) = a * q x * q x := fun a x => by ring
  refine ⟨Finset.sum_le_sum fun x _ => ?_, Finset.sum_le_sum fun x _ => ?_,
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_,
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun i _ => ?_⟩
  · rw [← hm (L.m x)]
    exact mul_le_mul_of_nonneg_right (L.le_m x) (mul_self_nonneg _)
  · rw [← hm (L.m x)]
    exact mul_le_mul_of_nonneg_right (L.m_le x) (mul_self_nonneg _)
  · rw [mul_assoc (L.K x i)]
    exact mul_le_mul_of_nonneg_right (L.le_K x i) (mul_self_nonneg _)
  · rw [mul_assoc (L.K x i)]
    exact mul_le_mul_of_nonneg_right (L.K_le x i) (mul_self_nonneg _)

variable [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι] (n : NormalModes L.system ι)

omit L [NeZero d] in
private theorem card_uniform (a t : ℝ) (ha : 0 < a) :
    Nat.card {k : Site d N // a * laplaceEigenvalue k ≤ t}
      = formCount (fun q : Site d N → ℝ => (crystal d one_pos 1).mass q q)
          (fun q : Site d N → ℝ => (crystal d one_pos 1).stiffness q q) (t / a) := by
  rw [formCount_eq_modes (crystalModes d N one_pos 1)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun k => ?_)
  change _ ↔ 1 / 1 * laplaceEigenvalue k ≤ t / a
  rw [div_one, one_mul, le_div_iff₀' ha]

/-- There are at least as many modes below `t` as for the uniform crystal with all frequencies
multiplied by the larger factor. -/
theorem card_le_card_eigenvalue (t : ℝ) :
    Nat.card {k : Site d N // K₂ / m₁ * laplaceEigenvalue k ≤ t}
      ≤ Nat.card {i // n.eigenvalue i ≤ t} := by
  have ha : 0 < K₂ / m₁ := div_pos L.pos_K₂ L.pos_m₁
  rcases lt_or_ge t 0 with ht | ht
  · have : IsEmpty {k : Site d N // K₂ / m₁ * laplaceEigenvalue k ≤ t} :=
      ⟨fun k => (ht.trans_le (mul_nonneg ha.le (laplaceEigenvalue_nonneg k.1))).not_ge k.2⟩
    simp
  rw [card_uniform _ _ ha, ← formCount_eq_modes n]
  refine formCount_le_of_injective (by simp) (by simp) LinearMap.id Function.injective_id
    fun q hq => ?_
  obtain ⟨h1, -, -, h4⟩ := L.energies q
  refine h4.trans ((mul_le_mul_of_nonneg_left hq L.pos_K₂.le).trans ?_)
  have e : K₂ * (t / (K₂ / m₁) * (crystal d one_pos 1).mass q q)
      = t * (m₁ * (crystal d one_pos 1).mass q q) := by
    have := L.pos_K₂.ne'
    have := L.pos_m₁.ne'
    field_simp
  rw [LinearMap.id_apply, e]
  exact mul_le_mul_of_nonneg_left h1 ht

omit [NeZero d] [Fintype ι] in
/-- The squared frequencies are nonnegative. -/
theorem eigenvalue_nonneg (i : ι) : 0 ≤ n.eigenvalue i := by
  have h := n.stiffness_eq i i
  rw [ite_eq_left rfl] at h
  rw [← h]
  change 0 ≤ (latticeSystem L.m L.pos_m L.K).stiffness (n.basis i) (n.basis i)
  rw [latticeSystem_stiffness_apply]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun j _ => ?_
  rw [mul_assoc]
  exact mul_nonneg (L.pos_K₁.le.trans (L.le_K x j)) (mul_self_nonneg _)

omit [NeZero d] in
/-- There are at most as many modes below `t` as for the uniform crystal with all frequencies
multiplied by the smaller factor. -/
theorem card_eigenvalue_le_card (t : ℝ) :
    Nat.card {i // n.eigenvalue i ≤ t}
      ≤ Nat.card {k : Site d N // K₁ / m₂ * laplaceEigenvalue k ≤ t} := by
  have ha : 0 < K₁ / m₂ := div_pos L.pos_K₁ L.pos_m₂
  rcases lt_or_ge t 0 with ht | ht
  · have : IsEmpty {i // n.eigenvalue i ≤ t} :=
      ⟨fun i => (ht.trans_le (L.eigenvalue_nonneg n i.1)).not_ge i.2⟩
    simp
  rw [card_uniform _ _ ha, ← formCount_eq_modes n]
  refine formCount_le_of_injective (by simp) (by simp) LinearMap.id Function.injective_id
    fun q hq => ?_
  obtain ⟨-, h2, h3, -⟩ := L.energies q
  rw [LinearMap.id_apply]
  refine le_of_mul_le_mul_left ?_ L.pos_K₁
  have e : K₁ * (t / (K₁ / m₂) * (crystal d one_pos 1).mass q q)
      = t * (m₂ * (crystal d one_pos 1).mass q q) := by
    have := L.pos_K₁.ne'
    have := L.pos_m₂.ne'
    field_simp
  rw [e]
  exact h3.trans (hq.trans (mul_le_mul_of_nonneg_left h2 ht))

/-! ### Consequences -/

/-- **The ordered frequencies of a disordered crystal lie between those of two uniform crystals.**
`e` numbers the modes by the sites. -/
theorem sorted_eigenvalue_bounds {M : ℕ} (f : Fin M ≃ Site d N) (g : Fin M ≃ ι) (j : Fin M) :
    K₁ / m₂ * laplaceEigenvalue (f (Tuple.sort (fun j => laplaceEigenvalue (f j)) j))
        ≤ n.eigenvalue (g (Tuple.sort (fun j => n.eigenvalue (g j)) j)) ∧
      n.eigenvalue (g (Tuple.sort (fun j => n.eigenvalue (g j)) j))
        ≤ K₂ / m₁ * laplaceEigenvalue (f (Tuple.sort (fun j => laplaceEigenvalue (f j)) j)) := by
  have hg : ∀ t, Nat.card {j // n.eigenvalue (g j) ≤ t} = Nat.card {i // n.eigenvalue i ≤ t} :=
    fun t => Nat.card_congr (g.subtypeEquiv fun _ => Iff.rfl)
  have hf : ∀ a t : ℝ, Nat.card {j // a * laplaceEigenvalue (f j) ≤ t}
      = Nat.card {k : Site d N // a * laplaceEigenvalue k ≤ t} :=
    fun a t => Nat.card_congr (f.subtypeEquiv fun _ => Iff.rfl)
  -- multiplying by a positive number does not change the order
  have hsort : ∀ a : ℝ, 0 < a → ∀ j,
      a * laplaceEigenvalue (f (Tuple.sort (fun j => a * laplaceEigenvalue (f j)) j))
        = a * laplaceEigenvalue (f (Tuple.sort (fun j => laplaceEigenvalue (f j)) j)) := by
    intro a ha j
    have h := Tuple.unique_monotone (f := fun j => a * laplaceEigenvalue (f j))
      (σ := Tuple.sort fun j => a * laplaceEigenvalue (f j))
      (τ := Tuple.sort fun j => laplaceEigenvalue (f j)) (Tuple.monotone_sort _)
      fun x y hxy => mul_le_mul_of_nonneg_left
        (Tuple.monotone_sort (fun j => laplaceEigenvalue (f j)) hxy) ha.le
    exact congrFun h j
  constructor
  · have ha : 0 < K₁ / m₂ := div_pos L.pos_K₁ L.pos_m₂
    rw [← hsort _ ha]
    refine sort_le_sort_of_card_le (fun j => K₁ / m₂ * laplaceEigenvalue (f j))
      (fun j => n.eigenvalue (g j)) (fun t => ?_) j
    rw [hg, hf]
    exact L.card_eigenvalue_le_card n t
  · have ha : 0 < K₂ / m₁ := div_pos L.pos_K₂ L.pos_m₁
    rw [← hsort _ ha]
    refine sort_le_sort_of_card_le (fun j => n.eigenvalue (g j))
      (fun j => K₂ / m₁ * laplaceEigenvalue (f j)) (fun t => ?_) j
    rw [hg, hf]
    exact L.card_le_card_eigenvalue n t

omit L [NeZero d] in
private theorem laplaceEigenvalue_eq_zero {k : Site d N} : laplaceEigenvalue k = 0 ↔ k = 0 := by
  have h : laplaceEigenvalue k = dispersion 1 (latticePoint k) ^ 2 := by
    rw [dispersion_sq, laplaceEigenvalue, ← Finset.mul_sum]
    ring
  rw [h, sq_eq_zero_iff]
  refine ⟨fun h0 => by_contra fun hk => ?_, fun h0 => h0 ▸ dispersion_latticePoint_zero 1⟩
  exact (dispersion_latticePoint_pos one_pos hk).ne' h0

/-- **Exactly one mode has frequency zero**: the uniform motion of the whole crystal. -/
theorem card_eigenvalue_zero : Nat.card {i // n.eigenvalue i = 0} = 1 := by
  have h0 : Nat.card {i // n.eigenvalue i = 0} = Nat.card {i // n.eigenvalue i ≤ 0} :=
    Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      ⟨le_of_eq, fun h => le_antisymm h (L.eigenvalue_nonneg n i)⟩)
  have h1 : ∀ a : ℝ, 0 < a → Nat.card {k : Site d N // a * laplaceEigenvalue k ≤ 0} = 1 := by
    intro a ha
    have : ∀ k : Site d N, a * laplaceEigenvalue k ≤ 0 ↔ k = 0 := fun k => by
      rw [← laplaceEigenvalue_eq_zero]
      exact ⟨fun h => le_antisymm (nonpos_of_mul_nonpos_right h ha) (laplaceEigenvalue_nonneg k),
        fun h => by rw [h, mul_zero]⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight this), Nat.card_unique]
  rw [h0]
  refine le_antisymm ?_ ?_
  · exact (L.card_eigenvalue_le_card n 0).trans_eq (h1 _ (div_pos L.pos_K₁ L.pos_m₂))
  · exact (h1 _ (div_pos L.pos_K₂ L.pos_m₁)).symm.le.trans (L.card_le_card_eigenvalue n 0)

/-- The heat capacity per site of a crystal with normal modes `n`, the mode of zero frequency
excluded (it contributes `h(0) = 1` to the sum, which is subtracted). -/
noncomputable def disorderedHeatCapacity (ħ T : ℝ) : ℝ :=
  (∑ i, oscillatorHeat (ħ * √(n.eigenvalue i) / T) - 1) / (N : ℝ) ^ d

/-- The energy per site, the mode of zero frequency excluded. -/
noncomputable def disorderedEnergy (ħ T : ℝ) : ℝ :=
  T * (∑ i, bosePhi (ħ * √(n.eigenvalue i) / T) - 1) / (N : ℝ) ^ d

omit [NeZero d] in
/-- `C = ∂U/∂T`. -/
theorem hasDerivAt_disorderedEnergy (ħ : ℝ) {T : ℝ} (hT : T ≠ 0) :
    HasDerivAt (L.disorderedEnergy n ħ) (L.disorderedHeatCapacity n ħ T) T := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun (i : ι) _ =>
    hasDerivAt_mul_bosePhi (ħ * √(n.eigenvalue i)) hT
  refine ((h.sub (hasDerivAt_id' T)).div_const ((N : ℝ) ^ d)).congr_of_eventuallyEq ?_
  refine Eventually.of_forall fun S => ?_
  simp only [disorderedEnergy, Pi.sub_apply, mul_sub, mul_one, Finset.mul_sum]

/-- **The heat capacity lies between those of two uniform crystals**, for every `N`. -/
theorem disorderedHeatCapacity_bounds {ħ T : ℝ} (hħ : 0 ≤ ħ) (hT : 0 < T) :
    crystalHeatCapacity d N ħ √(K₂ / m₁) T ≤ L.disorderedHeatCapacity n ħ T ∧
      L.disorderedHeatCapacity n ħ T ≤ crystalHeatCapacity d N ħ √(K₁ / m₂) T := by
  set F : ℝ → ℝ := fun t => oscillatorHeat (ħ * √t / T) with hF
  have hanti : Antitone F := fun a b hab => by
    have h0 : ∀ t : ℝ, 0 ≤ ħ * √t / T := fun t =>
      div_nonneg (mul_nonneg hħ (Real.sqrt_nonneg _)) hT.le
    exact antitoneOn_oscillatorHeat (h0 a) (h0 b) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hab) hħ) hT.le)
  have e : Site d N ≃ ι := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis n.basis, Module.finrank_fintype_fun_eq_card])
  have hμ : ∀ t, Nat.card {k // n.eigenvalue (e k) ≤ t} = Nat.card {i // n.eigenvalue i ≤ t} :=
    fun t => Nat.card_congr (e.subtypeEquiv fun _ => Iff.rfl)
  have hsum : ∑ k, F (n.eigenvalue (e k)) = ∑ i, F (n.eigenvalue i) :=
    Equiv.sum_comp e fun i => F (n.eigenvalue i)
  have hu : ∀ a : ℝ, 0 ≤ a → ∀ k : Site d N, F (a * laplaceEigenvalue k)
      = oscillatorHeat (dispersion (ħ * √a) (latticePoint k) / T) := by
    intro a ha k
    have h : dispersion (ħ * √a) (latticePoint k) = ħ * √(a * laplaceEigenvalue k) := by
      have h1 : dispersion 1 (latticePoint k) = √(laplaceEigenvalue k) := by
        rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (laplaceEigenvalue_nonneg k)
          (dispersion_nonneg zero_le_one _), ← sq, dispersion_sq, laplaceEigenvalue,
          ← Finset.mul_sum]
        ring
      rw [Real.sqrt_mul ha, ← h1, ← mul_assoc, mul_dispersion, mul_one]
    rw [h]
  have h1 := sum_le_sum_of_card_le (fun k => n.eigenvalue (e k))
    (fun k => K₂ / m₁ * laplaceEigenvalue k)
    (fun t => (hμ t).symm ▸ L.card_le_card_eigenvalue n t) hanti
  have h2 := sum_le_sum_of_card_le (fun k => K₁ / m₂ * laplaceEigenvalue k)
    (fun k => n.eigenvalue (e k))
    (fun t => (hμ t).symm ▸ L.card_eigenvalue_le_card n t) hanti
  have hN : (0 : ℝ) ≤ (N : ℝ) ^ d := by positivity
  rw [hsum] at h1 h2
  simp only [hu _ (div_pos L.pos_K₂ L.pos_m₁).le] at h1
  simp only [hu _ (div_pos L.pos_K₁ L.pos_m₂).le] at h2
  exact ⟨div_le_div_of_nonneg_right (sub_le_sub_right h1 1) hN,
    div_le_div_of_nonneg_right (sub_le_sub_right h2 1) hN⟩

end BoundedLattice

/-- **Low temperature**: uniformly in the arrangement of masses and springs, the heat capacity per
site lies between two multiples of `T^d`. For every `ε > 0`, for `T` small enough and then `N` large
enough. -/
theorem eventually_disorderedHeatCapacity_low [NeZero d] {m₁ m₂ K₁ K₂ ħ : ℝ} (hħ : 0 < ħ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in 𝓝[>] 0, ∀ᶠ M : ℕ in atTop, ∀ (L : BoundedLattice d (M + 1) m₁ m₂ K₁ K₂)
      (n : NormalModes L.system (Site d (M + 1))),
      (lowTemperatureCoefficient d (ħ * √(K₂ / m₁)) - ε) * T ^ d
          ≤ L.disorderedHeatCapacity n ħ T ∧
        L.disorderedHeatCapacity n ħ T
          ≤ (lowTemperatureCoefficient d (ħ * √(K₁ / m₂)) + ε) * T ^ d := by
  -- otherwise there is no lattice with these bounds
  by_cases h : 0 < m₁ ∧ m₁ ≤ m₂ ∧ 0 < K₁ ∧ K₁ ≤ K₂
  swap
  · refine .of_forall fun T => .of_forall fun M L n => absurd ?_ h
    have i : Fin d := ⟨0, Nat.pos_of_neZero d⟩
    exact ⟨L.pos_m₁, (L.le_m 0).trans (L.m_le 0), L.pos_K₁, (L.le_K 0 i).trans (L.K_le 0 i)⟩
  obtain ⟨hm₁, hm, hK₁, hK⟩ := h
  have hm₂ := hm₁.trans_le hm
  have hK₂ := hK₁.trans_le hK
  have h1 := tendsto_heatCapacity_div_pow (d := d)
    (mul_pos hħ (Real.sqrt_pos.2 (div_pos hK₂ hm₁)))
  have h2 := tendsto_heatCapacity_div_pow (d := d)
    (mul_pos hħ (Real.sqrt_pos.2 (div_pos hK₁ hm₂)))
  filter_upwards [h1.eventually_const_lt (sub_lt_self _ hε),
    h2.eventually_lt_const (lt_add_of_pos_right _ hε), self_mem_nhdsWithin]
    with T hT1 hT2 (hT : 0 < T)
  have hTd := pow_pos hT d
  rw [lt_div_iff₀ hTd] at hT1
  rw [div_lt_iff₀ hTd] at hT2
  filter_upwards [(tendsto_crystalHeatCapacity (d := d) ħ √(K₂ / m₁) T).eventually_const_lt hT1,
    (tendsto_crystalHeatCapacity (d := d) ħ √(K₁ / m₂) T).eventually_lt_const hT2]
    with M hM1 hM2 L n
  have h := L.disorderedHeatCapacity_bounds n hħ.le hT
  exact ⟨hM1.le.trans h.1, h.2.trans hM2.le⟩

/-- **High temperature**: the heat capacity tends to one per mode of nonzero frequency, uniformly in
`N` and in the arrangement. -/
theorem eventually_disorderedHeatCapacity_high [NeZero d] {m₁ m₂ K₁ K₂ ħ : ℝ} (hħ : 0 ≤ ħ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T in atTop, ∀ (N : ℕ) [NeZero N] (L : BoundedLattice d N m₁ m₂ K₁ K₂)
      (n : NormalModes L.system (Site d N)),
      (1 - ε) * (((N : ℝ) ^ d - 1) / (N : ℝ) ^ d) ≤ L.disorderedHeatCapacity n ħ T ∧
        L.disorderedHeatCapacity n ħ T ≤ ((N : ℝ) ^ d - 1) / (N : ℝ) ^ d := by
  set W : ℝ := ħ * √(K₂ / m₁) * √(4 * d) with hW
  have h : Tendsto (fun T => oscillatorHeat (W / T)) atTop (𝓝 1) := by
    have := (continuous_oscillatorHeat.tendsto 0).comp
      ((tendsto_const_nhds (x := W)).div_atTop tendsto_id)
    rwa [oscillatorHeat_zero] at this
  filter_upwards [h.eventually_const_lt (sub_lt_self 1 hε), eventually_gt_atTop 0]
    with T hT1 hT N _ L n
  have hN : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (by exact_mod_cast Nat.pos_of_neZero N) d
  have hb := L.disorderedHeatCapacity_bounds n hħ hT
  -- the sum over the modes of a uniform crystal, the zero mode taken out
  have hsum : ∀ c : ℝ, crystalHeatCapacity d N ħ c T
      = (∑ k ∈ Finset.univ.erase (0 : Site d N),
          oscillatorHeat (dispersion (ħ * c) (latticePoint k) / T)) / (N : ℝ) ^ d := by
    intro c
    rw [crystalHeatCapacity, Finset.sum_erase_eq_sub (Finset.mem_univ _),
      dispersion_latticePoint_zero, zero_div, oscillatorHeat_zero]
  have hcard : ((Finset.univ.erase (0 : Site d N)).card : ℝ) = (N : ℝ) ^ d - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
      Nat.cast_sub Fintype.card_pos]
    simp [ZMod.card]
  constructor
  · refine le_trans ?_ hb.1
    rw [hsum, mul_div_assoc', ← hcard, mul_comm (1 - ε), ← nsmul_eq_mul, ← Finset.sum_const]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) hN.le
    have hc : 0 ≤ ħ * √(K₂ / m₁) := mul_nonneg hħ (Real.sqrt_nonneg _)
    have hle : dispersion (ħ * √(K₂ / m₁)) (latticePoint k) ≤ W := by
      have hs : √(∑ i, Real.sin (π * latticePoint k i) ^ 2) ≤ √d := by
        refine Real.sqrt_le_sqrt ((Finset.sum_le_sum fun i _ => sin_sq_le_one _).trans_eq ?_)
        simp
      have e : √(4 * d : ℝ) = 2 * √d := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq two_pos.le]
      rw [dispersion, hW, e]
      have := mul_le_mul_of_nonneg_left hs (mul_nonneg two_pos.le hc)
      linarith
    have h0 : 0 ≤ dispersion (ħ * √(K₂ / m₁)) (latticePoint k) / T :=
      div_nonneg (dispersion_nonneg hc _) hT.le
    have hle' := div_le_div_of_nonneg_right hle hT.le
    exact hT1.le.trans (antitoneOn_oscillatorHeat h0 (h0.trans hle') hle')
  · refine hb.2.trans ?_
    rw [hsum, ← hcard]
    refine div_le_div_of_nonneg_right ?_ hN.le
    refine (Finset.sum_le_sum fun k _ => oscillatorHeat_le_one _).trans_eq ?_
    simp

end PhysicsMath.CondensedMatter.LatticeVibrations
