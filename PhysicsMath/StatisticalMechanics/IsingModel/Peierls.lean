module

public import Mathlib.Analysis.SpecificLimits.Normed
public import PhysicsMath.Mathematics.PlanarContours
public import PhysicsMath.StatisticalMechanics.IsingModel.InfiniteVolume

/-!
# Low temperature in two dimensions: the Peierls argument

With plus boundary conditions, a minus spin at the origin is surrounded by a closed contour of
unequal neighbours. Flipping the spins inside a contour of length `n` lowers the energy by `2n`,
and there are at most `n 4ⁿ` contours of length `n` (`Mathematics/PlanarContours.lean`). So a
minus spin at the origin is improbable at low temperature, uniformly in the size of the box.

## Physical assumptions
- The nearest-neighbour ferromagnetic Ising model on `ℤ²` with plus boundary conditions.

## Main results
- `one_sub_le_magnetization_square`: `1 - 2 q / (1 - q)² ≤ ⟨σ_0⟩⁺` for `q = 4 e^{-2β} < 1`
- `one_ninth_le_spontaneousMagnetization_two`: `m⁺_2(β) ≥ 1/9` for `β ≥ log 4`
- `tendsto_spontaneousMagnetization_two`: `m⁺_2(β) → 1` as `β → ∞`

## References
- R. Peierls, *On Ising's model of ferromagnetism*, Proc. Cambridge Philos. Soc. **32**, 477 (1936)
- R. B. Griffiths, *Peierls proof of spontaneous magnetization in a two-dimensional Ising
  ferromagnet*, Phys. Rev. **136**, A437 (1964)
-/

@[expose] public section

open Real Finset Filter Topology PhysicsMath.Mathematics
open PhysicsMath.Mathematics.PlanarContours

namespace PhysicsMath.StatisticalMechanics.IsingModel

variable {L : ℕ} {β : ℝ}

/-- The spin of `σ` at any site, plus outside the box. -/
private def signAt (σ : Config (box 2 L)) (x : Site 2) : ℤˣ :=
  if h : x ∈ box 2 L then σ ⟨x, h⟩ else 1

private theorem spin_eq_signAt (σ : Config (box 2 L)) (x : Site 2) :
    spin (box 2 L) 1 σ x = signValue (signAt σ x) := by
  unfold spin signAt; split <;> simp

/-- The bonds between unequal spins. -/
private def domainWall (σ : Config (box 2 L)) : Finset Edge :=
  (bonds (box 2 L)).filter fun b => signAt σ b.1 * signAt σ (b.1 + e b.2) = -1

private theorem bondSign_domainWall (σ : Config (box 2 L)) (b : Edge) :
    bondSign (domainWall σ) b = signAt σ b.1 * signAt σ (b.1 + e b.2) := by
  unfold bondSign domainWall
  split_ifs with h
  · exact (mem_filter.mp h).2.symm
  rcases Int.units_eq_one_or (signAt σ b.1 * signAt σ (b.1 + e b.2)) with h' | h'
  · exact h'.symm
  refine (h (mem_filter.mpr ⟨?_, h'⟩)).elim
  by_contra hb
  have hb' := mt mem_bonds.mpr hb
  rw [not_or] at hb'
  change b.1 ∉ box 2 L ∧ b.1 + e b.2 ∉ box 2 L at hb'
  simp [signAt, hb'.1, hb'.2] at h'

private theorem isEvenBondSet_domainWall (σ : Config (box 2 L)) :
    IsEvenBondSet (domainWall σ) := fun p => by
  have h1 : p ≠ p + e 1 := fun h => by simpa using congrFun h 1
  have h0 : p ≠ p + e 0 := fun h => by simpa using congrFun h 0
  have hcomm : p + e 0 + e 1 = p + e 1 + e 0 := add_right_comm _ _ _
  rw [plaquette, prod_insert (by simp [h1]), prod_insert (by simp), prod_insert (by simp [h0]),
    prod_singleton]
  simp only [bondSign_domainWall, hcomm]
  generalize signAt σ p = a
  generalize signAt σ (p + e 0) = b
  generalize signAt σ (p + e 1) = c
  generalize signAt σ (p + e 1 + e 0) = d
  rcases Int.units_eq_one_or a with rfl | rfl <;>
  rcases Int.units_eq_one_or b with rfl | rfl <;>
  rcases Int.units_eq_one_or c with rfl | rfl <;>
  rcases Int.units_eq_one_or d with rfl | rfl <;> decide

private theorem mem_bonds_of_subset {σ : Config (box 2 L)} {C : Finset Edge}
    (hC : C ⊆ domainWall σ) : ∀ b ∈ C, (∀ i, |b.1 i| ≤ (L : ℤ)) ∨
      ∀ i, |(b.1 + e b.2) i| ≤ (L : ℤ) := fun _ hb =>
  (mem_bonds.mp (mem_filter.mp (hC hb)).1).imp mem_box.mp mem_box.mp

/-- Outside the box, `insideSign` of an even subset of a domain wall is `1`. -/
private theorem insideSign_eq_one {σ : Config (box 2 L)} {C : Finset Edge}
    (hC : C ⊆ domainWall σ) (hev : IsEvenBondSet C) {x : Site 2} (hx : x ∉ box 2 L) :
    insideSign C x = 1 :=
  insideSign_eq_one_of_outside hev (mem_bonds_of_subset hC) (mt mem_box.mpr hx)

/-- A minus spin at the origin makes the domain wall go around the origin. -/
private theorem insideSign_domainWall {σ : Config (box 2 L)} (h : signAt σ 0 = -1) :
    insideSign (domainWall σ) 0 = -1 := by
  have hev := isEvenBondSet_domainWall σ
  -- `insideSign` times the spin does not change from a site to the next.
  have hstep : ∀ x : Site 2, insideSign (domainWall σ) (x + e 0) * signAt σ (x + e 0)
      = insideSign (domainWall σ) x * signAt σ x := fun x => by
    have h := insideSign_mul_insideSign hev (x, 0)
    rw [bondSign_domainWall] at h
    dsimp only at h
    revert h
    generalize insideSign (domainWall σ) x = a
    generalize insideSign (domainWall σ) (x + e 0) = b
    generalize signAt σ x = c
    generalize signAt σ (x + e 0) = d
    rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
    rcases Int.units_eq_one_or c with rfl | rfl <;>
    rcases Int.units_eq_one_or d with rfl | rfl <;> decide
  have hline : ∀ n : ℕ, insideSign (domainWall σ) (n • e 0) * signAt σ (n • e 0)
      = insideSign (domainWall σ) 0 * signAt σ 0 := fun n => by
    induction n with
    | zero => rw [zero_nsmul]
    | succ n ih => rw [succ_nsmul, hstep, ih]
  have hout : (L + 1) • e 0 ∉ box 2 L := fun h => by
    have := mem_box.mp h 0
    simp [abs_le] at this
  have := hline (L + 1)
  rw [insideSign_eq_one subset_rfl hev hout, signAt, dite_eq_right hout, one_mul, h] at this
  rcases Int.units_eq_one_or (insideSign (domainWall σ) 0) with ha | ha
  · rw [ha] at this
    exact absurd this (by decide)
  · exact ha

/-- The Boltzmann factor in the box. -/
private noncomputable def weight (β : ℝ) (σ : Config (box 2 L)) : ℝ :=
  characterWeight (fun b : bonds (box 2 L) => β * bondFactor (box 2 L) 1 b.1)
    (fun b => bondChar (box 2 L) b.1) σ

private theorem weight_eq_exp (β : ℝ) (σ : Config (box 2 L)) :
    weight β σ = exp (∑ b ∈ bonds (box 2 L),
      β * (spin (box 2 L) 1 σ b.1 * spin (box 2 L) 1 σ b.head)) :=
  characterWeight_eq_exp (fun _ => β) σ

private theorem weight_pos (σ : Config (box 2 L)) : 0 < weight β σ := characterWeight_pos σ

private theorem magnetization_eq_weight (β : ℝ) :
    magnetization (box 2 L) 1 β
      = (∑ σ, spin (box 2 L) 1 σ 0 * weight β σ) / ∑ σ : Config (box 2 L), weight β σ :=
  rfl

/-- The configurations whose domain wall contains the contour `C` carry at most the fraction
`e^{-2β|C|}` of the total weight. -/
private theorem sum_weight_le {C : Finset Edge} (hC : C ⊆ bonds (box 2 L))
    (hev : IsEvenBondSet C) :
    ∑ σ ∈ univ.filter (fun σ : Config (box 2 L) => C ⊆ domainWall σ), weight β σ
      ≤ exp (-(2 * β * C.card)) * ∑ σ : Config (box 2 L), weight β σ := by
  -- Flip the spins inside `C`.
  set flip : Config (box 2 L) ≃ Config (box 2 L) :=
    Equiv.mulRight fun x => insideSign C x.1 with hflip
  have hweight : ∀ σ : Config (box 2 L), C ⊆ domainWall σ →
      weight β σ = exp (-(2 * β * C.card)) * weight β (flip σ) := by
    intro σ hσ
    have hsign : ∀ x, signAt (flip σ) x = signAt σ x * insideSign C x := fun x => by
      unfold signAt
      split_ifs with hx
      · rfl
      · rw [insideSign_eq_one hσ hev hx, mul_one]
    have hbond : ∀ b : Edge,
        spin (box 2 L) 1 (flip σ) b.1 * spin (box 2 L) 1 (flip σ) (Bond.head b)
          = spin (box 2 L) 1 σ b.1 * spin (box 2 L) 1 σ (Bond.head b)
            + if b ∈ C then 2 else 0 := by
      intro b
      have hhead : Bond.head b = b.1 + e b.2 := rfl
      have h := insideSign_mul_insideSign hev b
      simp only [spin_eq_signAt, hsign, hhead, ← map_mul]
      rw [mul_mul_mul_comm, h, bondSign]
      split_ifs with hb
      · rw [(mem_filter.mp (hσ hb)).2]
        simp
        norm_num
      · rw [mul_one, add_zero]
    have hsum : ∑ b ∈ bonds (box 2 L), β * (spin (box 2 L) 1 (flip σ) b.1
          * spin (box 2 L) 1 (flip σ) b.head)
        = (∑ b ∈ bonds (box 2 L), β * (spin (box 2 L) 1 σ b.1 * spin (box 2 L) 1 σ b.head))
          + 2 * β * C.card := by
      simp only [hbond, mul_add, sum_add_distrib, mul_ite, mul_zero]
      rw [sum_ite_mem, inter_eq_right.mpr hC, sum_const, nsmul_eq_mul]
      ring
    rw [weight_eq_exp, weight_eq_exp, hsum, ← exp_add]
    congr 1
    ring
  rw [sum_congr rfl fun σ hσ => hweight σ (mem_filter.mp hσ).2, ← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
  rw [← Equiv.sum_comp flip (weight β)]
  exact sum_le_univ_sum_of_nonneg fun _ => (weight_pos _).le

/-- **Peierls' bound**: `⟨σ_0⟩⁺ ≥ 1 - 2 q / (1 - q)²` with `q = 4 e^{-2β}`, in every box. -/
theorem one_sub_le_magnetization_square (hq : 4 * exp (-(2 * β)) < 1) (L : ℕ) :
    1 - 2 * (4 * exp (-(2 * β)) / (1 - 4 * exp (-(2 * β))) ^ 2)
      ≤ magnetization (box 2 L) 1 β := by
  set q := 4 * exp (-(2 * β)) with hqdef
  have hq0 : 0 ≤ q := by positivity
  set Z := ∑ σ : Config (box 2 L), weight β σ with hZ
  have hZpos : 0 < Z := sum_pos (fun _ _ => weight_pos _) univ_nonempty
  set minus := univ.filter fun σ : Config (box 2 L) => signAt σ 0 = -1 with hminus
  classical
  set 𝒞 := (bonds (box 2 L)).powerset.filter fun C => IsEvenBondSet C ∧ C ∈ contours C.card
    with h𝒞
  -- Every configuration with a minus spin at the origin has a contour around the origin.
  have hcover : ∑ σ ∈ minus, weight β σ
      ≤ ∑ C ∈ 𝒞, ∑ σ ∈ univ.filter (fun σ : Config (box 2 L) => C ⊆ domainWall σ),
          weight β σ := by
    simp only [sum_filter (s := (univ : Finset (Config (box 2 L))))]
    rw [sum_comm, hminus, sum_filter]
    refine sum_le_sum fun σ _ => ?_
    have hnn : ∀ C ∈ 𝒞, 0 ≤ if C ⊆ domainWall σ then weight β σ else 0 := fun C _ => by
      split
      exacts [(weight_pos _).le, le_rfl]
    split_ifs with h
    swap
    · exact sum_nonneg hnn
    obtain ⟨C, hCD, hev, -, hC⟩ :=
      exists_contour (isEvenBondSet_domainWall σ) (insideSign_domainWall h)
    have hmem : C ∈ 𝒞 := mem_filter.mpr
      ⟨mem_powerset.mpr (hCD.trans (filter_subset _ _)), hev, hC⟩
    calc weight β σ = if C ⊆ domainWall σ then weight β σ else 0 := by simp [hCD]
      _ ≤ _ := single_le_sum hnn hmem
  -- Count the contours by their length.
  have hcount : ∑ C ∈ 𝒞, exp (-(2 * β * C.card)) ≤ q / (1 - q) ^ 2 := by
    rw [← sum_fiberwise_of_maps_to (g := card) (t := range ((bonds (box 2 L)).card + 1))
      fun C hC => mem_range.mpr (Nat.lt_succ_of_le (card_le_card
        (mem_powerset.mp (mem_filter.mp hC).1)))]
    have hterm : ∀ n, ∑ C ∈ 𝒞 with C.card = n, exp (-(2 * β * C.card)) ≤ n * q ^ n := by
      intro n
      have hsub : (𝒞.filter fun C => C.card = n) ⊆ contours n := fun C hC => by
        rw [mem_filter] at hC
        exact hC.2 ▸ (mem_filter.mp hC.1).2.2
      have hcard := (card_le_card hsub).trans (card_contours_le n)
      rw [sum_congr rfl fun C hC => by rw [(mem_filter.mp hC).2], sum_const, nsmul_eq_mul]
      have hexp : exp (-(2 * β * n)) = exp (-(2 * β)) ^ n := by
        rw [← exp_natCast_mul]; congr 1; ring
      rw [hexp, hqdef, mul_pow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    have hser := hasSum_coe_mul_geometric_of_norm_lt_one (𝕜 := ℝ) (r := q)
      (by rwa [Real.norm_of_nonneg hq0])
    exact (sum_le_sum fun n _ => hterm n).trans
      (sum_le_hasSum _ (fun n _ => by positivity) hser)
  have hmain : ∑ σ ∈ minus, weight β σ ≤ q / (1 - q) ^ 2 * Z := by
    refine hcover.trans ((sum_le_sum fun C hC => ?_).trans
      ((sum_mul _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right hcount hZpos.le)))
    have hC' := mem_filter.mp hC
    exact sum_weight_le (mem_powerset.mp hC'.1) hC'.2.1
  -- `⟨σ_0⟩ = 1 - 2 P(σ_0 = -1)`.
  have hspin : ∑ σ : Config (box 2 L), spin (box 2 L) 1 σ 0 * weight β σ
      = Z - 2 * ∑ σ ∈ minus, weight β σ := by
    rw [hminus, sum_filter, mul_sum, hZ, ← sum_sub_distrib]
    refine sum_congr rfl fun σ _ => ?_
    rw [spin_eq_signAt]
    rcases Int.units_eq_one_or (signAt σ 0) with h | h
    · simp [h, show (1 : ℤˣ) ≠ -1 by decide]
    · simp [h]; ring
  rw [magnetization_eq_weight, hspin, ← hZ, le_div_iff₀ hZpos]
  nlinarith

/-- For `β ≥ log 4` the magnetization is at least `1/9` in every box. -/
theorem one_ninth_le_magnetization_square (hβ : log 4 ≤ β) (L : ℕ) :
    1 / 9 ≤ magnetization (box 2 L) 1 β := by
  have h16 : exp (-(2 * β)) ≤ 1 / 16 := by
    have h : exp (-(2 * log 4)) = 1 / 16 := by
      rw [exp_neg, two_mul, exp_add, exp_log (by norm_num : (0 : ℝ) < 4)]
      norm_num
    exact (exp_le_exp.mpr (by linarith)).trans_eq h
  have hpos := exp_pos (-(2 * β))
  refine le_trans ?_ (one_sub_le_magnetization_square (by linarith) L)
  have : 4 * exp (-(2 * β)) / (1 - 4 * exp (-(2 * β))) ^ 2 ≤ 4 / 9 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  linarith

/-- **Spontaneous magnetization in two dimensions**: `m⁺_2(β) ≥ 1/9` for `β ≥ log 4`. -/
theorem one_ninth_le_spontaneousMagnetization_two (hβ : log 4 ≤ β) :
    1 / 9 ≤ spontaneousMagnetization 2 β :=
  le_ciInf (one_ninth_le_magnetization_square hβ)

/-- At low temperature the two-dimensional magnetization is almost saturated:
`m⁺_2(β) → 1` as `β → ∞`. -/
theorem tendsto_spontaneousMagnetization_two :
    Tendsto (spontaneousMagnetization 2) atTop (𝓝 1) := by
  have hq : Tendsto (fun β : ℝ => 4 * exp (-(2 * β))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (two_pos (α := ℝ)))).const_mul 4
  have hlow : Tendsto
      (fun β : ℝ => 1 - 2 * (4 * exp (-(2 * β)) / (1 - 4 * exp (-(2 * β))) ^ 2))
      atTop (𝓝 1) := by
    have h := tendsto_const_nhds.sub ((hq.div ((tendsto_const_nhds.sub hq).pow 2)
      (by norm_num : ((1 : ℝ) - 0) ^ 2 ≠ 0)).const_mul 2) (f := fun _ => (1 : ℝ))
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [hq.eventually_lt_const one_pos] with β hβ
    exact le_ciInf (one_sub_le_magnetization_square hβ)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with β hβ
    exact spontaneousMagnetization_le_one hβ

end PhysicsMath.StatisticalMechanics.IsingModel
