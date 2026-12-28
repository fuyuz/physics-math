module

public import Mathlib.Analysis.Complex.Exponential
public import PhysicsMath.GaugeTheory.Lattice.Box
public import PhysicsMath.GaugeTheory.Lattice.StrongCoupling

/-!
# Confinement at strong coupling: the area law in a box of `ℤ^d`

For a rectangular loop with sides `R` and `T` in a box of `ℤ^d`, every mod-`n` surface has at least
`R T` plaquettes. With the area law of `StrongCoupling.lean` this gives
`|⟨W_{R×T}⟩| ≤ N · 2^(4 d (R + T)) · (2^(8 d) (e^(2β) - 1))^(R T)`, uniformly in the size of the
box. Hence `-log |⟨W_{R×T}⟩| ≥ σ R T`, with a string tension `σ` that is as large as one likes at
strong enough coupling: the energy of two static charges grows at least linearly with their
distance.

The reading of `-log ⟨W_{R×T}⟩ / T` for `T → ∞` as the energy of two charges at distance `R` is the
usual physical interpretation; no transfer matrix is constructed here. The theorem assumes `d ≥ 2`
only implicitly: in one dimension there are no two directions `μ ≠ ν`.

## Physical assumptions
Those of `Lattice/Basic.lean`.

## Main results
- `norm_expectation_box_le`: the bound for every path in the box
- `norm_expectation_box_le_pow`: the same in the form `N K^|C| (K β)^A`
- `le_card_of_isSurface_rectangle`: a surface bounded by an `R × T` rectangle has at least `R T`
  plaquettes
- `norm_expectation_rectangle_le`: the area law for rectangles
- `exists_string_tension`: a linear potential between static charges

## References
- K. G. Wilson, *Confinement of quarks*, Phys. Rev. D 10, 2445 (1974)
- K. Osterwalder, E. Seiler, *Gauge field theories on a lattice*, Ann. Phys. 110, 440 (1978)
-/

@[expose] public section

open Real MeasureTheory Matrix Finset PhysicsMath.Mathematics

namespace PhysicsMath.GaugeTheory.Lattice.Box

variable {d L : ℕ}

/-! ### Every edge lies in at most `2 d` plaquettes -/

theorem card_plaquettesAt_le (e : Edge d L) :
    (plaquettesAt (boxLattice d L) e).card ≤ 2 * d := by
  set x := e.1.1 with hx
  set l := e.1.2 with hl
  -- A plaquette at `e` is determined by its other direction and by whether it starts at `x`.
  set f : Plaquette d L → Fin d × Bool :=
    fun p => (if p.1.2.1 = l then p.1.2.2 else p.1.2.1, decide (p.1.1 = x)) with hf
  have hshift : ∀ (y : Site d L) (κ : Fin d), (y κ : ℕ) < L → shift y κ ≠ y := fun y κ h h' => by
    have h1 := val_shift_apply_self y h
    rw [h'] at h1
    omega
  have hinj : ∀ (y y' : Site d L) (κ : Fin d), (y κ : ℕ) < L → (y' κ : ℕ) < L →
      shift y κ = shift y' κ → y = y' := fun y y' κ h h' heq => by
    refine funext fun i => ?_
    rcases eq_or_ne i κ with rfl | hi
    · have h1 := val_shift_apply_self y h
      rw [heq, val_shift_apply_self y' h'] at h1
      exact Fin.ext (by omega)
    · rw [← shift_apply_of_ne y hi, heq, shift_apply_of_ne y' hi]
  have key : ∀ p ∈ plaquettesAt (boxLattice d L) e,
      (p.1.2.1 = l ∨ p.1.2.2 = l) ∧ (p.1.1 = x ∨ ∃ κ, κ = (f p).1 ∧ shift p.1.1 κ = x) := by
    intro p hp
    have hpe := (mem_filter.mp hp).2
    simp only [pathSupport, boxLattice, plaquetteBoundary, List.map_cons, List.map_nil,
      List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hpe
    have hne := p.2.1.ne
    rcases hpe with h | h | h | h <;>
      · have h1 : x = _ := congrArg (fun e : Edge d L => e.1.1) h
        have h2 : l = _ := congrArg (fun e : Edge d L => e.1.2) h
        dsimp only at h1 h2
        first
          | exact ⟨.inl h2.symm, .inl h1.symm⟩
          | exact ⟨.inr h2.symm, .inl h1.symm⟩
          | exact ⟨.inr h2.symm, .inr ⟨_, by simp [hf, h2, hne], h1.symm⟩⟩
          | exact ⟨.inl h2.symm, .inr ⟨_, by simp [hf, h2], h1.symm⟩⟩
  have hinjOn : Set.InjOn f (plaquettesAt (boxLattice d L) e) := by
    intro p hp q hq h
    obtain ⟨hp1, hp2⟩ := key p hp
    obtain ⟨hq1, hq2⟩ := key q hq
    obtain ⟨hdir, hbase⟩ := Prod.mk.inj h
    have hdirs : p.1.2 = q.1.2 := by
      have hp3 := p.2.1
      have hq3 := q.2.1
      split_ifs at hdir <;> refine Prod.ext ?_ ?_ <;> omega
    have hsites : p.1.1 = q.1.1 := by
      rw [decide_eq_decide] at hbase
      by_cases hpx : p.1.1 = x
      · rw [hpx, hbase.mp hpx]
      obtain ⟨κ, hκ, hκx⟩ := hp2.resolve_left hpx
      obtain ⟨κ', hκ', hκx'⟩ := hq2.resolve_left (mt hbase.mpr hpx)
      have hκκ : κ' = κ := by rw [hκ, hκ']; exact (congrArg Prod.fst h).symm
      rw [hκκ] at hκx'
      have hlt : ∀ r : Plaquette d L, κ = r.1.2.1 ∨ κ = r.1.2.2 → (r.1.1 κ : ℕ) < L := by
        rintro r (h | h)
        exacts [h ▸ r.2.2.1, h ▸ r.2.2.2]
      have hmem : κ = p.1.2.1 ∨ κ = p.1.2.2 := by
        rw [hκ]
        simp only [hf]
        split_ifs
        exacts [.inr rfl, .inl rfl]
      exact hinj _ _ κ (hlt p hmem) (hlt q (hdirs ▸ hmem)) (hκx.trans hκx'.symm)
    exact Subtype.ext (Prod.ext hsites hdirs)
  refine (card_le_card_of_injOn f (fun _ _ => mem_univ _) hinjOn).trans_eq ?_
  rw [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-! ### A surface bounded by a rectangle has at least `R T` plaquettes -/

section Surface

variable (a : Site d L) {μ ν : Fin d} (hμν : μ ≠ ν) {R T n : ℕ}
  (hR : (a μ : ℕ) + R ≤ L) (hT : (a ν : ℕ) + T ≤ L)

/-- The number of times a chain crosses the ray that starts at the square `(i, j)` of the
`(μ, ν)` plane and runs in the direction `μ`. -/
private def rayCount (μ ν : Fin d) (i j : ℕ) (c : Edge d L → ZMod n) : ZMod n :=
  ∑ e, if e.1.2 = ν ∧ (e.1.1 ν : ℕ) = a ν + j ∧ (a μ : ℕ) + i < e.1.1 μ then c e else 0

private theorem rayCount_sum {ι : Type*} (s : Finset ι) (i j : ℕ) (c : ι → Edge d L → ZMod n) :
    rayCount a μ ν i j (∑ k ∈ s, c k) = ∑ k ∈ s, rayCount a μ ν i j (c k) := by
  unfold rayCount
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp [Finset.sum_apply]

private theorem rayCount_smul (i j : ℕ) (r : ZMod n) (c : Edge d L → ZMod n) :
    rayCount a μ ν i j (r • c) = r * rayCount a μ ν i j c := by
  unfold rayCount
  rw [mul_sum]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

/-- The crossing number of a path, step by step. -/
private theorem rayCount_chain (i j : ℕ) (l : List (Edge d L × Bool)) :
    rayCount a μ ν i j (chain n l) = (l.map fun s =>
      if s.1.1.2 = ν ∧ (s.1.1.1 ν : ℕ) = a ν + j ∧ (a μ : ℕ) + i < s.1.1.1 μ
        then (if s.2 then (1 : ZMod n) else -1) else 0).sum := by
  induction l with
  | nil => simp [rayCount, chain]
  | cons s l ih =>
    have h : chain n (s :: l) = Pi.single s.1 (if s.2 then 1 else -1) + chain n l := by
      simp [chain]
    have hadd : ∀ c c' : Edge d L → ZMod n,
        rayCount a μ ν i j (c + c') = rayCount a μ ν i j c + rayCount a μ ν i j c' := by
      intro c c'
      unfold rayCount
      rw [← sum_add_distrib]
      exact sum_congr rfl fun e _ => by split_ifs <;> simp
    rw [h, hadd, ih, List.map_cons, List.sum_cons]
    congr 1
    unfold rayCount
    rw [sum_eq_single s.1 (fun e _ he => by rw [Pi.single_eq_of_ne he, ite_self])
      fun h => absurd (mem_univ _) h, Pi.single_eq_same]

/-- The boundary of a plaquette that does not lie over the square `(i, j)` does not cross the
ray. -/
private theorem rayCount_boundary {i j : ℕ} (p : Plaquette d L)
    (h : rayCount a μ ν i j (chain n ((boxLattice d L).boundary p)) ≠ 0) :
    (p.1.1 μ : ℕ) = a μ + i ∧ (p.1.1 ν : ℕ) = a ν + j := by
  obtain ⟨⟨x, κ, l⟩, hκl, hκ, hl⟩ := p
  dsimp only at *
  rw [rayCount_chain] at h
  simp only [boxLattice, plaquetteBoundary, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, ite_true, Bool.false_eq_true, ite_false] at h
  have hsame : ∀ κ' : Fin d, κ' ≠ μ → κ' ≠ ν →
      (shift x κ' μ : ℕ) = x μ ∧ (shift x κ' ν : ℕ) = x ν := fun κ' h1 h2 => by
    rw [shift_apply_of_ne x h1.symm, shift_apply_of_ne x h2.symm]
    exact ⟨rfl, rfl⟩
  -- Shifting in a direction other than `ν` changes the count only over the square.
  have hcross : ∀ κ' : Fin d, κ' ≠ ν → (x κ' : ℕ) < L →
      ¬((shift x κ' ν : ℕ) = a ν + j ∧ (a μ : ℕ) + i < shift x κ' μ
        ↔ (x ν : ℕ) = a ν + j ∧ (a μ : ℕ) + i < x μ) →
      (x μ : ℕ) = a μ + i ∧ (x ν : ℕ) = a ν + j := by
    intro κ' hκ' hlt hne
    rcases eq_or_ne κ' μ with rfl | hμ
    · rw [shift_apply_of_ne x hκ'.symm, val_shift_apply_self x hlt] at hne
      omega
    · rw [(hsame κ' hμ hκ').1, (hsame κ' hμ hκ').2] at hne
      exact absurd Iff.rfl hne
  by_cases hlν : l = ν
  · subst hlν
    refine hcross κ hκl.ne hκ fun hiff => h ?_
    simp only [hκl.ne, false_and, ite_false, true_and, hiff]
    split_ifs <;> simp
  by_cases hκν : κ = ν
  · subst hκν
    refine hcross l hlν hl fun hiff => h ?_
    simp only [hlν, false_and, ite_false, true_and, hiff]
    split_ifs <;> simp
  · exact absurd (by simp [hlν, hκν]) h

include hμν in
/-- The rectangle crosses the ray of each of its squares once. -/
private theorem rayCount_rectangle {i j : ℕ} (hi : i < R) (hj : j < T) :
    rayCount a μ ν i j (chain n (rectangle a hμν hR hT)) = 1 := by
  rw [rayCount_chain]
  simp only [rectangle, sideμ, sideν, reversePath, List.map_append, List.sum_append,
    List.map_reverse, List.sum_reverse, List.map_ofFn, Function.comp_def,
    List.sum_ofFn, hμν, false_and, ite_false, sum_const_zero, zero_add, add_zero,
    Bool.not_true, Bool.false_eq_true, ite_true, true_and]
  have hright : ∀ k : Fin T, (corner a μ ν R k ν : ℕ) = a ν + j ∧
      (a μ : ℕ) + i < corner a μ ν R k μ ↔ k = ⟨j, hj⟩ := fun k => by
    rw [val_corner_right a (by omega), val_corner_left a hμν hR, Fin.ext_iff]
    dsimp only
    omega
  have hleft : ∀ k : Fin T, ¬((corner a μ ν 0 k ν : ℕ) = a ν + j ∧
      (a μ : ℕ) + i < corner a μ ν 0 k μ) := fun k h => by
    rw [val_corner_left a hμν (by omega)] at h
    omega
  simp [hright, hleft]

include hμν in
/-- **Every surface bounded by an `R × T` rectangle has at least `R T` plaquettes**: it has to
cover every square of the rectangle in the projection onto its plane. -/
theorem le_card_of_isSurface_rectangle (hn : 1 < n) (s : Plaquette d L → ZMod n)
    (hs : IsSurface (boxLattice d L) n s (rectangle a hμν hR hT)) :
    R * T ≤ (univ.filter fun p => s p ≠ 0).card := by
  have : Fact (1 < n) := ⟨hn⟩
  have h : ∀ q : Fin R × Fin T, ∃ p, s p ≠ 0 ∧
      (p.1.1 μ : ℕ) = a μ + q.1 ∧ (p.1.1 ν : ℕ) = a ν + q.2 := fun q => by
    have h1 := rayCount_rectangle a hμν hR hT (n := n) q.1.2 q.2.2
    rw [← hs, rayCount_sum] at h1
    simp only [rayCount_smul] at h1
    obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero)
    exact ⟨p, left_ne_zero_of_mul hp,
      rayCount_boundary a p (right_ne_zero_of_mul hp)⟩
  choose f hf hfμ hfν using h
  have hinj : Function.Injective f := fun q q' h => by
    have h1 := hfμ q
    have h2 := hfν q
    rw [h, hfμ q'] at h1
    rw [h, hfν q'] at h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have := card_le_card_of_injOn (s := univ) (t := univ.filter fun p => s p ≠ 0) f
    (fun q _ => mem_filter.mpr ⟨mem_univ _, hf q⟩) hinj.injOn
  simpa using this

end Surface

/-! ### The area law -/

section Bound

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  {N : ℕ} {ρ : G →* unitaryGroup (Fin N) ℂ} {n : ℕ} [NeZero n] {z : G} {ω : ℂ} {β : ℝ}

/-- The area law for every path in the box, with `A` a lower bound for the number of plaquettes of
the surfaces that it bounds. -/
theorem norm_expectation_box_le (hρ : Continuous ρ) (hω : IsPrimitiveRoot ω n)
    (hz : repMatrix ρ z = ω • 1) (hβ : 0 ≤ β) (hsmall : 2 ^ (8 * d) * (exp (2 * β) - 1) ≤ 1)
    (C : List (Edge d L × Bool)) {A : ℕ}
    (hA : ∀ s, IsSurface (boxLattice d L) n s C → A ≤ (univ.filter fun p => s p ≠ 0).card) :
    ‖expectation ρ (boxLattice d L) β (wilsonLoop ρ C)‖
      ≤ N * 2 ^ (2 * d * C.length) * (2 ^ (8 * d) * (exp (2 * β) - 1)) ^ A := by
  have h8 : 4 * (2 * d) = 8 * d := by ring
  have h := norm_expectation_wilsonLoop_le (boxLattice d L) hρ hω hz (Δ := 2 * d) (ℓ := 4)
    card_plaquettesAt_le (fun p => (length_boundary p).le) hβ (h8 ▸ hsmall) C hA
  rwa [h8] at h

/-- The area law in the form `N K^|C| (K β)^A` with `K = 2^(8 d + 2)`, for `β ≤ 1/K`. -/
theorem norm_expectation_box_le_pow (hρ : Continuous ρ) (hω : IsPrimitiveRoot ω n)
    (hz : repMatrix ρ z = ω • 1) (hβ : 0 ≤ β) (hsmall : 2 ^ (8 * d + 2) * β ≤ 1)
    (C : List (Edge d L × Bool)) {A : ℕ}
    (hA : ∀ s, IsSurface (boxLattice d L) n s C → A ≤ (univ.filter fun p => s p ≠ 0).card) :
    ‖expectation ρ (boxLattice d L) β (wilsonLoop ρ C)‖
      ≤ N * (2 ^ (8 * d + 2)) ^ C.length * (2 ^ (8 * d + 2) * β) ^ A := by
  have hβ2 : 2 * β ≤ 1 := by
    have h4 : (4 : ℝ) ≤ 2 ^ (8 * d + 2) := by
      rw [pow_add]
      nlinarith [one_le_pow₀ (M₀ := ℝ) (a := 2) one_le_two (n := 8 * d)]
    nlinarith [mul_le_mul_of_nonneg_right h4 hβ]
  have hu : exp (2 * β) - 1 ≤ 4 * β := by
    have h := abs_exp_sub_one_le (x := 2 * β) (by rwa [abs_of_nonneg (by positivity)])
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * β)] at h
    linarith [le_abs_self (exp (2 * β) - 1)]
  have hq : 2 ^ (8 * d) * (exp (2 * β) - 1) ≤ 2 ^ (8 * d + 2) * β := by
    rw [pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hu.trans_eq (by norm_num)) (by positivity)
  have hu0 : 0 ≤ exp (2 * β) - 1 := sub_nonneg.mpr (one_le_exp (by positivity))
  refine (norm_expectation_box_le hρ hω hz hβ (hq.trans hsmall) C hA).trans ?_
  refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ N.cast_nonneg)
    (pow_le_pow_left₀ (mul_nonneg (by positivity) hu0) hq A)
    (pow_nonneg (mul_nonneg (by positivity) hu0) A) (by positivity)
  rw [← pow_mul]
  exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ (by omega))

variable (a : Site d L) {μ ν : Fin d} (hμν : μ ≠ ν) {R T : ℕ}
  (hR : (a μ : ℕ) + R ≤ L) (hT : (a ν : ℕ) + T ≤ L)

/-- **The area law** for a rectangular Wilson loop at strong coupling, uniformly in the size of
the box. -/
theorem norm_expectation_rectangle_le (hρ : Continuous ρ) (hω : IsPrimitiveRoot ω n)
    (hn : 1 < n) (hz : repMatrix ρ z = ω • 1) (hβ : 0 ≤ β)
    (hsmall : 2 ^ (8 * d) * (exp (2 * β) - 1) ≤ 1) :
    ‖expectation ρ (boxLattice d L) β (wilsonLoop ρ (rectangle a hμν hR hT))‖
      ≤ N * 2 ^ (4 * d * (R + T)) * (2 ^ (8 * d) * (exp (2 * β) - 1)) ^ (R * T) := by
  have h := norm_expectation_box_le hρ hω hz hβ hsmall (rectangle a hμν hR hT)
    (le_card_of_isSurface_rectangle a hμν hR hT hn)
  have hlen : 2 * d * (rectangle a hμν hR hT).length = 4 * d * (R + T) := by
    rw [length_rectangle]
    ring
  rwa [hlen] at h

/-- **A linear potential between static charges**: for every `σ` there is a `β₀ > 0` such that
`|⟨W_{R×T}⟩| ≤ exp (-σ R T)` for all `β < β₀`, all boxes and all rectangles. -/
theorem exists_string_tension (hρ : Continuous ρ) (hω : IsPrimitiveRoot ω n) (hn : 1 < n)
    (hz : repMatrix ρ z = ω • 1) (d : ℕ) (σ : ℝ) :
    ∃ β₀ > 0, ∀ β, 0 ≤ β → β < β₀ → ∀ (L : ℕ) (a : Site d L) (μ ν : Fin d) (hμν : μ ≠ ν)
      (R T : ℕ) (hR : (a μ : ℕ) + R ≤ L) (hT : (a ν : ℕ) + T ≤ L), 0 < R → 0 < T →
      ‖expectation ρ (boxLattice d L) β (wilsonLoop ρ (rectangle a hμν hR hT))‖
        ≤ exp (-(σ * (R * T))) := by
  set c : ℝ := max σ 0 + N + 8 * d with hc
  have hc0 : 0 ≤ c := by positivity
  set ε : ℝ := exp (-c) / 2 ^ (8 * d) with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨log (1 + ε) / 2, div_pos (log_pos (by linarith)) two_pos, fun β hβ hβ₀ L a μ ν hμν
    R T hR hT hR0 hT0 => ?_⟩
  have hu : exp (2 * β) - 1 < ε := by
    have h : 2 * β < log (1 + ε) := by linarith
    have := (lt_log_iff_exp_lt (by positivity)).mp h
    linarith
  have hu0 : 0 ≤ exp (2 * β) - 1 := sub_nonneg.mpr (one_le_exp (by positivity))
  have hq : 2 ^ (8 * d) * (exp (2 * β) - 1) ≤ exp (-c) := by
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    exact hu.le
  have h := norm_expectation_rectangle_le a hμν hR hT hρ hω hn hz hβ
    (hq.trans (exp_le_one_iff.mpr (neg_nonpos.mpr hc0)))
  refine h.trans ?_
  have hRT : R + T ≤ 2 * (R * T) := by
    have h1 := Nat.le_mul_of_pos_right R hT0
    have h2 := Nat.le_mul_of_pos_left T hR0
    omega
  have h2 : (2 : ℝ) ^ (4 * d * (R + T)) ≤ exp (8 * d * (R * T)) := by
    have h2e : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1 : ℝ)]
    have hpow : (8 * d * (R * T) : ℝ) = ((8 * d * (R * T) : ℕ) : ℝ) * 1 := by push_cast; ring
    rw [hpow, exp_natCast_mul]
    refine (pow_le_pow_right₀ one_le_two ?_).trans (pow_le_pow_left₀ zero_le_two h2e _)
    calc 4 * d * (R + T) ≤ 4 * d * (2 * (R * T)) := Nat.mul_le_mul_left _ hRT
      _ = 8 * d * (R * T) := by ring
  have hN : (N : ℝ) ≤ exp (N * (R * T)) := by
    have h1 : (1 : ℝ) ≤ R * T := by exact_mod_cast Nat.mul_pos hR0 hT0
    linarith [add_one_le_exp ((N : ℝ) * (R * T)),
      le_mul_of_one_le_right (Nat.cast_nonneg (α := ℝ) N) h1]
  have h3 : (2 ^ (8 * d) * (exp (2 * β) - 1)) ^ (R * T) ≤ exp (-c * (R * T)) := by
    rw [← Nat.cast_mul, mul_comm (-c), exp_natCast_mul]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) hu0) hq _
  refine (mul_le_mul (mul_le_mul hN h2 (by positivity) (exp_pos _).le) h3
    (pow_nonneg (mul_nonneg (by positivity) hu0) _) (by positivity)).trans ?_
  rw [← exp_add, ← exp_add, exp_le_exp]
  have hstep := mul_le_mul_of_nonneg_right (le_max_left σ 0)
    (by positivity : (0 : ℝ) ≤ R * T)
  have hsum : N * (R * T : ℝ) + 8 * d * (R * T) + -c * (R * T) = -(max σ 0 * (R * T)) := by
    rw [hc]
    ring
  linarith

end Bound

end PhysicsMath.GaugeTheory.Lattice.Box
