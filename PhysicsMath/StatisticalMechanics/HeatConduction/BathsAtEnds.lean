module

public import PhysicsMath.StatisticalMechanics.HeatConduction.MaximumPrinciple

/-!
# A chain between two baths: the current and the flux identity

Baths with friction `γ > 0` at the two ends, at the temperatures `T_L` (particle `1`) and `T_R`
(particle `N`), and random reversals of all velocities at the rate `λ ≥ 0`. Let `N ≥ 2`.

The current of energy `J` is the same through every spring and equals the power
`γ (T_L - ⟨p₁²⟩) = γ (⟨p_N²⟩ - T_R)` of the baths. It flows from hot to cold.

Let `𝓕ₓ = k ⟨rₓ²⟩ + ⟨pₓ p_{x+1}⟩` for the bonds `x = 0 … N` (`p₀ = p_{N+1} = 0`). Then `𝓕ₓ`
falls along the chain exactly linearly: `𝓕ₓ - 𝓕_{x-1} = -4λJ/k` at an inner particle and
`-(γ + 2λ) J/k` at the ends.

## Physical assumptions
As in `Basic.lean`.

## Main definitions
- `BathsAtEnds`, `BathsAtEnds.chain`, `BathsAtEnds.flux`

## Main results
- `Chain.IsStationaryMoments.flux_sub_flux`: the identity for any baths
- `BathsAtEnds.current_eq`, `.current_eq_hot`, `.current_eq_cold`
- `BathsAtEnds.current_nonneg`, `.current_pos`
- `BathsAtEnds.flux_eq`, `.current_mul`, `.current_le`

## References
- Z. Rieder, J. L. Lebowitz, E. Lieb, *Properties of a harmonic crystal in a stationary
  nonequilibrium state*, J. Math. Phys. **8**, 1073 (1967)
- C. Bernardin, S. Olla, *Fourier's law for a microscopic model of heat conduction*,
  J. Stat. Phys. **121**, 271 (2005)
- A. Dhar, K. Venkateshan, J. L. Lebowitz, *Heat conduction in disordered harmonic lattices with
  energy-conserving noise*, Phys. Rev. E **83**, 021108 (2011)
-/

@[expose] public section

open Matrix Finset PhysicsMath.Mathematics

namespace PhysicsMath.StatisticalMechanics.HeatConduction

variable {N : ℕ}

/-- The flux identity at particle `x`, for any baths:
`𝓕ₓ - 𝓕_{x-1} = -(γₓ + 2λ) (Jₓ + J_{x-1}) / k` with `𝓕ₓ = k ⟨rₓ²⟩ + ⟨pₓ p_{x+1}⟩`. -/
theorem Chain.IsStationaryMoments.flux_sub_flux {S : Chain N}
    {C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ} (h : S.IsStationaryMoments C) {x : ℕ}
    (hx : 1 ≤ x) (hxN : x ≤ N) :
    (S.stiffness * bondBond C x x + velVel C x (x + 1))
        - (S.stiffness * bondBond C (x - 1) (x - 1) + velVel C (x - 1) x)
      = -((wall S.friction x + 2 * S.rate) * (S.current C x + S.current C (x - 1)))
        / S.stiffness := by
  obtain ⟨y, rfl⟩ : ∃ y, x = y + 1 := ⟨x - 1, by omega⟩
  have h1 := h.velVel_add (y + 1 + 1) hx hxN
  have h2 := h.velVel_add y hx hxN
  rw [Nat.add_sub_cancel] at h1 h2 ⊢
  have hz1 := h.posVel_antisymm (y + 1) (y + 1 + 1)
  have hX : ∀ a b, posPos C a b = posPos C b a := fun _ _ => corr_comm h.isSymm _ _
  have hY : velVel C (y + 1 + 1) (y + 1) = velVel C (y + 1) (y + 1 + 1) := corr_comm h.isSymm _ _
  have hk := S.stiffness_pos.ne'
  rw [eq_div_iff hk]
  simp only [Chain.current, bondVel_eq, bondBond_eq, h.posVel_self]
  rw [hY] at h1
  simp only [hX (y + 1 + 1) (y + 1), hX (y + 1 + 1) y, hX (y + 1) y] at h1 h2 ⊢
  linear_combination S.stiffness * (h1 - h2)
    + S.stiffness * (wall S.friction (y + 1) + 2 * S.rate) * hz1

/-- **A chain between two baths**: stiffness `k`, friction `γ` of the baths at the two ends, rate
`λ` of the reversals, temperatures `T_L` and `T_R` of the baths. -/
structure BathsAtEnds where
  /-- The stiffness `k` of the springs. -/
  stiffness : ℝ
  /-- The friction `γ` of the two baths. -/
  friction : ℝ
  /-- The rate `λ` of the reversals. -/
  rate : ℝ
  /-- The temperature `T_L` of the bath at particle `1`. -/
  hot : ℝ
  /-- The temperature `T_R` of the bath at particle `N`. -/
  cold : ℝ
  stiffness_pos : 0 < stiffness
  friction_pos : 0 < friction
  rate_nonneg : 0 ≤ rate

namespace BathsAtEnds

variable (P : BathsAtEnds)

/-- The chain of `N` particles with these baths. -/
def chain (N : ℕ) : Chain N where
  stiffness := P.stiffness
  friction i := if i.val = 0 ∨ i.val + 1 = N then P.friction else 0
  temperature i := if i.val = 0 then P.hot else P.cold
  rate := P.rate
  stiffness_pos := P.stiffness_pos
  friction_nonneg i := by
    split_ifs
    exacts [P.friction_pos.le, le_rfl]
  rate_nonneg := P.rate_nonneg

/-- `𝓕ₓ = k ⟨rₓ²⟩ + ⟨pₓ p_{x+1}⟩`. -/
def flux (C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ) (x : ℕ) : ℝ :=
  P.stiffness * bondBond C x x + velVel C x (x + 1)

theorem hasFirstBath : (P.chain N).HasFirstBath := fun i hi => by
  simp [chain, hi, P.friction_pos]

theorem wall_friction {a : ℕ} (ha : 1 ≤ a) (haN : a ≤ N) :
    wall (P.chain N).friction a = if a = 1 ∨ a = N then P.friction else 0 := by
  obtain ⟨i, rfl⟩ : ∃ i : Fin N, a = i + 1 := ⟨⟨a - 1, by omega⟩, by simp; omega⟩
  rw [wall_apply]
  exact if_congr (by omega) rfl rfl

theorem wall_temperature_one (hN : 1 ≤ N) : wall (P.chain N).temperature 1 = P.hot := by
  rw [wall, dite_eq_left ⟨le_rfl, hN⟩]
  simp [chain]

theorem wall_temperature_last (hN : 2 ≤ N) : wall (P.chain N).temperature N = P.cold := by
  rw [wall, dite_eq_left ⟨by omega, le_rfl⟩]
  exact ite_eq_right (show ¬N - 1 = 0 by omega)

/-- The temperatures of the baths lie between `T_R` and `T_L`. -/
theorem temperature_mem (h : P.cold ≤ P.hot) (i : Fin N) :
    (P.chain N).temperature i ∈ Set.Icc P.cold P.hot := by
  simp only [chain]
  split_ifs
  exacts [⟨h, le_rfl⟩, ⟨le_rfl, h⟩]

variable {P} {C : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℝ}
  (h : (P.chain N).IsStationaryMoments C)
include h

/-- **The current is the same through every spring**: `Jᵢ = J₁`. -/
theorem current_eq {i : ℕ} (hi : 1 ≤ i) (hiN : i < N) :
    (P.chain N).current C i = (P.chain N).current C 1 := by
  induction i, hi using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    have h1 := h.current_sub_current (i := i + 1) (by omega) hiN.le
    rw [P.wall_friction (by omega) hiN.le, ite_eq_right (by omega), zero_mul, sub_eq_zero,
      Nat.add_sub_cancel] at h1
    rw [h1, ih (by omega)]

/-- `J = γ (T_L - ⟨p₁²⟩)`. -/
theorem current_eq_hot (hN : 2 ≤ N) :
    (P.chain N).current C 1 = P.friction * (P.hot - velVel C 1 1) := by
  have h1 := h.current_sub_current (i := 1) le_rfl (by omega)
  have h0 : (P.chain N).current C 0 = 0 := by
    rw [Chain.IsStationaryMoments.current_zero, h.posVel_self, mul_zero, neg_zero]
  rwa [P.wall_friction le_rfl (by omega), ite_eq_left (Or.inl rfl),
    P.wall_temperature_one (by omega), Nat.sub_self, h0, sub_zero] at h1

/-- `J = γ (⟨p_N²⟩ - T_R)`. -/
theorem current_eq_cold (hN : 2 ≤ N) :
    (P.chain N).current C 1 = P.friction * (velVel C N N - P.cold) := by
  have h1 := h.current_sub_current (i := N) (by omega) le_rfl
  have h0 : (P.chain N).current C N = 0 := by
    rw [Chain.IsStationaryMoments.current_last]
    have : posVel C N (N + 1) = 0 := by
      rw [posVel, velObs_eq_zero (by omega), corr_zero_right]
    rw [this, mul_zero]
  rw [P.wall_friction (by omega) le_rfl, ite_eq_left (Or.inr rfl), P.wall_temperature_last hN, h0,
    zero_sub, current_eq h (i := N - 1) (by omega) (by omega)] at h1
  linear_combination -h1

/-- **Heat does not flow from cold to hot.** -/
theorem current_nonneg (hN : 2 ≤ N) (hT : P.cold ≤ P.hot) : 0 ≤ (P.chain N).current C 1 := by
  rw [current_eq_hot h hN]
  refine mul_nonneg P.friction_pos.le (sub_nonneg.2 ?_)
  exact (h.velVel_self_mem_Icc (P.hasFirstBath) (fun i _ => (P.temperature_mem hT i).1)
    (fun i _ => (P.temperature_mem hT i).2) le_rfl (by omega)).2

omit h in
private theorem springMatrix_mulVec_rev (k : ℝ) (w : Fin N → ℝ) :
    springMatrix N k *ᵥ (w ∘ Fin.rev) = (springMatrix N k *ᵥ w) ∘ Fin.rev := by
  have hs : (springMatrix N k).submatrix Fin.rev Fin.rev = springMatrix N k := by
    ext i j
    have hi := Fin.val_rev i
    have hj := Fin.val_rev j
    simp only [submatrix_apply, springMatrix, of_apply]
    rw [show (if (Fin.rev j).val + 1 = (Fin.rev i).val + 1 then 2 * k else 0)
        = if j.val + 1 = i.val + 1 then 2 * k else 0 from if_congr (by omega) rfl rfl,
      show (if (Fin.rev j).val + 1 = (Fin.rev i).val then k else 0)
        = if j.val + 1 = i.val + 2 then k else 0 from if_congr (by omega) rfl rfl,
      show (if (Fin.rev j).val + 1 = (Fin.rev i).val + 2 then k else 0)
        = if j.val + 1 = i.val then k else 0 from if_congr (by omega) rfl rfl]
    ring
  funext i
  rw [Function.comp_apply]
  refine (sum_congr rfl fun j _ => ?_).trans
    (Equiv.sum_comp Fin.revPerm fun l => springMatrix N k (Fin.rev i) l * w l)
  conv_lhs => rw [← hs]
  rfl

/-- **Heat flows from hot to cold**: `J > 0` if `T_R < T_L`. -/
theorem current_pos (hN : 2 ≤ N) (hT : P.cold < P.hot) : 0 < (P.chain N).current C 1 := by
  refine lt_of_le_of_ne (current_nonneg h hN hT.le) fun h0 => ?_
  have h1 := P.hasFirstBath (N := N)
  have hM : ∀ i, 0 < (P.chain N).friction i → (P.chain N).temperature i ≤ P.hot :=
    fun i _ => (P.temperature_mem hT.le i).2
  -- if `J = 0`, then `⟨p₁²⟩ = T_L` and `T_L C_eq - C` has a kernel
  have hy : velVel C 1 1 = P.hot := by
    have := (current_eq_hot h hN).symm.trans h0.symm
    rcases mul_eq_zero.1 this with h2 | h2
    · exact absurd h2 P.friction_pos.ne'
    · linarith
  set n := P.hot • equilibriumMoments N P.stiffness - C with hn
  have hpsd : n.PosSemidef := h.posSemidef_sub_of_le h1 hM
  set d : Fin N → ℝ := fun i => 2 * (P.chain N).friction i
      * (P.hot - (P.chain N).temperature i) + 4 * P.rate * (P.hot - C (.inr i) (.inr i)) with hd
  have heq : (P.chain N).momentMatrix * n + n * (P.chain N).momentMatrixᵀ
      + diagonal (Sum.elim 0 d) = 0 := h.balance_sub_equilibrium P.hot
  have hY : ∀ i : Fin N, 0 ≤ 4 * P.rate * (P.hot - C (.inr i) (.inr i)) := by
    intro i
    refine mul_nonneg (mul_nonneg (by norm_num) P.rate_nonneg) (sub_nonneg.2 ?_)
    rw [← velVel_val C]
    exact (h.velVel_self_mem_Icc h1 (fun i _ => (P.temperature_mem hT.le i).1) hM
      (by omega) (by omega)).2
  have hd0 : ∀ i, 0 ≤ d i := fun i =>
    add_nonneg (mul_nonneg (mul_nonneg zero_le_two ((P.chain N).friction_nonneg i))
      (sub_nonneg.2 (P.temperature_mem hT.le i).2)) (hY i)
  have hD : (diagonal (Sum.elim (0 : Fin N → ℝ) d)).PosSemidef :=
    posSemidef_diagonal_iff.2 fun a => by
      rcases a with i | i
      · exact le_rfl
      · exact hd0 i
  -- the kernel, read from the other end
  set V : Set ((Fin N → ℝ) × (Fin N → ℝ)) :=
    {v | n *ᵥ Sum.elim (v.1 ∘ Fin.rev) (v.2 ∘ Fin.rev) = 0} with hV
  set c : Fin N → ℝ := fun i => (P.chain N).friction i + 2 * P.rate with hc
  have hcrev : c ∘ Fin.rev = c := by
    funext i
    have hi := Fin.val_rev i
    exact congrArg (· + 2 * P.rate) (if_congr (by omega) rfl rfl)
  have hinv : ∀ v ∈ V, (-(springMatrix N P.stiffness *ᵥ v.2), v.1 - c * v.2) ∈ V := by
    intro v hv
    have h2 := (mulVec_eq_zero_of_lyapunov hpsd hD heq hv).2
    rw [Chain.momentMatrix_transpose_mulVec] at h2
    have e1 : (-(springMatrix N P.stiffness *ᵥ v.2)) ∘ Fin.rev
        = -(springMatrix N P.stiffness *ᵥ (v.2 ∘ Fin.rev)) := by
      rw [springMatrix_mulVec_rev]
      rfl
    have e2 : (v.1 - c * v.2) ∘ Fin.rev = v.1 ∘ Fin.rev - c * (v.2 ∘ Fin.rev) := by
      conv_rhs => rw [← hcrev]
      rfl
    rw [hV, Set.mem_ofPred_eq, e1, e2]
    exact h2
  have hfirst : ∀ v ∈ V, wall v.2 1 = 0 := by
    intro v hv
    have h2 := (mulVec_eq_zero_of_lyapunov hpsd hD heq hv).1
    set j : Fin N := ⟨N - 1, by omega⟩ with hj
    have h3 := congrFun h2 (.inr j)
    have hjr : Fin.rev j = ⟨0, by omega⟩ := Fin.ext (by rw [Fin.val_rev]; simp [hj]; omega)
    rw [mulVec_diagonal, Sum.elim_inr, Sum.elim_inr, Pi.zero_apply, Function.comp_apply,
      hjr] at h3
    have h4 : 0 < d j := by
      have hf : (P.chain N).friction j = P.friction :=
        ite_eq_left (Or.inr (show N - 1 + 1 = N by omega))
      have ht : (P.chain N).temperature j = P.cold := ite_eq_right (show ¬N - 1 = 0 by omega)
      refine add_pos_of_pos_of_nonneg ?_ (hY j)
      rw [hf, ht]
      exact mul_pos (mul_pos zero_lt_two P.friction_pos) (sub_pos.2 hT)
    rw [wall, dite_eq_left ⟨le_rfl, by omega⟩]
    exact (mul_eq_zero.1 h3).resolve_left h4.ne'
  set i0 : Fin N := ⟨0, by omega⟩ with hi0
  have hmem : (0, Pi.single (Fin.rev i0) 1) ∈ V := by
    have hE : equilibriumMoments N P.stiffness (.inr i0) (.inr i0) = 1 := by
      simp [equilibriumMoments]
    have hC0 : C (.inr i0) (.inr i0) = P.hot := by
      rw [← velVel_val C]
      exact hy
    have hq : Pi.single (.inr i0) 1 ⬝ᵥ (n *ᵥ Pi.single (.inr i0) 1) = 0 := by
      rw [mulVec_single_one, single_one_dotProduct, col_apply, hn, Matrix.sub_apply,
        Matrix.smul_apply, hE, smul_eq_mul, mul_one, hC0, sub_self]
    have h2 : n *ᵥ (Pi.single (.inr i0) 1 : PhaseSpace N) = 0 :=
      hpsd.dotProduct_mulVec_zero_iff.1 (by rwa [star_trivial])
    have e : Sum.elim ((0 : Fin N → ℝ) ∘ Fin.rev) (Pi.single (Fin.rev i0) 1 ∘ Fin.rev)
        = Pi.single (.inr i0) 1 := by
      ext (l | l)
      · simp
      · simp [Pi.single_apply, Fin.rev_inj]
    rw [hV, Set.mem_ofPred_eq, e]
    exact h2
  have := eq_zero_of_forall_wall_one_eq_zero P.stiffness_pos.ne' c V hinv hfirst _ hmem
  have h6 := congrFun (Prod.ext_iff.1 this).2 (Fin.rev i0)
  simp at h6

/-- **The flux falls linearly**: `𝓕ₓ = 𝓕₀ - (γ + 2λ + 4λ (x - 1)) J / k` for the inner bonds. -/
theorem flux_eq {x : ℕ} (hx : 1 ≤ x) (hxN : x < N) :
    P.flux C x = P.stiffness * bondBond C 0 0
      - (P.friction + 2 * P.rate + 4 * P.rate * ((x : ℝ) - 1)) * (P.chain N).current C 1
        / P.stiffness := by
  have hk : (P.chain N).stiffness = P.stiffness := rfl
  have hr : (P.chain N).rate = P.rate := rfl
  have h0 : (P.chain N).current C 0 = 0 := by
    rw [Chain.IsStationaryMoments.current_zero, h.posVel_self, mul_zero, neg_zero]
  induction x, hx using Nat.le_induction with
  | base =>
    have h1 := h.flux_sub_flux (x := 1) le_rfl (by omega)
    have hv : velVel C 0 1 = 0 := by rw [velVel, velObs_eq_zero (by omega), corr_zero_left]
    rw [hk, hr, P.wall_friction le_rfl (by omega), ite_eq_left (Or.inl rfl), Nat.sub_self, h0, hv,
      add_zero, add_zero] at h1
    rw [flux, Nat.cast_one, sub_self, mul_zero, add_zero]
    linear_combination h1
  | succ x hx ih =>
    have h1 := h.flux_sub_flux (x := x + 1) (by omega) hxN.le
    rw [hk, hr, P.wall_friction (by omega) hxN.le, ite_eq_right (by omega), Nat.add_sub_cancel,
      current_eq h (i := x + 1) (by omega) hxN, current_eq h hx (by omega), zero_add] at h1
    have h2 := ih (by omega)
    rw [flux] at h2 ⊢
    push_cast
    linear_combination h1 + h2

/-- **The current and the two end bonds**: `(4λ (N-1) + 2γ) J = k² (⟨r₀²⟩ - ⟨r_N²⟩)`. -/
theorem current_mul (hN : 2 ≤ N) :
    (4 * P.rate * ((N : ℝ) - 1) + 2 * P.friction) * (P.chain N).current C 1
      = P.stiffness ^ 2 * (bondBond C 0 0 - bondBond C N N) := by
  have h1 := h.flux_sub_flux (x := N) (by omega) le_rfl
  have h2 := flux_eq h (x := N - 1) (by omega) (by omega)
  have hk : (P.chain N).stiffness = P.stiffness := rfl
  have hr : (P.chain N).rate = P.rate := rfl
  have h0 : (P.chain N).current C N = 0 := by
    rw [Chain.IsStationaryMoments.current_last]
    have : posVel C N (N + 1) = 0 := by
      rw [posVel, velObs_eq_zero (by omega), corr_zero_right]
    rw [this, mul_zero]
  have hv : velVel C N (N + 1) = 0 := by
    rw [velVel, velObs_eq_zero (a := N + 1) (by omega), corr_zero_right]
  have h3 : N - 1 + 1 = N := by omega
  rw [hk, hr, P.wall_friction (by omega) le_rfl, ite_eq_left (Or.inr rfl), h0, hv,
    current_eq h (i := N - 1) (by omega) (by omega), add_zero, zero_add] at h1
  rw [flux, h3, Nat.cast_sub (by omega), Nat.cast_one] at h2
  rw [h2] at h1
  have hk0 := P.stiffness_pos.ne'
  field_simp at h1
  linear_combination h1

/-- **The current is at most of order `1/N`** if `λ > 0`:
`J ≤ k (T_L - T_R) (1 - 1/(N+1)) / (4λ (N-1) + 2γ)`. -/
theorem current_le (hN : 2 ≤ N) (hT : P.cold ≤ P.hot) :
    (P.chain N).current C 1 ≤ P.stiffness * (P.hot - P.cold) * (1 - 1 / ((N : ℝ) + 1))
      / (4 * P.rate * ((N : ℝ) - 1) + 2 * P.friction) := by
  have h1 := P.hasFirstBath (N := N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpos : 0 < 4 * P.rate * ((N : ℝ) - 1) + 2 * P.friction :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by norm_num) P.rate_nonneg)
      (sub_nonneg.2 hN1)) (mul_pos zero_lt_two P.friction_pos)
  have hk : (P.chain N).stiffness = P.stiffness := rfl
  have hL := h.stiffness_mul_bondBond_le h1 (M := P.hot)
    (fun i _ => (P.temperature_mem hT i).2) (x := 0) (Nat.zero_le _)
  have hR := h.le_stiffness_mul_bondBond h1 (m := P.cold)
    (fun i _ => (P.temperature_mem hT i).1) (x := N) le_rfl
  rw [hk] at hL hR
  rw [le_div_iff₀ hpos, mul_comm, current_mul h hN, sq, mul_assoc P.stiffness P.stiffness,
    mul_assoc P.stiffness (P.hot - P.cold)]
  refine mul_le_mul_of_nonneg_left ?_ P.stiffness_pos.le
  rw [mul_sub, sub_mul]
  exact sub_le_sub hL hR

end BathsAtEnds

end PhysicsMath.StatisticalMechanics.HeatConduction
