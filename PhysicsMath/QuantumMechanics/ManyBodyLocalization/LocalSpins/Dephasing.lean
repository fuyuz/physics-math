module

public import PhysicsMath.QuantumMechanics.ManyBodyLocalization.LocalSpins.EntanglementBound

/-!
# Dephasing and the spin echo

Conserved local spins with fields and couplings of pairs,
`H = ∑_i h_i σᶻ_i + ∑_{i<j} J_{ij} σᶻ_i σᶻ_j`, all spins initially along `x`. The transverse
spin decays,

`|⟨σ⁺_i(t)⟩| = ½ ∏_{j ≠ i} |cos (2 J_{ij} t)|`,

because the precession of the spin `i` depends on the configuration of the others; without
interactions it keeps its size `½`. The phase is not lost: a rotation by `π` of the spin `i` alone
at the time `t` restores `⟨σ⁺_i⟩ = ½` at the time `2t`, for all couplings `J_Z`.

## Physical assumptions
As in `Basic.lean`: no new postulate, `ħ = 1`. The pulse is the application of the unitary
operator `σˣ_i` at one instant (an idealization of a short strong field).

## Not covered
Pulses of finite duration; the echo in systems whose conserved spins are dressed (`U σ U*`), where
a pulse on a physical spin is not a rotation of one conserved spin.

## Main definitions
- `pairCouplings h V`: the couplings of fields `h` and pair interactions `V`
- `xState N`: all spins along `x`
- `sigmaPlus i`: `σ⁺` of the site `i`

## Main results
- `inner_sigmaPlus_pairCouplings`, `norm_inner_sigmaPlus_pairCouplings`: the decay
- `norm_inner_sigmaPlus_of_no_interaction`: without interactions there is no decay
- `inner_sigmaPlus_echo`: the echo

## References
- D. A. Huse, R. Nandkishore, V. Oganesyan, Phys. Rev. B **90**, 174202 (2014)
- M. Serbyn, Z. Papić, D. A. Abanin, Phys. Rev. Lett. **110**, 260601 (2013)
-/

@[expose] public section

open Matrix Finset Real
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate

namespace PhysicsMath.QuantumMechanics.ManyBodyLocalization

open Foundations ManyBody ManyBody.Examples Mathematics

variable {N : ℕ}

/-- The couplings of fields `h_i` on single spins and interactions `V_{ij}` of pairs: the
Hamiltonian is `∑_i h_i σᶻ_i + ½ ∑_{i ≠ j} V_{ij} σᶻ_i σᶻ_j`. -/
noncomputable def pairCouplings (h : Site N → ℝ) (V : Site N → Site N → ℝ)
    (Z : Finset (Site N)) : ℝ :=
  (∑ i, if Z = {i} then h i else 0) + (∑ i, ∑ j, if i ≠ j ∧ Z = {i, j} then V i j else 0) / 2

/-- The energy of a configuration with fields and pair interactions. -/
theorem energy_pairCouplings (h : Site N → ℝ) (V : Site N → Site N → ℝ)
    (σ : Config (Spins N)) :
    energy (pairCouplings h V) σ = ∑ i, h i * spinSign (σ i)
      + (∑ i, ∑ j, (if i = j then 0 else V i j) * (spinSign (σ i) * spinSign (σ j))) / 2 := by
  have h1 : ∑ Z, (∑ i, if Z = {i} then h i else 0) * zValue Z σ
      = ∑ i, h i * spinSign (σ i) := by
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_eq' univ, ite_eq_left (mem_univ _), zValue, prod_singleton]
  have h2 : ∑ Z, (∑ i, ∑ j, if i ≠ j ∧ Z = {i, j} then V i j else 0) * zValue Z σ
      = ∑ i, ∑ j, (if i = j then 0 else V i j) * (spinSign (σ i) * spinSign (σ j)) := by
    simp only [sum_mul, ite_mul, zero_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · simp [hij]
    · simp only [ne_eq, hij, not_false_eq_true, true_and, ite_false]
      rw [sum_ite_eq' univ, ite_eq_left (mem_univ _), zValue, prod_pair hij]
  rw [energy, ← h1, ← h2, sum_div, ← sum_add_distrib]
  exact sum_congr rfl fun Z _ => by rw [pairCouplings]; ring

/-- The state of a spin along `x`. -/
noncomputable def xSpin : Fin 2 → ℂ := fun _ => ((√2)⁻¹ : ℝ)

theorem sum_norm_sq_xSpin : ∑ q, ‖xSpin q‖ ^ 2 = 1 := by
  simp only [xSpin, Complex.norm_real, norm_inv, Real.norm_of_nonneg (sqrt_nonneg _), inv_pow,
    sq_sqrt zero_le_two, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  norm_num

/-- All spins along `x`. -/
noncomputable def xState (N : ℕ) : State (EuclideanSpace ℂ (Config (Spins N))) :=
  productState (fun _ => xSpin) fun _ => sum_norm_sq_xSpin

/-- All configurations have the same amplitude. -/
theorem xState_apply (σ : Config (Spins N)) :
    (xState N).vec σ = (((√2)⁻¹ : ℝ) : ℂ) ^ N := by
  have h : Fintype.card (Site N) = N := by simp
  change (∏ _i : Site N, (((√2)⁻¹ : ℝ) : ℂ)) = _
  rw [prod_const, card_univ, h]

theorem conj_xState_mul_xState (σ τ : Config (Spins N)) :
    conj ((xState N).vec σ) * (xState N).vec τ = (2⁻¹ : ℂ) ^ N := by
  rw [xState_apply, xState_apply, map_pow, Complex.conj_ofReal, ← mul_pow, ← Complex.ofReal_mul,
    ← mul_inv, mul_self_sqrt zero_le_two]
  norm_num

/-- `σ⁺` of the site `i`: it raises a spin that points down. -/
noncomputable def sigmaPlus (i : Site N) : Op (Spins N) := onSite i !![0, 1; 0, 0]

/-- `⟨v| σ⁺_i |v⟩` is the sum over the configurations with the spin `i` up. -/
theorem inner_sigmaPlus (i : Site N) (v : EuclideanSpace ℂ (Config (Spins N))) :
    ⟪v, toEuclideanCLM (𝕜 := ℂ) (sigmaPlus i) v⟫_ℂ
      = ∑ σ : Config (Spins N),
          if σ i = 0 then conj (v σ) * v (Function.update σ i 1) else 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  change ∑ σ, conj (v σ) * (sigmaPlus i *ᵥ ⇑v) σ = _
  refine sum_congr rfl fun σ _ => ?_
  rw [sigmaPlus, onSite_mulVec_apply, Fin.sum_univ_two]
  split_ifs with h
  · simp [h]
  · have h1 : σ i = 1 := Fin.eq_one_of_ne_zero _ h
    simp [h1]

/-- The evolution of the transverse spin under any couplings: a sum of oscillations with the
differences of the energies. -/
theorem inner_sigmaPlus_evolution (J : Finset (Site N) → ℝ) (i : Site N)
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1 (toObservable (localSpins J).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) (t : ℝ) :
    ⟪ψ t, toEuclideanCLM (𝕜 := ℂ) (sigmaPlus i) (ψ t)⟫_ℂ
      = (2⁻¹ : ℂ) ^ N * ∑ σ : Config (Spins N), if σ i = 0
          then oscillation (energy J σ - energy J (Function.update σ i 1)) t else 0 := by
  rw [inner_sigmaPlus, mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [mul_ite, mul_zero]
  refine ite_congr rfl (fun _ => ?_) fun _ => rfl
  rw [apply_evolution J h t σ, apply_evolution J h t (Function.update σ i 1), h0, map_mul, conj_oscillation,
    mul_mul_mul_comm, conj_xState_mul_xState, oscillation_mul_oscillation, mul_comm]
  congr 1
  rw [oscillation, oscillation]
  congr 2
  push_cast
  ring

/-- **Dephasing**: with fields and pair couplings the transverse spin is
`⟨σ⁺_i(t)⟩ = ½ e^{2 i h_i t} ∏_{j ≠ i} cos (2 V_{ij} t)`. -/
theorem inner_sigmaPlus_pairCouplings (f : Site N → ℝ) {V : Site N → Site N → ℝ}
    (hV : ∀ i j, V i j = V j i) (i : Site N)
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) (t : ℝ) :
    ⟪ψ t, toEuclideanCLM (𝕜 := ℂ) (sigmaPlus i) (ψ t)⟫_ℂ
      = 2⁻¹ * oscillation (2 * f i) t
          * ∏ j ∈ univ.erase i, (cos (2 * V i j * t) : ℂ) := by
  set g : Site N → Fin 2 → ℂ := fun j q =>
    if j = i then (if q = 0 then 1 else 0) else oscillation (2 * V i j * spinSign q) t with hg
  have hdiff : ∀ σ : Config (Spins N), σ i = 0 →
      energy (pairCouplings f V) σ - energy (pairCouplings f V) (Function.update σ i 1)
        = 2 * f i + ∑ j ∈ univ.erase i, 2 * V i j * spinSign (σ j) := by
    intro σ hσ
    set s : Site N → ℝ := fun j => spinSign (σ j) with hs
    set d : Site N → ℝ := fun j => if j = i then 2 else 0 with hd
    have hs' : ∀ j, spinSign (Function.update σ i 1 j) = s j - d j := by
      intro j
      by_cases hj : j = i
      · subst hj
        simp [hs, hd, hσ]
        norm_num
      · simp [hs, hd, hj]
    set W : Site N → Site N → ℝ := fun a b => if a = b then 0 else V a b with hW
    have hWs : ∀ a b, W a b = W b a := fun a b => by
      simp only [hW, eq_comm, hV a b]
    have hWi : W i i = 0 := ite_eq_left rfl
    have h1 : ∑ a, ∑ b, W a b * (s a * s b) - ∑ a, ∑ b, W a b * ((s a - d a) * (s b - d b))
        = 4 * ∑ b, W i b * s b := by
      have e : ∀ a b, W a b * (s a * s b) - W a b * ((s a - d a) * (s b - d b))
          = d a * (W a b * s b) + d b * (W b a * s a) - W a b * (d a * d b) := fun a b => by
        rw [hWs b a]
        ring
      simp only [← sum_sub_distrib, e]
      simp only [sum_sub_distrib, sum_add_distrib]
      rw [sum_comm (f := fun a b => d b * (W b a * s a))]
      simp only [hd, ite_mul, mul_ite, zero_mul, mul_zero, sum_ite_irrel, sum_const_zero,
        sum_ite_eq', mem_univ, ite_true, ← mul_sum, hWi]
      ring
    have h2 : ∑ a, f a * s a - ∑ a, f a * (s a - d a) = 2 * f i := by
      simp only [← sum_sub_distrib, mul_sub, sub_sub_cancel, hd, mul_ite, mul_zero,
        sum_ite_eq', mem_univ, ite_true]
      ring
    have h3 : ∑ j ∈ univ.erase i, 2 * V i j * s j = 2 * ∑ b, W i b * s b := by
      rw [← sum_erase univ (a := i) (f := fun b => W i b * s b) (by rw [hWi, zero_mul]), mul_sum]
      refine sum_congr rfl fun j hj => ?_
      simp only [hW, ite_eq_right (ne_of_mem_erase hj).symm]
      ring
    rw [energy_pairCouplings, energy_pairCouplings]
    simp only [hs']
    rw [h3]
    linear_combination h2 + h1 / 2
  have hterm : ∀ σ : Config (Spins N),
      (if σ i = 0 then oscillation (energy (pairCouplings f V) σ
          - energy (pairCouplings f V) (Function.update σ i 1)) t else 0)
        = oscillation (2 * f i) t * ∏ j, g j (σ j) := by
    intro σ
    rw [← mul_prod_erase univ _ (mem_univ i)]
    simp only [hg, ite_true]
    split_ifs with hσ
    · rw [hdiff σ hσ, one_mul]
      have hsum : ∀ (S : Finset (Site N)) (a : Site N → ℝ),
          oscillation (∑ j ∈ S, a j) t = ∏ j ∈ S, oscillation (a j) t := by
        intro S a
        induction S using Finset.induction_on with
        | empty => simp [oscillation_zero_left]
        | insert x S hx ih =>
          rw [sum_insert hx, prod_insert hx, ← ih, oscillation_mul_oscillation]
      rw [← oscillation_mul_oscillation, hsum]
      exact congrArg _ (prod_congr rfl fun j hj => (ite_eq_right (ne_of_mem_erase hj)).symm)
    · rw [zero_mul, mul_zero]
  have hg' : ∀ j, j ≠ i → ∑ q, g j q = 2 * (cos (2 * V i j * t) : ℂ) := by
    intro j hj
    simp only [hg, ite_eq_right hj, Fin.sum_univ_two, spinSign_zero, spinSign_one, oscillation]
    rw [Complex.ofReal_cos, Complex.two_cos]
    congr 1 <;> (congr 1; push_cast; ring)
  have hcard : (univ.erase i).card + 1 = N := by
    rw [card_erase_add_one (mem_univ i), card_univ]
    simp
  rw [inner_sigmaPlus_evolution _ i h h0]
  simp only [hterm, ← mul_sum]
  rw [← Fintype.prod_sum, ← mul_prod_erase univ _ (mem_univ i)]
  have hgi : ∑ q, g i q = 1 := by simp [hg]
  rw [hgi, one_mul, prod_congr rfl fun j hj => hg' j (ne_of_mem_erase hj), prod_mul_distrib,
    prod_const]
  have e : (2⁻¹ : ℂ) ^ N = 2⁻¹ ^ (univ.erase i).card * 2⁻¹ := by
    rw [← pow_succ, hcard]
  have h2 : (2⁻¹ : ℂ) ^ (univ.erase i).card * 2 ^ (univ.erase i).card = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
  rw [e]
  linear_combination (2⁻¹ * oscillation (2 * f i) t
    * ∏ j ∈ univ.erase i, (cos (2 * V i j * t) : ℂ)) * h2

/-- The size of the transverse spin: `|⟨σ⁺_i(t)⟩| = ½ ∏_{j ≠ i} |cos (2 V_{ij} t)|`. -/
theorem norm_inner_sigmaPlus_pairCouplings (f : Site N → ℝ) {V : Site N → Site N → ℝ}
    (hV : ∀ i j, V i j = V j i) (i : Site N)
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f V)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) (t : ℝ) :
    ‖⟪ψ t, toEuclideanCLM (𝕜 := ℂ) (sigmaPlus i) (ψ t)⟫_ℂ‖
      = 2⁻¹ * ∏ j ∈ univ.erase i, |cos (2 * V i j * t)| := by
  rw [inner_sigmaPlus_pairCouplings f hV i h h0, norm_mul, norm_mul, norm_oscillation, mul_one,
    norm_prod]
  simp only [norm_inv, RCLike.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]

/-- Without interactions the transverse spin keeps its size. -/
theorem norm_inner_sigmaPlus_of_no_interaction (f : Site N → ℝ) (i : Site N)
    {ψ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (h : IsSchrodingerEvolution 1
      (toObservable (localSpins (pairCouplings f 0)).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) (t : ℝ) :
    ‖⟪ψ t, toEuclideanCLM (𝕜 := ℂ) (sigmaPlus i) (ψ t)⟫_ℂ‖ = 2⁻¹ := by
  rw [norm_inner_sigmaPlus_pairCouplings (V := 0) f (fun _ _ => rfl) i h h0]
  simp

/-- **The spin echo**: evolve the spins along `x` for the time `t`, rotate the spin `i` alone by
`π` (apply `σˣ_i`), and evolve for the time `t` again. Then `⟨σ⁺_i⟩ = ½`, the value that it had
at the beginning, whatever the couplings: the phase was not lost. -/
theorem inner_sigmaPlus_echo (J : Finset (Site N) → ℝ) (i : Site N)
    {ψ χ : ℝ → EuclideanSpace ℂ (Config (Spins N))}
    (hψ : IsSchrodingerEvolution 1 (toObservable (localSpins J).hamiltonian) ψ)
    (h0 : ψ 0 = (xState N).vec) (t : ℝ)
    (hχ : IsSchrodingerEvolution 1 (toObservable (localSpins J).hamiltonian) χ)
    (hpulse : χ 0 = toEuclideanCLM (𝕜 := ℂ) (sigmaX i) (ψ t)) :
    ⟪χ t, toEuclideanCLM (𝕜 := ℂ) (sigmaPlus i) (χ t)⟫_ℂ = 2⁻¹ := by
  set flip : Config (Spins N) → Config (Spins N) := fun σ =>
    Function.update σ i (Equiv.swap 0 1 (σ i)) with hflip
  have hX : ∀ (v : EuclideanSpace ℂ (Config (Spins N))) σ,
      (toEuclideanCLM (𝕜 := ℂ) (sigmaX i) v) σ = v (flip σ) := by
    intro v σ
    change (sigmaX i *ᵥ ⇑v) σ = _
    rw [sigmaX, onSite_mulVec_apply, Fin.sum_univ_two]
    simp only [hflip]
    generalize hq : σ i = q
    fin_cases q <;> simp
  have hamp : ∀ σ, χ t σ = oscillation (energy J σ + energy J (flip σ)) (-t)
      * (xState N).vec (flip σ) := by
    intro σ
    rw [apply_evolution J hχ, hpulse, hX, apply_evolution J hψ, h0, ← mul_assoc]
    congr 1
    rw [oscillation, oscillation, oscillation, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hterm : ∀ σ : Config (Spins N), σ i = 0 →
      conj (χ t σ) * χ t (Function.update σ i 1) = (2⁻¹ : ℂ) ^ N := by
    intro σ hσ
    have h1 : flip σ = Function.update σ i 1 := by simp [hflip, hσ]
    have h2 : flip (Function.update σ i 1) = σ := by
      simp [hflip, ← hσ]
    have hphase : conj (oscillation (energy J σ + energy J (Function.update σ i 1)) (-t))
        * oscillation (energy J (Function.update σ i 1) + energy J σ) (-t) = 1 := by
      rw [add_comm (energy J (Function.update σ i 1)), Complex.conj_mul', norm_oscillation,
        Complex.ofReal_one, one_pow]
    rw [hamp, hamp, h1, h2, map_mul, mul_mul_mul_comm, hphase, one_mul, conj_xState_mul_xState]
  have hcount : ∑ σ : Config (Spins N), (if σ i = 0 then (2⁻¹ : ℂ) ^ N else 0) = 2⁻¹ := by
    have h1 : ∑ σ : Config (Spins N), (if σ i = 0 then (2⁻¹ : ℂ) ^ N else 0)
        = ∑ σ : Config (Spins N), ∏ j, (if j = i then (if σ j = 0 then 2⁻¹ else 0) else 2⁻¹) := by
      refine sum_congr rfl fun σ _ => ?_
      rw [← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl,
        prod_congr rfl fun j hj => ite_eq_right (ne_of_mem_erase hj), prod_const]
      split_ifs
      · rw [← pow_succ', card_erase_add_one (mem_univ i), card_univ]
        simp
      · rw [zero_mul]
    rw [h1, ← Fintype.prod_sum (fun j q => if j = i then (if q = 0 then (2⁻¹ : ℂ) else 0)
      else 2⁻¹), ← mul_prod_erase univ _ (mem_univ i)]
    rw [prod_eq_one fun j hj => by simp [ne_of_mem_erase hj]]
    simp
  rw [inner_sigmaPlus, ← hcount]
  exact sum_congr rfl fun σ _ => ite_congr rfl (hterm σ) fun _ => rfl

end PhysicsMath.QuantumMechanics.ManyBodyLocalization
