module

public import PhysicsMath.CondensedMatter.QuantumPhaseTransitions.FiniteSpeed.Modes
public import PhysicsMath.Mathematics.LinearODE

/-!
# The defects after a ramp through the phase transition of the Ising ring

The ring of `N` spins with the coupling `J > 0` and the field `h(t) = -J t / τ`. At a time `t₀`
all spins point in the direction of `x`, the direction of the field for `t₀ < 0`. The density of
the spins that have not turned around at the time `t` is exactly the mean over the momenta
`q = (2k+1)π/N` of the squared amplitudes of the Landau–Zener problems of `Modes.lean`, and for
`t₀ → -∞`, `t → +∞` it is `N⁻¹ ∑_q e^(-2πJτ sin² q / ħ)`. For `t₀ → -∞` the initial state is the
ground state.

## Physical assumptions
The Schrödinger equation `iħ ψ' = H(t) ψ` with the Hamiltonian `chainHamiltonian` of the ring with
a field that depends on time, an input, and the Born rule for `⟨σˣ_j⟩`.

## Main definitions
- `IsChainFlight ħ J h ψ`: the Schrödinger equation of the ring
- `allAlongX N`: the state with all spins in the direction of `x`
- `transverseMagnetization ψ j`: `⟨σˣ_j⟩`
- `unturnedDensity ψ`: `N⁻¹ ∑_j (1 + ⟨σˣ_j⟩) / 2`

## Main results
- `unturnedDensity_eq`: **the exact density at every time**
- `tendsto_unturnedDensity`: **the density of defects** `N⁻¹ ∑_q p_q`
- `exists_isChainFlight`: the solutions exist

## Not covered
Momenta of the odd sector (the initial state is even), correlations of the spins after the ramp,
other ramps than the linear one.

## References
- J. Dziarmaga, *Dynamics of a Quantum Phase Transition: Exact Solution of the Quantum Ising
  Model*, Phys. Rev. Lett. 95, 245701 (2005)
- W. H. Zurek, U. Dorner, P. Zoller, *Dynamics of a Quantum Phase Transition*, Phys. Rev. Lett.
  95, 105701 (2005)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.QuantumPhaseTransitions

open Matrix Finset Complex Filter PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.StatisticalMechanics.IsingModel
open PhysicsMath.QuantumMechanics.LandauZener
open scoped ComplexConjugate Topology

variable {N : ℕ} [NeZero N] {ħ J τ : ℝ} {h : ℝ → ℝ}

/-- The Schrödinger equation of the ring with the field `h t`, in the basis in which the `σᶻ_j`
are diagonal. -/
def IsChainFlight (ħ J : ℝ) (h : ℝ → ℝ) (ψ : ℝ → Finset (Fin N) → ℂ) : Prop :=
  ∀ t T, HasDerivAt (fun t => ψ t T)
    (-(I / ħ) * ((chainHamiltonian (fun _ => J) (fun _ => h t)).map Complex.ofRealHom *ᵥ ψ t) T) t

/-- The state with all spins in the direction of `x`: every configuration of `σᶻ` has the same
amplitude. -/
noncomputable def allAlongX (N : ℕ) : Finset (Fin N) → ℂ := fun _ => ((√(2 ^ N))⁻¹ : ℝ)

/-- The expectation value `⟨σˣ_j⟩` in the state `ψ`; `σˣ_j` reverses the spin `j`. -/
noncomputable def transverseMagnetization (ψ : Finset (Fin N) → ℂ) (j : Fin N) : ℝ :=
  (∑ T, conj (ψ T) * ψ (flipSite j T)).re / ∑ T, ‖ψ T‖ ^ 2

/-- The density of the spins that point in the direction of `x`, `N⁻¹ ∑_j (1 + ⟨σˣ_j⟩) / 2`:
the spins that have not turned around with the field. -/
noncomputable def unturnedDensity (ψ : Finset (Fin N) → ℂ) : ℝ :=
  (∑ j, (1 + transverseMagnetization ψ j) / 2) / N

private theorem isHermitian_chain (J h₀ : ℝ) :
    ((chainHamiltonian (N := N) (fun _ => J) (fun _ => h₀)).map Complex.ofRealHom).IsHermitian := by
  refine IsHermitian.ext fun T U => ?_
  rw [Matrix.map_apply, Matrix.map_apply,
    (isSymm_chainHamiltonian (J := fun _ : Fin N => J) (h := fun _ => h₀)).apply T U]
  simp

private theorem IsChainFlight.inner_eq {ψ φ : ℝ → Finset (Fin N) → ℂ}
    (hψ : IsChainFlight ħ J h ψ) (hφ : IsChainFlight ħ J h φ) (t u : ℝ) :
    star (ψ t) ⬝ᵥ φ t = star (ψ u) ⬝ᵥ φ u := by
  have e : ∀ f : ℝ → Finset (Fin N) → ℂ, IsChainFlight ħ J h f → ∀ t T,
      HasDerivAt (fun t => f t T) (-(I * (ħ⁻¹ : ℝ))
        * ((chainHamiltonian (fun _ => J) (fun _ => h t)).map Complex.ofRealHom *ᵥ f t) T) t :=
    fun f hf t T => (hf t T).congr_deriv (by rw [ofReal_inv, ← div_eq_mul_inv])
  exact star_dotProduct_eq_of_hermitian_flow (fun t => isHermitian_chain J (h t)) _ (e ψ hψ)
    (e φ hφ) t u

/-- The sector that is even under the reversal of all spins is preserved. -/
private theorem IsChainFlight.compl {ψ : ℝ → Finset (Fin N) → ℂ} (hψ : IsChainFlight ħ J h ψ)
    {t₀ : ℝ} (h0 : ∀ T, ψ t₀ Tᶜ = ψ t₀ T) (t : ℝ) (T : Finset (Fin N)) : ψ t Tᶜ = ψ t T := by
  have hc : IsChainFlight ħ J h fun t T => ψ t Tᶜ := fun t T => by
    have hflip : ∀ j, (flipSite j T)ᶜ = flipSite j Tᶜ := fun j => by
      ext i
      simp only [mem_compl, mem_flipSite]
      split_ifs <;> simp
    have hbond : bondEnergy (fun _ : Fin N => J) Tᶜ = bondEnergy (fun _ => J) T := by
      simp only [bondEnergy, rowSpin_compl, neg_mul_neg]
    refine (hψ t Tᶜ).congr_deriv ?_
    rw [chainHamiltonian_map_mulVec, chainHamiltonian_map_mulVec, hbond]
    simp only [hflip]
  have hd : IsChainFlight ħ J h fun t T => ψ t Tᶜ - ψ t T := fun t T => by
    refine ((hc t T).sub (hψ t T)).congr_deriv ?_
    rw [← mul_sub, ← Pi.sub_apply, ← mulVec_sub]
    rfl
  have h1 := hd.inner_eq hd t t₀
  have h2 : (fun T => ψ t₀ Tᶜ - ψ t₀ T) = 0 := funext fun T => sub_eq_zero.2 (h0 T)
  rw [h2, dotProduct_zero] at h1
  open scoped ComplexOrder in
  have h3 := congrFun (dotProduct_star_self_eq_zero.1 h1) T
  exact sub_eq_zero.1 h3

/-- The state of the even sector in the basis of the fermions. -/
private noncomputable def fockState (ψ : Finset (Fin N) → ℂ) : Finset (Fin N) → ℂ :=
  (((√(2 ^ N))⁻¹ : ℝ) : ℂ) • (charMatrix N *ᵥ ψ)

private theorem sqrt_two_pow_inv (N : ℕ) :
    (((√(2 ^ N))⁻¹ : ℝ) : ℂ) * ((√(2 ^ N))⁻¹ : ℝ) * 2 ^ N = 1 := by
  have h : (0 : ℝ) < 2 ^ N := pow_pos two_pos N
  have e : (√(2 ^ N))⁻¹ * (√(2 ^ N))⁻¹ * (2 : ℝ) ^ N = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt h.le, inv_mul_cancel₀ h.ne']
  exact_mod_cast e

omit [NeZero N] in
private theorem fockState_dotProduct (f g : Finset (Fin N) → ℂ) :
    star (fockState f) ⬝ᵥ fockState g = star f ⬝ᵥ g := by
  rw [fockState, fockState, star_smul, smul_dotProduct, dotProduct_smul, star_mulVec,
    conjTranspose_charMatrix, ← dotProduct_mulVec, mulVec_mulVec, charMatrix_mul_self,
    smul_mulVec, one_mulVec, dotProduct_smul, star_def, conj_ofReal]
  simp only [smul_eq_mul]
  linear_combination (star f ⬝ᵥ g) * sqrt_two_pow_inv N

omit [NeZero N] in
private theorem fockState_allAlongX : fockState (allAlongX N) = Pi.single ∅ 1 := by
  have h1 : charMatrix N *ᵥ Pi.single ∅ 1 = fun _ => 1 := by
    funext S
    rw [mulVec_single_one, col_apply, charMatrix, of_apply, rowChar]
    simp [rowSpin]
  have h2 : charMatrix N *ᵥ (fun _ => (1 : ℂ)) = (2 ^ N : ℂ) • Pi.single ∅ 1 := by
    rw [← h1, mulVec_mulVec, charMatrix_mul_self, smul_mulVec, one_mulVec]
  have h3 : allAlongX N = (((√(2 ^ N))⁻¹ : ℝ) : ℂ) • fun _ => (1 : ℂ) := by
    funext T
    simp [allAlongX]
  rw [fockState, h3, mulVec_smul, h2, smul_smul, smul_smul, sqrt_two_pow_inv, one_smul]

private theorem isFockFlight_fockState {ψ : ℝ → Finset (Fin N) → ℂ} (hψ : IsChainFlight ħ J h ψ)
    (heven : ∀ t T, ψ t Tᶜ = ψ t T) : IsFockFlight ħ J h fun t => fockState (ψ t) := by
  intro t T
  have hd : HasDerivAt (fun t => (charMatrix N *ᵥ ψ t) T)
      ((charMatrix N *ᵥ ((-(I / ħ)) • ((chainHamiltonian (fun _ => J) (fun _ => h t)).map
        Complex.ofRealHom *ᵥ ψ t))) T) t := by
    simp only [mulVec, dotProduct]
    exact HasDerivAt.fun_sum fun U _ => (hψ t U).const_mul _
  have hF := fockHamiltonian_mulVec_charMatrix (J := fun _ : Fin N => J) (h := fun _ => h t) 1
    (g := ψ t) (fun T => by rw [heven, neg_one_sq, one_mul])
  refine (hd.const_mul (((√(2 ^ N))⁻¹ : ℝ) : ℂ)).congr_deriv ?_
  simp only [fockState, mulVec_smul, hF]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

omit [NeZero N] in
/-- `i b_j a_j` reverses the spin `j`. -/
private theorem pairTerm_fockState (j : Fin N) (ψ : Finset (Fin N) → ℂ) :
    pairTerm majorana (Equiv.sumComm (Fin N) (Fin N)) (fun _ => (1 : ℝ)) j *ᵥ fockState ψ
      = fockState fun T => ψ (flipSite j T) := by
  have h : pairTerm majorana (Equiv.sumComm (Fin N) (Fin N)) (fun _ => (1 : ℝ)) j
      *ᵥ (charMatrix N *ᵥ ψ) = charMatrix N *ᵥ fun T => ψ (flipSite j T) := by
    rw [pairTerm_bond_mulVec]
    funext S
    simp only [charMatrix_mulVec_apply, mul_sum]
    have hinv : Function.Involutive (flipSite j) := flipSite_flipSite j
    refine Fintype.sum_bijective (flipSite j) hinv.bijective _ _ fun T => ?_
    rw [flipSite_flipSite, rowChar_comm S (flipSite j T), rowChar_flipSite, rowChar_comm T S]
    push_cast
    ring
  rw [fockState, mulVec_smul, h, fockState]

/-! ### The correlation of two Majorana operators -/

omit [NeZero N] in
/-- A Majorana operator applied to the vacuum creates one particle. -/
private theorem majoranaLin_vacuum (w : Fin N ⊕ Fin N → ℂ) :
    majoranaLin majorana w *ᵥ Pi.single ∅ 1
      = ∑ l, (w (.inl l) + I * w (.inr l)) • Pi.single {l} 1 := by
  have hsign : ∀ l : Fin N, jwSign l ∅ = 1 := fun l => by simp [jwSign]
  have h1 : ∀ l : Fin N, majorana (.inl l) *ᵥ Pi.single ∅ 1 = Pi.single {l} 1 := fun l => by
    rw [majorana, add_mulVec, annihilate_mulVec_single, conjTranspose_annihilate_mulVec_single,
      ite_eq_right (notMem_empty l), ite_eq_right (notMem_empty l), zero_add, hsign, one_smul,
      insert_empty_eq]
  have h2 : ∀ l : Fin N, majorana (.inr l) *ᵥ Pi.single ∅ 1 = I • Pi.single {l} 1 := fun l => by
    rw [majorana, smul_mulVec, sub_mulVec, annihilate_mulVec_single,
      conjTranspose_annihilate_mulVec_single, ite_eq_right (notMem_empty l),
      ite_eq_right (notMem_empty l), sub_zero, hsign, one_smul, insert_empty_eq]
  simp only [majoranaLin, Fintype.sum_sum_type, add_mulVec, sum_mulVec, smul_mulVec, h1, h2,
    smul_smul, ← sum_add_distrib, add_smul, mul_comm I]

omit [NeZero N] in
private theorem vacuum_correlation (w w' : Fin N ⊕ Fin N → ℂ) :
    star (majoranaLin majorana w *ᵥ Pi.single ∅ 1)
        ⬝ᵥ (majoranaLin majorana w' *ᵥ Pi.single ∅ 1)
      = ∑ l, conj (w (.inl l) + I * w (.inr l)) * (w' (.inl l) + I * w' (.inr l)) := by
  rw [majoranaLin_vacuum, majoranaLin_vacuum, star_sum, sum_dotProduct]
  refine sum_congr rfl fun l _ => ?_
  have hs : star (Pi.single {l} 1 : Finset (Fin N) → ℂ) = Pi.single {l} 1 := by
    rw [← Pi.single_star, star_one]
  rw [star_smul, smul_dotProduct, hs, single_one_dotProduct, Finset.sum_apply,
    sum_eq_single l, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, smul_eq_mul, mul_one,
    star_def]
  · intro m _ hm
    rw [Pi.smul_apply, Pi.single_eq_of_ne (singleton_injective.ne hm.symm), smul_zero]
  · exact fun hl => (hl (mem_univ l)).elim

/-- Parseval's identity for the antiperiodic characters. -/
private theorem sum_conj_mul_antiperiodic (c d : Fin N → ℂ) :
    ∑ l : Fin N, conj (∑ k, c k * antiperiodicRoot N k ^ (l : ℕ))
        * (∑ k, d k * antiperiodicRoot N k ^ (l : ℕ))
      = N * ∑ k, conj (c k) * d k := by
  have h : ∀ l : Fin N, conj (∑ k, c k * antiperiodicRoot N k ^ (l : ℕ))
      * (∑ k, d k * antiperiodicRoot N k ^ (l : ℕ))
      = ∑ k, ∑ k', conj (c k) * d k' * (antiperiodicRoot N k' ^ (l : ℕ)
          * conj (antiperiodicRoot N k ^ (l : ℕ))) := fun l => by
    rw [map_sum, sum_mul_sum]
    refine sum_congr rfl fun k _ => sum_congr rfl fun k' _ => ?_
    rw [map_mul]
    ring
  simp only [h]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_antiperiodic_pow_mul_conj, mul_ite, mul_zero, sum_ite_eq',
    mem_univ, ite_true]
  ring

omit [NeZero N] in
private theorem IsModeFlight.sum (c : Fin N → ℂ) {w : Fin N → ℝ → Fin N ⊕ Fin N → ℂ}
    [NeZero N] (hw : ∀ k, IsModeFlight ħ J h (w k)) :
    IsModeFlight ħ J h fun t x => ∑ k, c k * w k t x := by
  intro t x
  refine (HasDerivAt.fun_sum fun k _ => (hw k t x).const_mul (c k)).congr_deriv ?_
  rcases x with l | l <;>
  · simp only [modeMap, Sum.elim_inl, Sum.elim_inr, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by ring

/-! ### The modes with given values at the time of observation -/

variable {q : ℝ} {b a : ℝ → ℂ}

theorem IsRampMode.norm_eq (hm : IsRampMode ħ J τ q b a) (hτ : τ ≠ 0) (t u : ℝ) :
    ‖b t‖ ^ 2 + ‖a t‖ ^ 2 = ‖b u‖ ^ 2 + ‖a u‖ ^ 2 := by
  have e := (hm.isLinearSweep hτ).norm_eq (t + τ * Real.cos q) (u + τ * Real.cos q)
  simpa only [add_sub_cancel_right] using e

/-- The solution `α (b, a) + β (-ā, b̄)`. -/
theorem IsRampMode.combine (hm : IsRampMode ħ J τ q b a) (α β : ℂ) :
    IsRampMode ħ J τ q (fun s => α * b s - β * conj (a s))
      (fun s => α * a s + β * conj (b s)) := by
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine (((hm.first t).const_mul α).sub ((hm.second t).star.const_mul β)).congr_deriv ?_
    simp only [star_def, map_mul, map_neg, map_sub, map_div₀, map_ofNat, conj_I, conj_ofReal]
    ring
  · refine (((hm.second t).const_mul α).add ((hm.first t).star.const_mul β)).congr_deriv ?_
    simp only [star_def, map_mul, map_neg, map_sub, map_div₀, map_ofNat, conj_I, conj_ofReal]
    ring

/-- **The exact correlation**: `⟨σˣ_j⟩` is the mean of `|b|² - |a|²` over the momenta. -/
private theorem transverseMagnetization_eq (hτ : τ ≠ 0) {ψ : ℝ → Finset (Fin N) → ℂ}
    (hψ : IsChainFlight ħ J (rampField J τ) ψ) {t₀ : ℝ} (h0 : ψ t₀ = allAlongX N)
    {b a : Fin N → ℝ → ℂ}
    (hm : ∀ k, IsRampMode ħ J τ (closingMomentum 1 N k) (b k) (a k))
    (hb : ∀ k, b k t₀ = 1) (ha : ∀ k, a k t₀ = 0) (t : ℝ) (j : Fin N) :
    transverseMagnetization (ψ t) j = (∑ k, (‖b k t‖ ^ 2 - ‖a k t‖ ^ 2)) / N := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have heven : ∀ t T, ψ t Tᶜ = ψ t T := fun t T =>
    hψ.compl (t₀ := t₀) (fun T => by rw [h0]; rfl) t T
  set Φ := fun t => fockState (ψ t) with hΦdef
  have hΦ : IsFockFlight ħ J (rampField J τ) Φ := isFockFlight_fockState hψ heven
  have hΦ0 : Φ t₀ = Pi.single ∅ 1 := by rw [hΦdef]; simp only [h0, fockState_allAlongX]
  have hnorm : star (ψ t) ⬝ᵥ ψ t = 1 := by
    rw [← fockState_dotProduct]
    change star (Φ t) ⬝ᵥ Φ t = 1
    rw [hΦ.inner_eq hΦ t t₀, hΦ0, ← Pi.single_star, star_one, single_one_dotProduct,
      Pi.single_eq_same]
  -- the modes whose operators are `a_j` and `b_j` at the time `t`
  set z := fun k : Fin N => antiperiodicRoot N k with hz
  have key : ∀ (p r : ℂ), ∃ w : ℝ → Fin N ⊕ Fin N → ℂ, IsModeFlight ħ J (rampField J τ) w
      ∧ (∀ l, w t (.inl l) = if l = j then (p + r) / 2 else 0)
      ∧ (∀ l, w t (.inr l) = if l = j then (p - r) / (2 * I) else 0)
      ∧ ∀ l, w t₀ (.inl l) + I * w t₀ (.inr l)
        = ∑ k, ((N : ℂ)⁻¹ * conj (z k ^ (j : ℕ))
            * (conj (b k t) * p + conj (a k t) * r)) * z k ^ (l : ℕ) := by
    intro p r
    set B : Fin N → ℝ → ℂ := fun k s => (conj (b k t) * p + conj (a k t) * r) * b k s
      - (-(a k t) * p + b k t * r) * conj (a k s) with hB
    set A : Fin N → ℝ → ℂ := fun k s => (conj (b k t) * p + conj (a k t) * r) * a k s
      + (-(a k t) * p + b k t * r) * conj (b k s) with hA
    have hmode : ∀ k, IsRampMode ħ J τ (closingMomentum 1 N k) (B k) (A k) := fun k =>
      (hm k).combine _ _
    have hunit : ∀ k, conj (b k t) * b k t + conj (a k t) * a k t = 1 := fun k => by
      have e := (hm k).norm_eq hτ t t₀
      rw [hb, ha, norm_one, norm_zero, one_pow, zero_pow two_ne_zero, add_zero] at e
      rw [conj_mul', conj_mul']
      exact_mod_cast e
    have hBt : ∀ k, B k t = p := fun k => by
      simp only [hB]
      linear_combination p * hunit k
    have hAt : ∀ k, A k t = r := fun k => by
      simp only [hA]
      linear_combination r * hunit k
    have hsum : ∀ (l : Fin N) (x : ℂ), ∑ k, (N : ℂ)⁻¹ * conj (z k ^ (j : ℕ))
        * (x * z k ^ (l : ℕ)) = if l = j then x else 0 := fun l x => by
      have e : ∀ k, (N : ℂ)⁻¹ * conj (z k ^ (j : ℕ)) * (x * z k ^ (l : ℕ))
          = (N : ℂ)⁻¹ * x * (z k ^ (l : ℕ) * conj (z k ^ (j : ℕ))) := fun k => by ring
      have o : ∑ k, z k ^ (l : ℕ) * conj (z k ^ (j : ℕ)) = if l = j then (N : ℂ) else 0 :=
        sum_antiperiodic_mul_conj_pow l j
      rw [sum_congr rfl fun k _ => e k, ← mul_sum, o]
      split_ifs with h
      · rw [mul_right_comm, inv_mul_cancel₀ hNC, one_mul]
      · rw [mul_zero]
    refine ⟨fun s x => ∑ k, ((N : ℂ)⁻¹ * conj (z k ^ (j : ℕ)))
      * momentumWave N k ((B k s + A k s) / 2) ((B k s - A k s) / (2 * I)) x,
      IsModeFlight.sum _ (fun k => (hmode k).isModeFlight k), fun l => ?_, fun l => ?_,
      fun l => ?_⟩
    · simp only [momentumWave, Sum.elim_inl, hBt, hAt]
      exact hsum l _
    · simp only [momentumWave, Sum.elim_inr, hBt, hAt]
      exact hsum l _
    · simp only [momentumWave, Sum.elim_inl, Sum.elim_inr, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      have e : (B k t₀ + A k t₀) / 2 + I * ((B k t₀ - A k t₀) / (2 * I)) = B k t₀ := by
        have h : I * ((B k t₀ - A k t₀) / (2 * I)) = (B k t₀ - A k t₀) / 2 := by
          field_simp
        rw [h]
        ring
      have e0 : B k t₀ = conj (b k t) * p + conj (a k t) * r := by
        simp only [hB, hb, ha, map_zero, mul_zero, sub_zero, mul_one]
      rw [← e0]
      linear_combination ((N : ℂ)⁻¹ * conj (z k ^ (j : ℕ)) * z k ^ (l : ℕ)) * e
  obtain ⟨wa, hwa, hal, har, ha0⟩ := key 1 1
  obtain ⟨wb, hwb, hbl, hbr, hb0⟩ := key I (-I)
  have hea : wa t = Pi.single (.inl j) 1 := by
    funext x
    rcases x with l | l
    · rw [hal, Pi.single_apply]
      simp only [Sum.inl.injEq, one_add_one_eq_two, div_self (two_ne_zero' ℂ)]
    · rw [har, Pi.single_eq_of_ne (by simp)]
      simp
  have heb : wb t = Pi.single (.inr j) 1 := by
    funext x
    rcases x with l | l
    · rw [hbl, Pi.single_eq_of_ne (by simp)]
      simp
    · rw [hbr, Pi.single_apply]
      have e : (I - -I) / (2 * I) = 1 := by
        rw [sub_neg_eq_add, ← two_mul, div_self (mul_ne_zero two_ne_zero I_ne_zero)]
      simp only [Sum.inr.injEq, e]
  have hsingle : ∀ x : Fin N ⊕ Fin N, majoranaLin majorana (Pi.single x 1) = majorana x :=
    fun x => by
      rw [majoranaLin, sum_eq_single x, Pi.single_eq_same, one_smul]
      · exact fun y _ hy => by rw [Pi.single_eq_of_ne hy, zero_smul]
      · exact fun hx => (hx (mem_univ x)).elim
  have hcorr : star (ψ t) ⬝ᵥ (fun T => ψ t (flipSite j T))
      = I * ∑ l, conj (wb t₀ (.inl l) + I * wb t₀ (.inr l))
          * (wa t₀ (.inl l) + I * wa t₀ (.inr l)) := by
    rw [← fockState_dotProduct, ← pairTerm_fockState, pairTerm, smul_mulVec, ofReal_one,
      mul_one, dotProduct_smul, smul_eq_mul, ← mulVec_mulVec]
    change I * (star (Φ t) ⬝ᵥ (majorana (.inr j) *ᵥ (majorana (.inl j) *ᵥ Φ t))) = _
    have hherm : ∀ v : Finset (Fin N) → ℂ, star (Φ t) ⬝ᵥ (majorana (.inr j) *ᵥ v)
        = star (majorana (.inr j) *ᵥ Φ t) ⬝ᵥ v := fun v => by
      rw [star_mulVec, (isHermitian_majorana _).eq, dotProduct_mulVec]
    have e := (hΦ.majorana hwb).inner_eq (hΦ.majorana hwa) t t₀
    rw [hea, heb, hsingle, hsingle, hΦ0] at e
    rw [hherm, e, vacuum_correlation]
  have hval : star (ψ t) ⬝ᵥ (fun T => ψ t (flipSite j T))
      = (N : ℂ)⁻¹ * ∑ k, (b k t - a k t) * (conj (b k t) + conj (a k t)) := by
    rw [hcorr]
    simp only [ha0, hb0, hz]
    rw [sum_conj_mul_antiperiodic
      (fun k => (N : ℂ)⁻¹ * conj (antiperiodicRoot N k ^ (j : ℕ))
        * (conj (b k t) * I + conj (a k t) * -I))
      (fun k => (N : ℂ)⁻¹ * conj (antiperiodicRoot N k ^ (j : ℕ))
        * (conj (b k t) * 1 + conj (a k t) * 1)), mul_sum, mul_sum, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    have hzz : antiperiodicRoot N k ^ (j : ℕ) * conj (antiperiodicRoot N k ^ (j : ℕ)) = 1 := by
      rw [map_pow, ← mul_pow, antiperiodicRoot_mul_conj, one_pow]
    have hNN : (N : ℂ) * (N : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hNC
    have hc : conj ((N : ℂ)⁻¹ * conj (antiperiodicRoot N k ^ (j : ℕ))
          * (conj (b k t) * I + conj (a k t) * -I))
        = (N : ℂ)⁻¹ * antiperiodicRoot N k ^ (j : ℕ) * (-I * (b k t - a k t)) := by
      rw [map_mul, map_mul, map_inv₀, map_natCast, conj_conj, map_add, map_mul, map_mul, map_neg,
        conj_conj, conj_conj, conj_I]
      ring
    rw [hc]
    set u := antiperiodicRoot N k ^ (j : ℕ)
    set x := b k t - a k t
    set y := conj (b k t) + conj (a k t) with hy
    have hy' : conj (b k t) * 1 + conj (a k t) * 1 = y := by rw [mul_one, mul_one]
    rw [hy']
    linear_combination (-(N : ℂ) * (N : ℂ)⁻¹ ^ 2 * x * y * (u * conj u)) * I_sq
      + ((N : ℂ)⁻¹ * x * y) * hzz + ((N : ℂ)⁻¹ * x * y * (u * conj u)) * hNN
  have hden : ∑ T, ‖ψ t T‖ ^ 2 = 1 := by
    have e : ∑ T, conj (ψ t T) * ψ t T = 1 := hnorm
    simp only [conj_mul'] at e
    exact_mod_cast e
  have hnum : ∑ T, conj (ψ t T) * ψ t (flipSite j T)
      = star (ψ t) ⬝ᵥ (fun T => ψ t (flipSite j T)) := rfl
  have hre : ∀ x y : ℂ, ((x - y) * (conj x + conj y)).re = ‖x‖ ^ 2 - ‖y‖ ^ 2 := fun x y => by
    rw [← normSq_eq_norm_sq, ← normSq_eq_norm_sq, normSq_apply, normSq_apply]
    simp only [mul_re, sub_re, sub_im, add_re, add_im, conj_re, conj_im]
    ring
  rw [transverseMagnetization, hden, div_one, hnum, hval, ← ofReal_natCast, ← ofReal_inv,
    re_ofReal_mul, re_sum, inv_mul_eq_div]
  simp only [hre]

/-- **The density of the spins that have not turned around** is at every time the mean of `|b|²`
over the momenta, where `b`, `a` are the amplitudes that are `1`, `0` at the start. -/
theorem unturnedDensity_eq (hτ : τ ≠ 0) {ψ : ℝ → Finset (Fin N) → ℂ}
    (hψ : IsChainFlight ħ J (rampField J τ) ψ) {t₀ : ℝ} (h0 : ψ t₀ = allAlongX N)
    {b a : Fin N → ℝ → ℂ}
    (hm : ∀ k, IsRampMode ħ J τ (closingMomentum 1 N k) (b k) (a k))
    (hb : ∀ k, b k t₀ = 1) (ha : ∀ k, a k t₀ = 0) (t : ℝ) :
    unturnedDensity (ψ t) = (∑ k, ‖b k t‖ ^ 2) / N := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hunit : ∀ k, ‖a k t‖ ^ 2 = 1 - ‖b k t‖ ^ 2 := fun k => by
    have e := (hm k).norm_eq hτ t t₀
    rw [hb, ha, norm_one, norm_zero, one_pow, zero_pow two_ne_zero, add_zero] at e
    exact eq_sub_of_add_eq' e
  have e : ∀ j, (1 + transverseMagnetization (ψ t) j) / 2 = (∑ k, ‖b k t‖ ^ 2) / N := fun j => by
    rw [transverseMagnetization_eq hτ hψ h0 hm hb ha t j]
    simp only [hunit, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one]
    field_simp
    ring
  rw [unturnedDensity]
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_div_cancel_left₀ _ hN]

/-! ### The limit of a long ramp -/

/-- **The solutions of the Schrödinger equation of the ring exist**, for every state at every
time `t₀`. -/
theorem exists_isChainFlight (ħ J : ℝ) (hh : Continuous h) (t₀ : ℝ) (ψ₀ : Finset (Fin N) → ℂ) :
    ∃ ψ : ℝ → Finset (Fin N) → ℂ, IsChainFlight ħ J h ψ ∧ ψ t₀ = ψ₀ := by
  set L : ℝ → (Finset (Fin N) → ℂ) →L[ℂ] (Finset (Fin N) → ℂ) := fun t =>
    -(I / ħ) • LinearMap.toContinuousLinearMap (toLin'
      ((chainHamiltonian (fun _ => J) (fun _ => h t)).map Complex.ofRealHom)) with hL
  have hLc : Continuous L := by
    have hM : Continuous fun t =>
        (chainHamiltonian (N := N) (fun _ => J) (fun _ => h t)).map Complex.ofRealHom := by
      refine continuous_matrix fun T U => Complex.continuous_ofReal.comp ?_
      simp only [chainHamiltonian, Matrix.sub_apply, of_apply]
      refine continuous_const.sub (continuous_finsetSum _ fun j _ => ?_)
      split_ifs
      exacts [hh, continuous_const]
    let Λ : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ →ₗ[ℂ]
        (Finset (Fin N) → ℂ) →L[ℂ] (Finset (Fin N) → ℂ) :=
      (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := Finset (Fin N) → ℂ)
        (F' := Finset (Fin N) → ℂ)).toLinearMap.comp
        (toLin' : Matrix (Finset (Fin N)) (Finset (Fin N)) ℂ ≃ₗ[ℂ] _).toLinearMap
    exact ((LinearMap.continuous_of_finiteDimensional Λ).comp hM).const_smul (-(I / ħ))
  obtain ⟨y, hy0, hy⟩ := exists_hasDerivAt_linear
    (A := fun s => (L (s + t₀)).restrictScalars ℝ) (g := fun _ => 0)
    ((ContinuousLinearMap.restrictScalarsL ℂ (Finset (Fin N) → ℂ) (Finset (Fin N) → ℂ) ℝ
      ℝ).continuous.comp (hLc.comp (continuous_add_const t₀))) continuous_const ψ₀
  refine ⟨fun t => y (t - t₀), fun t T => ?_, by simp only [sub_self, hy0]⟩
  have h := (hasDerivAt_pi.1 ((hy (t - t₀)).comp_sub_const t t₀)) T
  refine h.congr_deriv ?_
  simp [hL]

/-- The amplitude `b` that is `1` at the time `s` tends in modulus to `√p_q`. -/
private theorem tendsto_rampMode (hħ : 0 < ħ) (hJ : 0 < J) (hτ : 0 < τ) (q : ℝ) :
    ∃ b a : ℝ → ℝ → ℂ, (∀ s, IsRampMode ħ J τ q (b s) (a s) ∧ b s s = 1 ∧ a s s = 0) ∧
      Tendsto (fun p : ℝ × ℝ => ‖b p.2 p.1‖ ^ 2) (atTop ×ˢ atBot)
        (𝓝 (rampProbability ħ J τ q)) := by
  have hv : -(4 * J / τ) ≠ 0 := neg_ne_zero.2 (div_pos (mul_pos four_pos hJ) hτ).ne'
  obtain ⟨χ₁, χ₂, hχ, h0, hn⟩ := exists_isLinearSweep_start_first hħ hv
    (-(2 * I * J * Real.sin q)) (E₀ := fun _ => 0) continuous_const
  have hc := isRampMode_of_isLinearSweep (q := q) hτ.ne' hχ
  set c₁ := fun t => χ₁ (t + τ * Real.cos q) with hc₁
  set c₂ := fun t => χ₂ (t + τ * Real.cos q) with hc₂
  have hunit : ∀ t, ‖c₁ t‖ ^ 2 + ‖c₂ t‖ ^ 2 = 1 := fun t => by
    rw [hc₁, hc₂]
    dsimp only
    rw [hχ.norm_eq _ 0, hn]
  have h20 : Tendsto c₂ atBot (𝓝 0) :=
    h0.comp (tendsto_atBot_add_const_right _ (τ * Real.cos q) tendsto_id)
  have hp := (hc.tendsto hħ hJ hτ h20 (hunit 0)).1
  refine ⟨fun s t => conj (c₁ s) * c₁ t - -(c₂ s) * conj (c₂ t),
    fun s t => conj (c₁ s) * c₂ t + -(c₂ s) * conj (c₁ t), fun s => ⟨hc.combine _ _, ?_, ?_⟩, ?_⟩
  · dsimp only
    rw [neg_mul, sub_neg_eq_add, conj_mul', mul_conj']
    exact_mod_cast hunit s
  · ring
  have h1 : Tendsto (fun s => ‖c₁ s‖) atBot (𝓝 1) := by
    have h : Tendsto (fun s => √(1 - ‖c₂ s‖ ^ 2)) atBot (𝓝 1) := by
      simpa using ((h20.norm.pow 2).const_sub 1).sqrt
    refine h.congr fun s => ?_
    rw [← hunit s, add_sub_cancel_right, Real.sqrt_sq (norm_nonneg _)]
  have h2 : Tendsto (fun p : ℝ × ℝ => ‖c₁ p.2‖ * ‖c₁ p.1‖) (atTop ×ˢ atBot)
      (𝓝 (√(rampProbability ħ J τ q))) := by
    have h3 : Tendsto (fun t => ‖c₁ t‖) atTop (𝓝 (√(rampProbability ħ J τ q))) :=
      hp.sqrt.congr fun t => Real.sqrt_sq (norm_nonneg _)
    simpa using (h1.comp tendsto_snd).mul (h3.comp tendsto_fst)
  have h4 : Tendsto (fun p : ℝ × ℝ => ‖conj (c₁ p.2) * c₁ p.1 - -(c₂ p.2) * conj (c₂ p.1)‖)
      (atTop ×ˢ atBot) (𝓝 (√(rampProbability ħ J τ q))) := by
    have h5 : Tendsto (fun p : ℝ × ℝ => ‖conj (c₁ p.2) * c₁ p.1 - -(c₂ p.2) * conj (c₂ p.1)‖
        - ‖c₁ p.2‖ * ‖c₁ p.1‖) (atTop ×ˢ atBot) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun p : ℝ × ℝ => ‖c₂ p.2‖) (fun p => ?_)
        (by simpa using (h20.comp tendsto_snd).norm)
      have e : ‖c₁ p.2‖ * ‖c₁ p.1‖ = ‖conj (c₁ p.2) * c₁ p.1‖ := by
        rw [norm_mul, norm_conj]
      rw [Real.norm_eq_abs, e]
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_neg, norm_conj]
      refine mul_le_of_le_one_right (norm_nonneg _) ((sq_le_one_iff₀ (norm_nonneg _)).1 ?_)
      linarith [hunit p.1, sq_nonneg ‖c₁ p.1‖]
    simpa using h5.add h2
  have h6 := h4.pow 2
  have hnn : 0 ≤ rampProbability ħ J τ q := Real.exp_nonneg _
  rwa [Real.sq_sqrt hnn] at h6

/-- **The density of defects**: for the ring that starts with all spins in the direction of the
field at `t₀ → -∞`, the density of the spins that have not turned around at `t → +∞` is
`N⁻¹ ∑_q p_q`. Here `ψ t₀` is the solution that starts at the time `t₀`. -/
theorem tendsto_unturnedDensity (hħ : 0 < ħ) (hJ : 0 < J) (hτ : 0 < τ)
    {ψ : ℝ → ℝ → Finset (Fin N) → ℂ} (hψ : ∀ t₀, IsChainFlight ħ J (rampField J τ) (ψ t₀))
    (h0 : ∀ t₀, ψ t₀ t₀ = allAlongX N) :
    Tendsto (fun p : ℝ × ℝ => unturnedDensity (ψ p.2 p.1)) (atTop ×ˢ atBot)
      (𝓝 ((∑ k : Fin N, rampProbability ħ J τ (closingMomentum 1 N k)) / N)) := by
  choose b a hm hlim using fun k : Fin N =>
    tendsto_rampMode hħ hJ hτ (closingMomentum 1 N k)
  have h := (tendsto_finsetSum univ fun k _ => hlim k).div_const (N : ℝ)
  refine h.congr fun p => ?_
  exact (unturnedDensity_eq hτ.ne' (hψ p.2) (h0 p.2) (fun k => (hm k p.2).1)
    (fun k => (hm k p.2).2.1) (fun k => (hm k p.2).2.2) p.1).symm

end PhysicsMath.CondensedMatter.QuantumPhaseTransitions
