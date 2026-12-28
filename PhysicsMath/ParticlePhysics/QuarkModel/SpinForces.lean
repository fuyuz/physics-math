module

public import PhysicsMath.Mathematics.PauliExchange
public import PhysicsMath.ParticlePhysics.QuarkModel.MagneticMoments

/-!
# Spin forces between quarks

The mass operator `∑_i m_i + a ∑_{i<j} S_i·S_j/(m_i m_j)` of De Rújula, Georgi and Glashow, with
equal masses of the up and down quarks, on the spin–flavour states of the ground state hadrons.
The octet states with spin up are eigenstates; `Σ` and `Λ` have the same quarks but differ because
the light pair has spin one in `Σ` and zero in `Λ`. This gives
`Σ - Λ = (2/3)(1 - m/m_s)(Δ - N)`, `Σ* - Σ = (m/m_s)(Δ - N)` and `(2Σ* + Σ - 3Λ)/2 = Δ - N`. For
mesons, `(K* - K)/(ρ - π) = m/m_s`.

## Physical assumptions
Those of `Baryons`. The form of the mass operator, with the quark masses and the constant `a`, is
an input that describes the system; it is suggested by the exchange of one gluon but not derived
here.

## Main definitions
- `spinForceOp`, `mesonSpinOp`

## Main results
- `spinForceOp_spinUpBaryon_nucleon`, `…_sigma`, `…_lambda`, `…_xi`: the octet states are
  eigenstates
- `spinForceOp_delta`, `spinForceOp_sigmaStar`: the decuplet
- `hyperfine_mass_relations`
- `mesonSpinOp_singlet`, `mesonSpinOp_triplet`, `vector_sub_pseudoscalar_ratio`

## Not covered
The masses of `Ξ*` and `Ω`; the constant `a` and the quark masses are not determined.

## References
- A. De Rújula, H. Georgi, S. L. Glashow, *Hadron masses in a gauge theory*, Phys. Rev. D 12,
  147 (1975)
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.QuarkModel

open Matrix Complex PhysicsMath.Mathematics
open scoped ComplexOrder

/-- Spin–flavour states of three quarks. -/
local notation "SF" => (Fin 3 → Fin 3) → (Fin 3 → Fin 2) → ℂ

/-- The mass operator `∑_i m_i + a ∑_{i<j} S_i·S_j/(m_i m_j)` with the quark masses `m`. -/
noncomputable def spinForceOp (m : Fin 3 → ℝ) (a : ℝ) (Ψ : SF) : SF :=
  fun f s => (∑ i, (m (f i) : ℂ)) * Ψ f s
    + a * (spinSpin 0 1 (Ψ f) s / (m (f 0) * m (f 1))
      + spinSpin 0 2 (Ψ f) s / (m (f 0) * m (f 2))
      + spinSpin 1 2 (Ψ f) s / (m (f 1) * m (f 2)))

/-! ### The two cases: no strange quark, and one -/

variable {m : Fin 3 → ℝ} {a : ℝ} {Ψ : SF} {κ τ : ℂ}

private theorem mass_of_ne (hm : m 1 = m 0) {x : Fin 3} (hx : x ≠ 2) : m x = m 0 := by
  fin_cases x
  · rfl
  · exact hm
  · exact absurd rfl hx

/-- The sum of the three exchanges of spins. -/
private def exchangeSum (Φ : (Fin 3 → Fin 2) → ℂ) (s : Fin 3 → Fin 2) : ℂ :=
  Φ (s ∘ Equiv.swap 0 1) + Φ (s ∘ Equiv.swap 0 2) + Φ (s ∘ Equiv.swap 1 2)

/-- A state made of light quarks, on which the sum of the exchanges of spins is `κ`, has the mass
`3 m + a (κ/2 - 3/4)/m²`. -/
private theorem spinForceOp_light (hm : m 1 = m 0)
    (h0 : ∀ f s, Ψ f s ≠ 0 → letterCount f 2 = 0)
    (hP : ∀ f s, exchangeSum (Ψ f) s = κ * Ψ f s) :
    spinForceOp m a Ψ = (3 * m 0 + a * (κ / 2 - 3 / 4) / m 0 ^ 2 : ℂ) • Ψ := by
  funext f s
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, spinForceOp,
    spinSpin_eq_swap (by decide), spinSpin_eq_swap (by decide), spinSpin_eq_swap (by decide)]
  by_cases hf : letterCount f 2 = 0
  · have hl : ∀ i, m (f i) = m 0 := fun i => mass_of_ne hm fun h => by
      rw [letterCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hf
      exact hf (Finset.mem_univ i) h
    have h := hP f s
    rw [exchangeSum] at h
    simp only [Fin.sum_univ_three, hl]
    linear_combination ((a : ℂ) / (2 * (m 0 : ℂ) ^ 2)) * h
  · have hz : ∀ t, Ψ f t = 0 := fun t => not_not.1 fun h => hf (h0 f t h)
    simp only [hz, mul_zero, zero_div, sub_self, add_zero]

/-- A state in whose words one quark has the mass `μ₂` and two have the mass `μ₁`, on which the
sum of the exchanges of spins is `κ` and the exchange of the two quarks of equal mass is `τ`. -/
private theorem spinForceOp_pair {μ₁ μ₂ : ℝ}
    (h0 : ∀ f s, Ψ f s ≠ 0 → ∃ k, m (f k) = μ₂ ∧ (∀ i, i ≠ k → m (f i) = μ₁) ∧
      ∀ t (i j : Fin 3), i ≠ j → i ≠ k → j ≠ k → Ψ f (t ∘ Equiv.swap i j) = τ * Ψ f t)
    (hP : ∀ f s, exchangeSum (Ψ f) s = κ * Ψ f s) :
    spinForceOp m a Ψ = (2 * μ₁ + μ₂ + a * ((κ / 2 - 3 / 4) / (μ₁ * μ₂)
      + (1 / μ₁ ^ 2 - 1 / (μ₁ * μ₂)) * (τ / 2 - 1 / 4)) : ℂ) • Ψ := by
  funext f s
  rw [Pi.smul_apply, Pi.smul_apply, smul_eq_mul, spinForceOp,
    spinSpin_eq_swap (by decide), spinSpin_eq_swap (by decide), spinSpin_eq_swap (by decide)]
  by_cases hf : ∀ t, Ψ f t = 0
  · simp only [hf, mul_zero, zero_div, sub_self, add_zero]
  obtain ⟨t, ht⟩ := not_forall.1 hf
  obtain ⟨k, hs, hl, hex⟩ := h0 f t ht
  have h := hP f s
  rw [exchangeSum] at h
  rw [Fin.sum_univ_three]
  fin_cases k
  · simp only [Fin.zero_eta] at hs hl hex
    rw [hs, hl 1 (by decide), hl 2 (by decide)]
    have e := hex s 1 2 (by decide) (by decide) (by decide)
    rw [e] at h ⊢
    linear_combination ((a : ℂ) / (2 * (μ₁ : ℂ) * μ₂)) * h
  · simp only [Fin.mk_one] at hs hl hex
    rw [hs, hl 0 (by decide), hl 2 (by decide)]
    have e := hex s 0 2 (by decide) (by decide) (by decide)
    rw [e] at h ⊢
    linear_combination ((a : ℂ) / (2 * (μ₁ : ℂ) * μ₂)) * h
  · simp only [Fin.reduceFinMk] at hs hl hex
    rw [hs, hl 0 (by decide), hl 1 (by decide)]
    have e := hex s 0 1 (by decide) (by decide) (by decide)
    rw [e] at h ⊢
    linear_combination ((a : ℂ) / (2 * (μ₁ : ℂ) * μ₂)) * h

private theorem exists_eq_of_letterCount_eq_one {f : Fin 3 → Fin 3} {p : Fin 3 → Prop}
    [DecidablePred p] (hf : (Finset.univ.filter fun i => p (f i)).card = 1) :
    ∃ k, p (f k) ∧ ∀ i, i ≠ k → ¬p (f i) := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hf
  have h : ∀ i, p (f i) ↔ i = k := fun i => by
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      using Finset.ext_iff.1 hk i
  exact ⟨k, (h k).2 rfl, fun i hi hp => hi ((h i).1 hp)⟩

/-- A state with one strange quark, on which the sum of the exchanges of spins is `κ` and the
exchange of the two light quarks is `τ`. -/
private theorem spinForceOp_strange (hm : m 1 = m 0)
    (h0 : ∀ f s, Ψ f s ≠ 0 → letterCount f 2 = 1)
    (hP : ∀ f s, exchangeSum (Ψ f) s = κ * Ψ f s)
    (hτ : ∀ f s (i j : Fin 3), i ≠ j → f i ≠ 2 → f j ≠ 2 → letterCount f 2 = 1 →
      Ψ f (s ∘ Equiv.swap i j) = τ * Ψ f s) :
    spinForceOp m a Ψ = (2 * m 0 + m 2 + a * ((κ / 2 - 3 / 4) / (m 0 * m 2)
      + (1 / m 0 ^ 2 - 1 / (m 0 * m 2)) * (τ / 2 - 1 / 4)) : ℂ) • Ψ := by
  refine spinForceOp_pair (fun f s h => ?_) hP
  have hf := h0 f s h
  obtain ⟨k, hk, hl⟩ := exists_eq_of_letterCount_eq_one (p := fun x => x = 2) hf
  exact ⟨k, by rw [hk], fun i hi => mass_of_ne hm (hl i hi),
    fun t i j hij hi hj => hτ f t i j hij (hl i hi) (hl j hj) hf⟩

/-- A jointly symmetric state with two strange quarks, whose spins it therefore exchanges
without a sign. -/
private theorem spinForceOp_two_strange (hm : m 1 = m 0) (hΨ : Ψ ∈ jointSymmetric)
    (h0 : ∀ f s, Ψ f s ≠ 0 → letterCount f 2 = 2)
    (hP : ∀ f s, exchangeSum (Ψ f) s = κ * Ψ f s) :
    spinForceOp m a Ψ = (2 * m 2 + m 0 + a * ((κ / 2 - 3 / 4) / (m 2 * m 0)
      + (1 / m 2 ^ 2 - 1 / (m 2 * m 0)) * (1 / 2 - 1 / 4)) : ℂ) • Ψ := by
  refine spinForceOp_pair (τ := 1) (fun f s h => ?_) hP
  have hf : (Finset.univ.filter fun i => f i ≠ 2).card = 1 := by
    have h2 := h0 f s h
    have h3 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun i => f i = 2
    rw [letterCount] at h2
    rw [h2, Finset.card_univ, Fintype.card_fin] at h3
    exact Nat.add_left_cancel h3
  obtain ⟨k, hk, hl⟩ := exists_eq_of_letterCount_eq_one (p := fun x => x ≠ 2) hf
  have hs : ∀ i, i ≠ k → f i = 2 := fun i hi => not_not.1 (hl i hi)
  refine ⟨k, mass_of_ne hm hk, fun i hi => by rw [hs i hi], fun t i j _ hi hj => ?_⟩
  have hfs : f ∘ Equiv.swap i j = f := by
    funext p
    rw [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with h₁ h₂
    · rw [h₁, hs i hi, hs j hj]
    · rw [h₂, hs i hi, hs j hj]
    · rfl
  have ht : (t ∘ Equiv.swap i j) ∘ Equiv.swap i j = t := by
    funext p
    rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_self]
  have e := hΨ (Equiv.swap i j) f (t ∘ Equiv.swap i j)
  rw [hfs, ht] at e
  rw [one_mul]
  exact e.symm

/-! ### The octet states -/

private theorem eq_vec {α : Type*} (f : Fin 3 → α) : f = ![f 0, f 1, f 2] := by
  funext i
  fin_cases i <;> rfl

/-- The exchanges of spins add up to zero on a state with spin one half. -/
private theorem exchangeSum_doubletMap (Y : Matrix (Fin 3) (Fin 3) ℂ) (f : Fin 3 → Fin 3)
    (s : Fin 3 → Fin 2) : exchangeSum (doubletMap (Pi.single 0 Y) f) s = 0 := by
  have h01 : ∀ x y z : Fin 2, ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 1 = ![y, x, z] :=
    fun x y z => by
      funext i
      fin_cases i <;> rfl
  have h02 : ∀ x y z : Fin 2, ![x, y, z] ∘ Equiv.swap (0 : Fin 3) 2 = ![z, y, x] :=
    fun x y z => by
      funext i
      fin_cases i <;> rfl
  have h12 : ∀ x y z : Fin 2, ![x, y, z] ∘ Equiv.swap (1 : Fin 3) 2 = ![x, z, y] :=
    fun x y z => by
      funext i
      fin_cases i <;> rfl
  rw [exchangeSum, eq_vec f, eq_vec s]
  generalize s 0 = x
  generalize s 1 = y
  generalize s 2 = z
  rw [h01, h02, h12]
  simp only [doubletMap_vec]
  fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [leviCivita_two] <;> ring

/-- A state of the octet contains as many strange quarks as the baryon. -/
private theorem letterCount_of_spinUpBaryon_ne_zero (B : OctetBaryon) (f : Fin 3 → Fin 3)
    (s : Fin 3 → Fin 2) (h : spinUpBaryon B f s ≠ 0) : letterCount f 2 = octetContent B 2 := by
  have key : ∀ x y z : Fin 3, octetTensor (octetMatrix B) ![x, y, z] ≠ 0 →
      letterCount ![x, y, z] 2 = octetContent B 2 := by
    intro x y z
    have hc : letterCount ![x, y, z] (2 : Fin 3)
        = (if x = 2 then 1 else 0) + (if y = 2 then 1 else 0) + if z = 2 then 1 else 0 := by
      rw [letterCount, Finset.card_filter, Fin.sum_univ_three]
      rfl
    rw [hc, octetTensor_vec]
    cases B <;> fin_cases x <;> fin_cases y <;> fin_cases z <;>
      simp [octetMatrix, octetContent, Fin.sum_univ_three, leviCivita_three, single_apply]
  have perm : ∀ x y z : Fin 3, letterCount ![y, z, x] (2 : Fin 3) = letterCount ![x, y, z] 2 := by
    intro x y z
    have e : ![y, z, x] = ![x, y, z] ∘ finRotate 3 := by
      funext i
      fin_cases i <;> rfl
    rw [e, letterCount_comp_perm]
  rw [spinUpBaryon, eq_vec f, eq_vec s, doubletMap_vec] at h
  rw [eq_vec f]
  by_contra hne
  have z : ∀ (w : Fin 2) (x y z : Fin 3),
      letterCount ![x, y, z] 2 = letterCount ![f 0, f 1, f 2] 2 →
      octetTensor ((Pi.single 0 (octetMatrix B) : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) w) ![x, y, z]
        = 0 := by
    intro w x y z hc
    by_cases hw : w = 0
    · rw [hw, Pi.single_eq_same]
      exact not_not.1 fun h0 => hne (hc ▸ key x y z h0)
    · rw [Pi.single_eq_of_ne hw]
      simp [octetTensor_vec]
  rw [z _ _ _ _ rfl, z _ _ _ _ (perm _ _ _), z _ _ _ _ (by rw [← perm, ← perm])] at h
  simp only [mul_zero, add_zero, ne_eq, not_true_eq_false] at h

/-- The exchange of the light quarks of a jointly symmetric state may be computed with the
strange quark in the last place. -/
private theorem exchange_of_last (hΨ : Ψ ∈ jointSymmetric)
    (h : ∀ (x y : Fin 3), x ≠ 2 → y ≠ 2 → ∀ s, Ψ ![x, y, 2] (s ∘ Equiv.swap 0 1)
      = τ * Ψ ![x, y, 2] s) (f : Fin 3 → Fin 3) (s : Fin 3 → Fin 2) (i j : Fin 3) (hij : i ≠ j)
    (hi : f i ≠ 2) (hj : f j ≠ 2) (hf : letterCount f 2 = 1) :
    Ψ f (s ∘ Equiv.swap i j) = τ * Ψ f s := by
  obtain ⟨k, hk⟩ := Finset.card_eq_one.1 hf
  have hfk : f k = 2 := by
    have hm : k ∈ Finset.univ.filter fun i => f i = 2 := hk ▸ Finset.mem_singleton_self k
    exact (Finset.mem_filter.1 hm).2
  have hik : i ≠ k := fun e => hi (e ▸ hfk)
  have hjk : j ≠ k := fun e => hj (e ▸ hfk)
  have hinj : Function.Injective ![i, j, k] := by
    intro p q hpq
    fin_cases p <;> fin_cases q <;> first
      | rfl
      | exact absurd hpq hij
      | exact absurd hpq.symm hij
      | exact absurd hpq hik
      | exact absurd hpq.symm hik
      | exact absurd hpq hjk
      | exact absurd hpq.symm hjk
  set π : Equiv.Perm (Fin 3) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj) with hπ
  have hfπ : f ∘ π = ![f i, f j, 2] := by
    funext p
    fin_cases p
    exacts [rfl, rfl, hfk]
  have hswap : (s ∘ Equiv.swap i j) ∘ π = (s ∘ π) ∘ Equiv.swap 0 1 := by
    have e : ⇑(Equiv.swap i j) ∘ π = π ∘ Equiv.swap 0 1 := by
      funext p
      have h0 : π 0 = i := rfl
      have h1 : π 1 = j := rfl
      have h2 : π 2 = k := rfl
      fin_cases p
      · simp only [Fin.zero_eta, Function.comp_apply, Equiv.swap_apply_left, h0, h1]
      · simp only [Fin.mk_one, Function.comp_apply, Equiv.swap_apply_right, h0, h1]
      · have e2 : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
        simp only [Fin.reduceFinMk, Function.comp_apply, e2, h2,
          Equiv.swap_apply_of_ne_of_ne hik.symm hjk.symm]
    rw [Function.comp_assoc, e, Function.comp_assoc]
  rw [← hΨ π f (s ∘ Equiv.swap i j), ← hΨ π f s, hfπ, hswap]
  exact h _ _ hi hj _

/-- On the light quarks of the `Σ` the exchange of spins is `1` (spin one), on those of the `Λ`
it is `-1` (spin zero). -/
private theorem spinUpBaryon_exchange {B : OctetBaryon} {t : ℂ}
    (hB : (B = .sigmaPlus ∧ t = 1) ∨ (B = .sigmaZero ∧ t = 1) ∨ (B = .sigmaMinus ∧ t = 1)
      ∨ (B = .lambda ∧ t = -1)) (x y : Fin 3) (hx : x ≠ 2) (hy : y ≠ 2)
    (s : Fin 3 → Fin 2) :
    spinUpBaryon B ![x, y, 2] (s ∘ Equiv.swap 0 1) = t * spinUpBaryon B ![x, y, 2] s := by
  have h01 : ∀ p q r : Fin 2, ![p, q, r] ∘ Equiv.swap (0 : Fin 3) 1 = ![q, p, r] :=
    fun p q r => by
      funext i
      fin_cases i <;> rfl
  rw [eq_vec s]
  generalize s 0 = p
  generalize s 1 = q
  generalize s 2 = r
  rw [h01, spinUpBaryon, doubletMap_vec, doubletMap_vec]
  simp only [octetTensor_vec, Fin.sum_univ_three, leviCivita_three]
  rcases hB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    fin_cases x <;> fin_cases y <;> first
      | exact absurd rfl hx
      | exact absurd rfl hy
      | (fin_cases p <;> fin_cases q <;> fin_cases r <;>
          simp [octetMatrix, leviCivita_two] <;> norm_num)

/-- **The nucleon** has the mass `3 m - (3/4) a/m²`. -/
theorem spinForceOp_spinUpBaryon_nucleon (hm : m 1 = m 0) {B : OctetBaryon}
    (hB : B = .proton ∨ B = .neutron) :
    spinForceOp m a (spinUpBaryon B)
      = (3 * m 0 - 3 / 4 * a / m 0 ^ 2 : ℂ) • spinUpBaryon B := by
  have hc : octetContent B 2 = 0 := by rcases hB with rfl | rfl <;> rfl
  rw [spinForceOp_light (κ := 0) hm
    (fun f s h => (letterCount_of_spinUpBaryon_ne_zero B f s h).trans hc)
    (fun f s => by rw [zero_mul]; exact exchangeSum_doubletMap _ f s)]
  congr 1
  ring

/-- **The `Σ`** has the mass `2 m + m_s + a (1/(4 m²) - 1/(m m_s))`. -/
theorem spinForceOp_spinUpBaryon_sigma (hm : m 1 = m 0) {B : OctetBaryon}
    (hB : B = .sigmaPlus ∨ B = .sigmaZero ∨ B = .sigmaMinus) :
    spinForceOp m a (spinUpBaryon B)
      = (2 * m 0 + m 2 + a * (1 / (4 * m 0 ^ 2) - 1 / (m 0 * m 2)) : ℂ) • spinUpBaryon B := by
  have hc : octetContent B 2 = 1 := by rcases hB with rfl | rfl | rfl <;> rfl
  have hB' : (B = .sigmaPlus ∧ (1 : ℂ) = 1) ∨ (B = .sigmaZero ∧ (1 : ℂ) = 1)
      ∨ (B = .sigmaMinus ∧ (1 : ℂ) = 1) ∨ (B = .lambda ∧ (1 : ℂ) = -1) := by
    rcases hB with rfl | rfl | rfl <;> simp
  rw [spinForceOp_strange (κ := 0) (τ := 1) hm
    (fun f s h => (letterCount_of_spinUpBaryon_ne_zero B f s h).trans hc)
    (fun f s => by rw [zero_mul]; exact exchangeSum_doubletMap _ f s)
    (exchange_of_last (doubletMap_mem _) (spinUpBaryon_exchange hB'))]
  congr 1
  ring

/-- **The `Λ`** has the mass `2 m + m_s - (3/4) a/m²`: the light pair has spin zero, so that the
strange quark does not take part in the spin force. -/
theorem spinForceOp_spinUpBaryon_lambda (hm : m 1 = m 0) :
    spinForceOp m a (spinUpBaryon .lambda)
      = (2 * m 0 + m 2 - 3 / 4 * a / m 0 ^ 2 : ℂ) • spinUpBaryon .lambda := by
  rw [spinForceOp_strange (κ := 0) (τ := -1) hm
    (fun f s h => (letterCount_of_spinUpBaryon_ne_zero .lambda f s h).trans rfl)
    (fun f s => by rw [zero_mul]; exact exchangeSum_doubletMap _ f s)
    (exchange_of_last (doubletMap_mem _) (spinUpBaryon_exchange
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))]
  congr 1
  ring

/-- **The `Ξ`** has the mass `2 m_s + m + a (1/(4 m_s²) - 1/(m m_s))`: the `Σ` with the roles of
the masses exchanged. -/
theorem spinForceOp_spinUpBaryon_xi (hm : m 1 = m 0) {B : OctetBaryon}
    (hB : B = .xiZero ∨ B = .xiMinus) :
    spinForceOp m a (spinUpBaryon B)
      = (2 * m 2 + m 0 + a * (1 / (4 * m 2 ^ 2) - 1 / (m 2 * m 0)) : ℂ) • spinUpBaryon B := by
  have hc : octetContent B 2 = 2 := by rcases hB with rfl | rfl <;> rfl
  rw [spinForceOp_two_strange (Ψ := spinUpBaryon B) (κ := 0) hm (doubletMap_mem _)
    (fun f s h => (letterCount_of_spinUpBaryon_ne_zero B f s h).trans hc)
    (fun f s => by rw [zero_mul]; exact exchangeSum_doubletMap _ f s)]
  congr 1
  ring

/-! ### The decuplet -/

private theorem exchangeSum_of_doublySymmetric (hΨ : Ψ ∈ doublySymmetric) (f : Fin 3 → Fin 3)
    (s : Fin 3 → Fin 2) : exchangeSum (Ψ f) s = 3 * Ψ f s := by
  rw [exchangeSum, hΨ.2, hΨ.2, hΨ.2]
  ring

/-- **The `Δ`**, a state of light quarks that is symmetric in flavour and in spin, has the mass
`3 m + (3/4) a/m²`. -/
theorem spinForceOp_delta (hm : m 1 = m 0) (hΨ : Ψ ∈ doublySymmetric)
    (h0 : ∀ f s, Ψ f s ≠ 0 → letterCount f 2 = 0) :
    spinForceOp m a Ψ = (3 * m 0 + 3 / 4 * a / m 0 ^ 2 : ℂ) • Ψ := by
  rw [spinForceOp_light hm h0 (exchangeSum_of_doublySymmetric hΨ)]
  congr 1
  ring

/-- **The `Σ*`**, a symmetric state with one strange quark, has the mass
`2 m + m_s + a (1/(4 m²) + 1/(2 m m_s))`. -/
theorem spinForceOp_sigmaStar (hm : m 1 = m 0) (hΨ : Ψ ∈ doublySymmetric)
    (h0 : ∀ f s, Ψ f s ≠ 0 → letterCount f 2 = 1) :
    spinForceOp m a Ψ
      = (2 * m 0 + m 2 + a * (1 / (4 * m 0 ^ 2) + 1 / (2 * m 0 * m 2)) : ℂ) • Ψ := by
  rw [spinForceOp_strange (τ := 1) hm h0 (exchangeSum_of_doublySymmetric hΨ)
    (fun f s i j _ _ _ _ => by rw [hΨ.2, one_mul])]
  congr 1
  ring

/-- The state with all spins up and `n` strange quarks, for every order of the flavours: the
decuplet states of the theorems exist. -/
noncomputable def decupletState (n : ℕ) : SF :=
  fun f s => if letterCount f 2 = n ∧ ∀ i, s i = 0 then 1 else 0

theorem decupletState_mem (n : ℕ) : decupletState n ∈ doublySymmetric := by
  refine ⟨fun π f s => ?_, fun π f s => ?_⟩
  · simp only [decupletState, letterCount_comp_perm]
  · have h : (∀ i, (s ∘ π) i = 0) ↔ ∀ i, s i = 0 := by
      exact π.forall_congr_left.trans (by simp)
    simp only [decupletState, h]

theorem decupletState_support (n : ℕ) (f : Fin 3 → Fin 3) (s : Fin 3 → Fin 2)
    (h : decupletState n f s ≠ 0) : letterCount f 2 = n :=
  (ite_ne_right_iff.1 h).1.1

theorem decupletState_ne_zero {n : ℕ} (hn : n ≤ 3) : decupletState n ≠ 0 := by
  have h : ∃ f : Fin 3 → Fin 3, letterCount f 2 = n := by
    interval_cases n
    exacts [⟨![0, 0, 0], by decide⟩, ⟨![0, 0, 2], by decide⟩, ⟨![0, 2, 2], by decide⟩,
      ⟨![2, 2, 2], by decide⟩]
  obtain ⟨f, hf⟩ := h
  refine Function.ne_iff.2 ⟨f, Function.ne_iff.2 ⟨fun _ => 0, ?_⟩⟩
  rw [decupletState, ite_eq_left ⟨hf, fun _ => rfl⟩]
  exact one_ne_zero

/-! ### The mass relations -/

private theorem eigenvalue_unique {Φ : SF} (hΦ : Φ ≠ 0) {x y : ℂ} (h : x • Φ = y • Φ) : x = y :=
  smul_left_injective ℂ hΦ h

private theorem spinUpBaryon_ne_zero (B : OctetBaryon) : spinUpBaryon B ≠ 0 := by
  have ht : trace (octetMatrix B) = 0 := by
    cases B <;> simp [octetMatrix]
    all_goals norm_num [Fin.sum_univ_three]
  have hY : octetMatrix B ≠ 0 := by
    intro h
    have e : ∀ i j, octetMatrix B i j = 0 := fun i j => by rw [h]; rfl
    cases B
    case proton => simpa [octetMatrix] using e 0 2
    case neutron => simpa [octetMatrix] using e 1 2
    case sigmaPlus => simpa [octetMatrix] using e 0 1
    case sigmaZero => simpa [octetMatrix] using e 0 0
    case sigmaMinus => simpa [octetMatrix] using e 1 0
    case lambda => simpa [octetMatrix] using e 0 0
    case xiZero => simpa [octetMatrix] using e 2 1
    case xiMinus => simpa [octetMatrix] using e 2 0
  intro h
  have hn := (spinInner_doubletMap_single ht 0).1
  rw [← spinUpBaryon, h] at hn
  simp only [spinInner, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hn
  exact hY (trace_conjTranspose_mul_self_eq_zero_iff.1
    ((mul_eq_zero.1 hn.symm).resolve_left (by norm_num)))

/-- **The mass relations of the spin force**: with the masses `N`, `Δ`, `Λ`, `Σ`, `Σ*`,
`Σ - Λ = (2/3)(1 - m/m_s)(Δ - N)`, `Σ* - Σ = (m/m_s)(Δ - N)` and
`(2 Σ* + Σ - 3 Λ)/2 = Δ - N`. -/
theorem hyperfine_mass_relations (hm : m 1 = m 0) {deltaState sigmaStarState : SF}
    (hΔ : deltaState ∈ doublySymmetric) (hΔ0 : ∀ f s, deltaState f s ≠ 0 → letterCount f 2 = 0)
    (hΔne : deltaState ≠ 0) (hsym : sigmaStarState ∈ doublySymmetric)
    (hS0 : ∀ f s, sigmaStarState f s ≠ 0 → letterCount f 2 = 1) (hSne : sigmaStarState ≠ 0)
    {N Δ Λ S Sstar : ℂ}
    (hN : spinForceOp m a (spinUpBaryon .proton) = N • spinUpBaryon .proton)
    (hΔm : spinForceOp m a deltaState = Δ • deltaState)
    (hΛ : spinForceOp m a (spinUpBaryon .lambda) = Λ • spinUpBaryon .lambda)
    (hS : spinForceOp m a (spinUpBaryon .sigmaZero) = S • spinUpBaryon .sigmaZero)
    (hSs : spinForceOp m a sigmaStarState = Sstar • sigmaStarState) :
    S - Λ = 2 / 3 * (1 - m 0 / m 2) * (Δ - N) ∧ Sstar - S = m 0 / m 2 * (Δ - N)
      ∧ (2 * Sstar + S - 3 * Λ) / 2 = Δ - N := by
  have eN := eigenvalue_unique (spinUpBaryon_ne_zero _)
    (hN.symm.trans (spinForceOp_spinUpBaryon_nucleon hm (Or.inl rfl)))
  have eΔ := eigenvalue_unique hΔne (hΔm.symm.trans (spinForceOp_delta hm hΔ hΔ0))
  have eΛ := eigenvalue_unique (spinUpBaryon_ne_zero _)
    (hΛ.symm.trans (spinForceOp_spinUpBaryon_lambda hm))
  have eS := eigenvalue_unique (spinUpBaryon_ne_zero _)
    (hS.symm.trans (spinForceOp_spinUpBaryon_sigma hm (Or.inr (Or.inl rfl))))
  have eSs := eigenvalue_unique hSne (hSs.symm.trans (spinForceOp_sigmaStar hm hsym hS0))
  rw [eN, eΔ, eΛ, eS, eSs]
  rcases eq_or_ne (m 0 : ℂ) 0 with h0 | h0
  · simp [h0]
    ring
  rcases eq_or_ne (m 2 : ℂ) 0 with h2 | h2
  · simp only [h2, mul_zero, div_zero, add_zero, sub_zero, zero_mul]
    refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring
  refine ⟨?_, ?_, ?_⟩ <;> field_simp <;> ring

/-! ### Mesons -/

/-- The mass operator `m₁ + m₂ + a S₁·S₂/(m₁ m₂)` on the spin states of a quark and an
antiquark. -/
noncomputable def mesonSpinOp (m₁ m₂ a : ℝ) (Φ : (Fin 2 → Fin 2) → ℂ) : (Fin 2 → Fin 2) → ℂ :=
  fun s => (m₁ + m₂ : ℂ) * Φ s + a * spinSpin 0 1 Φ s / (m₁ * m₂)

/-- **Spin zero**: the pseudoscalar mesons have the mass `m₁ + m₂ - (3/4) a/(m₁ m₂)`. -/
theorem mesonSpinOp_singlet (m₁ m₂ a : ℝ) {Φ : (Fin 2 → Fin 2) → ℂ}
    (h : ∀ s, Φ (s ∘ Equiv.swap 0 1) = -Φ s) :
    mesonSpinOp m₁ m₂ a Φ = (m₁ + m₂ - 3 / 4 * a / (m₁ * m₂) : ℂ) • Φ := by
  funext s
  rw [mesonSpinOp, spinSpin_eq_swap (by decide), h, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Spin one**: the vector mesons have the mass `m₁ + m₂ + (1/4) a/(m₁ m₂)`. -/
theorem mesonSpinOp_triplet (m₁ m₂ a : ℝ) {Φ : (Fin 2 → Fin 2) → ℂ}
    (h : ∀ s, Φ (s ∘ Equiv.swap 0 1) = Φ s) :
    mesonSpinOp m₁ m₂ a Φ = (m₁ + m₂ + 1 / 4 * a / (m₁ * m₂) : ℂ) • Φ := by
  funext s
  rw [mesonSpinOp, spinSpin_eq_swap (by decide), h, Pi.smul_apply, smul_eq_mul]
  ring

/-- **`(K* - K)/(ρ - π) = m/m_s`**: the splittings between the mesons with spin one (state `T`)
and spin zero (state `P`), with a strange quark and without. -/
theorem vector_sub_pseudoscalar_ratio (mn ms : ℝ) {a : ℝ} (ha : a ≠ 0)
    {P T : (Fin 2 → Fin 2) → ℂ} (hP : ∀ s, P (s ∘ Equiv.swap 0 1) = -P s) (hP0 : P ≠ 0)
    (hT : ∀ s, T (s ∘ Equiv.swap 0 1) = T s) (hT0 : T ≠ 0) {Kstar K ρ π : ℂ}
    (hKs : mesonSpinOp mn ms a T = Kstar • T) (hK : mesonSpinOp mn ms a P = K • P)
    (hρ : mesonSpinOp mn mn a T = ρ • T) (hπ : mesonSpinOp mn mn a P = π • P) :
    (Kstar - K) / (ρ - π) = mn / ms := by
  rw [smul_left_injective ℂ hT0 (hKs.symm.trans (mesonSpinOp_triplet mn ms a hT)),
    smul_left_injective ℂ hP0 (hK.symm.trans (mesonSpinOp_singlet mn ms a hP)),
    smul_left_injective ℂ hT0 (hρ.symm.trans (mesonSpinOp_triplet mn mn a hT)),
    smul_left_injective ℂ hP0 (hπ.symm.trans (mesonSpinOp_singlet mn mn a hP))]
  have h : ∀ x y : ℂ, (x + y + 1 / 4 * a / (x * y)) - (x + y - 3 / 4 * a / (x * y))
      = a / (x * y) := fun x y => by ring
  have ha' : (a : ℂ) ≠ 0 := ofReal_ne_zero.2 ha
  rw [h, h]
  rcases eq_or_ne (mn : ℂ) 0 with hn | hn
  · simp only [hn, zero_mul, div_zero, zero_div]
  field_simp

end PhysicsMath.ParticlePhysics.QuarkModel
