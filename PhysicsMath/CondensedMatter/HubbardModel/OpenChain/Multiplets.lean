module

public import PhysicsMath.CondensedMatter.HubbardModel.Spin
public import PhysicsMath.Mathematics.SectorMinimum

/-!
# Spin multiplets and the ground state of a Hamiltonian without a preferred direction of the spin

A Hamiltonian that commutes with the total spin has its levels in multiplets, and a multiplet of
the spin `j` has a member in every sector `(N_↑, N_↓)` with `|N_↑ - N_↓| ≤ 2j`. So if the ground
state of every sector is unique and has the spin `max (|N_↑ - N_↓| / 2) s`, then the ground states
for a given number of electrons form one multiplet of the spin `s`.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main definitions
- `siteOccupation S x`: the number of electrons of the basis state `S` at the site `x`

## Main results
- `exists_eigenvector_of_multiplet`: the ladder operators move a state to another sector
- `ground_multiplet`: the ground states of the shell form a multiplet of the spin `s`

## References
- E. H. Lieb, D. C. Mattis, *Theory of Ferromagnetism and the Ordering of Electronic Energy
  Levels*, Phys. Rev. 125, 164 (1962)
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.Mathematics

variable {N : ℕ}

/-- The number of electrons of the basis state `S` at the site `x`. -/
def siteOccupation (S : ModeSet N) (x : Fin N) : ℕ :=
  (if mode (x, 0) ∈ S then 1 else 0) + (if mode (x, 1) ∈ S then 1 else 0)

theorem siteDensity_eq_diagonal (x : Fin N) :
    siteDensity x = diagonal fun S : ModeSet N => (siteOccupation S x : ℂ) := by
  rw [siteDensity, density_eq_diagonal, density_eq_diagonal, diagonal_add]
  exact congrArg _ (funext fun S => by simp [siteOccupation])

/-! ### The ladder operators -/

theorem spinRaise_eq_add :
    (spinRaise : HubbardOp N) = electronSpin 0 + Complex.I • electronSpin 1 := by
  have h : Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℂ)
      = (2⁻¹ : ℂ) • pauliSigma 0 + Complex.I • (2⁻¹ : ℂ) • pauliSigma 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma] <;> ring_nf <;> rw [Complex.I_sq] <;> ring
  simp only [spinRaise, electronSpin, h, spinBilinear, dGamma, kronecker_add, kronecker_smul,
    Matrix.add_apply, Matrix.smul_apply, add_smul, smul_assoc, sum_add_distrib, smul_sum]

theorem spinLower_eq_sub :
    (spinLower : HubbardOp N) = electronSpin 0 - Complex.I • electronSpin 1 := by
  have h : Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : ℂ)
      = (2⁻¹ : ℂ) • pauliSigma 0 + (-Complex.I) • (2⁻¹ : ℂ) • pauliSigma 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma] <;> ring_nf <;> rw [Complex.I_sq] <;> ring
  rw [sub_eq_add_neg, ← neg_smul]
  simp only [spinLower, electronSpin, h, spinBilinear, dGamma, kronecker_add, kronecker_smul,
    Matrix.add_apply, Matrix.smul_apply, add_smul, smul_assoc, sum_add_distrib, smul_sum]

theorem commute_spinRaise {H : HubbardOp N} (h : ∀ a, Commute H (electronSpin a)) :
    Commute H spinRaise := by
  rw [spinRaise_eq_add]
  exact (h 0).add_right ((h 1).smul_right _)

theorem commute_spinLower {H : HubbardOp N} (h : ∀ a, Commute H (electronSpin a)) :
    Commute H spinLower := by
  rw [spinLower_eq_sub]
  exact (h 0).sub_right ((h 1).smul_right _)

theorem commute_electronSpinSq_of_spin {H : HubbardOp N} (h : ∀ a, Commute H (electronSpin a)) :
    Commute H (electronSpinSq N) :=
  Commute.sum_right _ _ _ fun a _ => (h a).mul_right (h a)

/-- `S⁺ S⁻ = S² - S^z S^z + S^z`. -/
theorem spinRaise_mul_spinLower_eq_electronSpinSq :
    (spinRaise : HubbardOp N) * spinLower
      = electronSpinSq N - electronSpin 2 * electronSpin 2 + electronSpin 2 := by
  rw [spinRaise_mul_spinLower, electronSpinSq_eq_lower_mul_raise]
  module

/-- A ladder operator changes `N_σ` by the `c` with `[N_σ, X] = c X`, and no site occupation. -/
private theorem ladder_apply_ne_zero {B : Matrix (Fin 2) (Fin 2) ℂ} {σ : Fin 2} {c : ℤ}
    (hB : Matrix.single σ σ 1 * B - B * Matrix.single σ σ 1 = (c : ℂ) • B)
    {S T : ModeSet N} (h : spinBilinear B S T ≠ 0) :
    ((spinSet S σ).card : ℤ) = (spinSet T σ).card + c ∧ siteOccupation S = siteOccupation T := by
  constructor
  · have h1 := spinBilinear_commutator (N := N) (Matrix.single σ σ 1) B
    rw [hB, spinBilinear_smul, ← spinNumber_eq_spinBilinear, spinNumber_eq_diagonal] at h1
    have h2 := congrFun (congrFun h1 S) T
    rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul,
      mul_comm (spinBilinear B S T), ← sub_mul] at h2
    have h3 := mul_right_cancel₀ h h2
    rw [sub_eq_iff_eq_add'] at h3
    exact_mod_cast h3
  · funext x
    have h1 := congrFun (congrFun (commute_siteDensity_spinBilinear x B).eq S) T
    rw [siteDensity_eq_diagonal, diagonal_mul, mul_diagonal, mul_comm (spinBilinear B S T)] at h1
    exact_mod_cast mul_right_cancel₀ h h1

theorem spinRaise_apply_ne_zero {S T : ModeSet N} (h : (spinRaise : HubbardOp N) S T ≠ 0) :
    (spinSet S 0).card = (spinSet T 0).card + 1 ∧ (spinSet T 1).card = (spinSet S 1).card + 1 ∧
      siteOccupation S = siteOccupation T := by
  obtain ⟨h0, hocc⟩ := ladder_apply_ne_zero (σ := 0) (c := 1)
    (B := Matrix.single 0 1 1) (by ext i j; fin_cases i <;> fin_cases j <;> simp) h
  obtain ⟨h1, -⟩ := ladder_apply_ne_zero (σ := 1) (c := -1)
    (B := Matrix.single 0 1 1) (by ext i j; fin_cases i <;> fin_cases j <;> simp) h
  exact ⟨by omega, by omega, hocc⟩

theorem spinLower_apply_ne_zero {S T : ModeSet N} (h : (spinLower : HubbardOp N) S T ≠ 0) :
    (spinSet T 0).card = (spinSet S 0).card + 1 ∧ (spinSet S 1).card = (spinSet T 1).card + 1 ∧
      siteOccupation S = siteOccupation T := by
  obtain ⟨h0, hocc⟩ := ladder_apply_ne_zero (σ := 0) (c := -1)
    (B := Matrix.single 1 0 1) (by ext i j; fin_cases i <;> fin_cases j <;> simp) h
  obtain ⟨h1, -⟩ := ladder_apply_ne_zero (σ := 1) (c := 1)
    (B := Matrix.single 1 0 1) (by ext i j; fin_cases i <;> fin_cases j <;> simp) h
  exact ⟨by omega, by omega, hocc⟩

/-! ### Sectors -/

/-- The basis states with `a` up and `b` down electrons whose site occupations satisfy `P`. -/
def SpinSector (P : (Fin N → ℕ) → Prop) (a b : ℕ) (S : ModeSet N) : Prop :=
  (spinSet S 0).card = a ∧ (spinSet S 1).card = b ∧ P (siteOccupation S)

/-- The basis states with `n` electrons whose site occupations satisfy `P`. -/
def SpinShell (P : (Fin N → ℕ) → Prop) (n : ℕ) (S : ModeSet N) : Prop :=
  S.card = n ∧ P (siteOccupation S)

variable {P : (Fin N → ℕ) → Prop} {H : HubbardOp N} {a b n : ℕ} {ψ : ModeSet N → ℂ} {E j : ℝ}

theorem SpinSector.shell {S : ModeSet N} (h : SpinSector P a b S) : SpinShell P (a + b) S :=
  ⟨by rw [card_eq_card_spinSet, h.1, h.2.1], h.2.2⟩

theorem _root_.PhysicsMath.Mathematics.IsSupported.shell (h : IsSupported (SpinSector P a b) ψ)
    (hn : a + b = n) : IsSupported (SpinShell P n) ψ :=
  fun S hS => h S fun h' => hS (hn ▸ h'.shell)

/-- An eigenvector of `H` and `S²` in the sector `(a, b)`. -/
structure IsSpinState (H : HubbardOp N) (P : (Fin N → ℕ) → Prop) (a b : ℕ) (E j : ℝ)
    (ψ : ModeSet N → ℂ) : Prop where
  /-- The state is not zero. -/
  ne_zero : ψ ≠ 0
  /-- It has `a` up and `b` down electrons. -/
  supported : IsSupported (SpinSector P a b) ψ
  /-- It has the energy `E`. -/
  energy : H *ᵥ ψ = (E : ℂ) • ψ
  /-- It has the total spin `j`. -/
  spin : electronSpinSq N *ᵥ ψ = ((j : ℂ) * (j + 1)) • ψ

private theorem isSupported_ladder {X : HubbardOp N} {a' b' : ℕ}
    (hX : ∀ S T, X S T ≠ 0 → SpinSector P a b T → SpinSector P a' b' S)
    (hψ : IsSupported (SpinSector P a b) ψ) : IsSupported (SpinSector P a' b') (X *ᵥ ψ) := by
  intro S hS
  simp only [mulVec, dotProduct]
  refine sum_eq_zero fun T _ => ?_
  by_cases hT : SpinSector P a b T
  · rw [not_ne_iff.1 fun h => hS (hX S T h hT), zero_mul]
  · rw [hψ T hT, mul_zero]

private theorem IsSpinState.lower (h : IsSpinState H P (a + 1) b E j ψ)
    (hc : ∀ i, Commute H (electronSpin i)) (hj : -j < ((a + 1 : ℕ) - b : ℝ) / 2)
    (hj' : ((a + 1 : ℕ) - b : ℝ) / 2 ≤ j) :
    IsSpinState H P a (b + 1) E j (spinLower *ᵥ ψ) := by
  set m : ℝ := ((a + 1 : ℕ) - b : ℝ) / 2 with hm
  have hz : electronSpin 2 *ᵥ ψ = (m : ℂ) • ψ := by
    rw [electronSpin_two_mulVec_of_sector (a := a + 1) (b := b)
      fun S hS => h.supported S fun h' => hS ⟨h'.1, h'.2.1⟩, hm]
    congr 1
    push_cast
    ring
  refine ⟨fun h0 => ?_, ?_, ?_, ?_⟩
  · have h1 : (spinRaise * spinLower : HubbardOp N) *ᵥ ψ
        = (((j + m) * (j - m + 1) : ℝ) : ℂ) • ψ := by
      rw [spinRaise_mul_spinLower_eq_electronSpinSq, add_mulVec, sub_mulVec, ← mulVec_mulVec, hz,
        mulVec_smul, hz, h.spin, smul_smul, ← sub_smul, ← add_smul]
      congr 1
      push_cast
      ring
    rw [← mulVec_mulVec, h0, mulVec_zero, eq_comm, smul_eq_zero, Complex.ofReal_eq_zero] at h1
    refine h1.elim (fun h2 => ?_) h.ne_zero
    exact (mul_pos (by linarith) (by linarith : 0 < j - m + 1)).ne' h2
  · refine isSupported_ladder (fun S T hX hT => ?_) h.supported
    obtain ⟨h0, h1, hocc⟩ := spinLower_apply_ne_zero hX
    obtain ⟨ha, hb, hP⟩ := hT
    exact ⟨by omega, by omega, hocc ▸ hP⟩
  · rw [mulVec_mulVec, (commute_spinLower hc).eq, ← mulVec_mulVec, h.energy, mulVec_smul]
  · rw [mulVec_mulVec, commute_electronSpinSq_spinLower.eq, ← mulVec_mulVec, h.spin, mulVec_smul]

private theorem IsSpinState.raise (h : IsSpinState H P a (b + 1) E j ψ)
    (hc : ∀ i, Commute H (electronSpin i)) (hj : -j ≤ ((a : ℝ) - (b + 1 : ℕ)) / 2)
    (hj' : ((a : ℝ) - (b + 1 : ℕ)) / 2 < j) :
    IsSpinState H P (a + 1) b E j (spinRaise *ᵥ ψ) := by
  set m : ℝ := ((a : ℝ) - (b + 1 : ℕ)) / 2 with hm
  have hz : electronSpin 2 *ᵥ ψ = (m : ℂ) • ψ := by
    rw [electronSpin_two_mulVec_of_sector (a := a) (b := b + 1)
      fun S hS => h.supported S fun h' => hS ⟨h'.1, h'.2.1⟩, hm]
    congr 1
    push_cast
    ring
  refine ⟨fun h0 => ?_, ?_, ?_, ?_⟩
  · have h1 : (spinLower * spinRaise : HubbardOp N) *ᵥ ψ
        = (((j - m) * (j + m + 1) : ℝ) : ℂ) • ψ := by
      have e : (spinLower * spinRaise : HubbardOp N)
          = electronSpinSq N - electronSpin 2 * electronSpin 2 - electronSpin 2 := by
        rw [electronSpinSq_eq_lower_mul_raise]
        abel
      rw [e, sub_mulVec, sub_mulVec, ← mulVec_mulVec, hz, mulVec_smul, hz, h.spin, smul_smul,
        ← sub_smul, ← sub_smul]
      congr 1
      push_cast
      ring
    rw [← mulVec_mulVec, h0, mulVec_zero, eq_comm, smul_eq_zero, Complex.ofReal_eq_zero] at h1
    refine h1.elim (fun h2 => ?_) h.ne_zero
    exact (mul_pos (by linarith) (by linarith : 0 < j + m + 1)).ne' h2
  · refine isSupported_ladder (fun S T hX hT => ?_) h.supported
    obtain ⟨h0, h1, hocc⟩ := spinRaise_apply_ne_zero hX
    obtain ⟨ha, hb, hP⟩ := hT
    exact ⟨by omega, by omega, hocc ▸ hP⟩
  · rw [mulVec_mulVec, (commute_spinRaise hc).eq, ← mulVec_mulVec, h.energy, mulVec_smul]
  · have hS : Commute (electronSpinSq N) spinRaise :=
      commute_spinRaise fun i => commute_electronSpinSq_electronSpin i
    rw [mulVec_mulVec, hS.eq, ← mulVec_mulVec, h.spin, mulVec_smul]

/-- **A multiplet of the spin `j` has a member in every sector with `|N_↑ - N_↓| ≤ 2j`.** -/
theorem exists_eigenvector_of_multiplet (hc : ∀ i, Commute H (electronSpin i))
    (h : IsSpinState H P a b E j ψ) (hab : |(a : ℝ) - b| ≤ 2 * j) {a' b' : ℕ}
    (hn : a' + b' = a + b) (hab' : |(a' : ℝ) - b'| ≤ 2 * j) :
    ∃ φ, IsSpinState H P a' b' E j φ := by
  rw [abs_le] at hab hab'
  have hn' : (a' : ℝ) + b' = a + b := by exact_mod_cast hn
  rcases le_total a' a with hle | hle
  · -- lower `a - a'` times
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain rfl : b' = b + k := by omega
    push_cast at hab hab'
    clear hn hn' hle
    induction k generalizing b ψ with
    | zero => exact ⟨ψ, h⟩
    | succ k ih =>
      push_cast at hab hab'
      have h1 := IsSpinState.lower (a := a' + k) (b := b) h hc (by push_cast; linarith)
        (by push_cast; linarith)
      obtain ⟨φ, hφ⟩ := ih h1 (by push_cast; constructor <;> linarith)
        (by push_cast; constructor <;> linarith)
      exact ⟨φ, by rwa [show b + (k + 1) = b + 1 + k by omega]⟩
  · -- raise `a' - a` times
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
    obtain rfl : b = b' + k := by omega
    push_cast at hab hab'
    clear hn hn' hle
    induction k generalizing a ψ with
    | zero => exact ⟨ψ, h⟩
    | succ k ih =>
      push_cast at hab hab'
      have h1 := IsSpinState.raise (a := a) (b := b' + k) h hc (by push_cast; linarith)
        (by push_cast; linarith)
      obtain ⟨φ, hφ⟩ := ih h1 (by push_cast; constructor <;> linarith)
        (by push_cast; constructor <;> linarith)
      exact ⟨φ, by rwa [show a + (k + 1) = a + 1 + k by omega]⟩

/-! ### The ground state of a shell -/

/-- Which sectors of `n` electrons have `|N_↑ - N_↓| ≤ m`. -/
theorem abs_sub_natCast_le_iff {a n m : ℕ} (h : a ≤ n) :
    |(a : ℝ) - (n - a : ℕ)| ≤ m ↔ 2 * a ≤ n + m ∧ n ≤ 2 * a + m := by
  rw [abs_le, Nat.cast_sub h]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : (2 * a : ℝ) ≤ n + m := by linarith
    have h4 : (n : ℝ) ≤ 2 * a + m := by linarith
    exact ⟨by exact_mod_cast h3, by exact_mod_cast h4⟩
  · rintro ⟨h1, h2⟩
    have h3 : (2 * a : ℝ) ≤ n + m := by exact_mod_cast h1
    have h4 : (n : ℝ) ≤ 2 * a + m := by exact_mod_cast h2
    constructor <;> linarith

/-! ### The parts of a vector with a given number of up electrons -/

/-- The part of `φ` on the basis states with `a` up electrons. -/
private def upPart (φ : ModeSet N → ℂ) (a : ℕ) : ModeSet N → ℂ :=
  fun S => if (spinSet S 0).card = a then φ S else 0

private theorem isSupported_upPart {φ : ModeSet N → ℂ} (hφ : IsSupported (SpinShell P n) φ)
    (a : ℕ) : IsSupported (SpinSector P a (n - a)) (upPart φ a) := by
  intro S hS
  by_cases h : (spinSet S 0).card = a
  · refine (ite_eq_left h).trans (hφ S fun h' => hS ⟨h, ?_, h'.2⟩)
    have := card_eq_card_spinSet S
    rw [h'.1] at this
    omega
  · exact ite_eq_right h

private theorem sum_upPart {φ : ModeSet N → ℂ} (hφ : IsSupported (SpinShell P n) φ) :
    ∑ a ∈ range (n + 1), upPart φ a = φ := by
  funext S
  rw [Finset.sum_apply]
  simp only [upPart]
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  refine (hφ S fun h' => h (mem_range.2 ?_)).symm
  have := card_eq_card_spinSet S
  rw [h'.1] at this
  omega

private theorem exists_sector_of_upPart_ne_zero {φ : ModeSet N → ℂ}
    (hφ : IsSupported (SpinShell P n) φ) {a : ℕ} (h : upPart φ a ≠ 0) :
    ∃ S, SpinSector P a (n - a) S := by
  obtain ⟨S, hS⟩ := Function.ne_iff.1 h
  exact ⟨S, not_not.1 fun h => hS (isSupported_upPart hφ a S h)⟩

/-- A sector other than that of `ψ₀`, whose ground state has the spin `max (|a - b| / 2) s`, does
not lie below it, and reaches its energy only if `|a - b| ≤ 2s`. -/
private theorem le_of_sector_ground (hc : ∀ i, Commute H (electronSpin i)) {a₀ b₀ : ℕ} {s E₀ : ℝ}
    {ψ₀ : ModeSet N → ℂ} (hE₀ : IsLeastEnergy H (SpinSector P a₀ b₀) E₀)
    (hψ₀ : IsSpinState H P a₀ b₀ E₀ s ψ₀)
    (huniq₀ : ∀ φ, IsSupported (SpinSector P a₀ b₀) φ → H *ᵥ φ = (E₀ : ℂ) • φ →
      ∃ c : ℂ, φ = c • ψ₀)
    (hs0 : 0 ≤ s) (hs₀ : |(a₀ : ℝ) - b₀| ≤ 2 * s) (hab : a₀ + b₀ = a + b)
    (hψ : IsSpinState H P a b E (max (|(a : ℝ) - b| / 2) s) ψ) :
    E₀ ≤ E ∧ (E = E₀ → |(a : ℝ) - b| ≤ 2 * s) := by
  set j := max (|(a : ℝ) - b| / 2) s with hj
  have hja : |(a : ℝ) - b| ≤ 2 * j := by
    have := le_max_left (|(a : ℝ) - b| / 2) s
    linarith
  have hj₀ : |(a₀ : ℝ) - b₀| ≤ 2 * j :=
    hs₀.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
  obtain ⟨φ, hφ⟩ := exists_eigenvector_of_multiplet hc hψ hja hab hj₀
  refine ⟨hE₀.le_of_eigenvector hφ.supported hφ.ne_zero hφ.energy, fun hEE => ?_⟩
  obtain ⟨c, hcφ⟩ := huniq₀ φ hφ.supported (hEE ▸ hφ.energy)
  have hjs : (j : ℂ) * (j + 1) = (s : ℂ) * (s + 1) := by
    have h1 := hφ.spin
    rw [hcφ, mulVec_smul, hψ₀.spin, smul_comm] at h1
    rw [← hcφ] at h1
    have h2 : ((s : ℂ) * (s + 1) - (j : ℂ) * (j + 1)) • φ = 0 := by
      rw [sub_smul, ← h1, hcφ, smul_comm, sub_self]
    exact (sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right hφ.ne_zero)).symm
  have hjs' : j * (j + 1) = s * (s + 1) := by exact_mod_cast hjs
  have hsj : s ≤ j := le_max_right _ _
  have : j = s := by nlinarith
  rwa [this] at hja

/-- **The ground states form one multiplet.** Let `H` conserve the numbers of electrons and commute
with the total spin. Suppose that in every sector `(a, b)` of `n` electrons the ground state
`ψ a` is unique and has the spin `max (|a - b| / 2) s`. Then the lowest energy of the shell is that
of the sector `|a - b| ≤ 1`, every ground state has the spin `s`, and the ground states are
combinations of the `ψ a` with `|a - b| ≤ 2s`. -/
theorem ground_multiplet (hH : H.IsHermitian) (hc : ∀ i, Commute H (electronSpin i))
    (hN : ∀ S T, H S T ≠ 0 → (spinSet S 0).card = (spinSet T 0).card
      ∧ (spinSet S 1).card = (spinSet T 1).card ∧ (P (siteOccupation S) ↔ P (siteOccupation T)))
    {s : ℝ} (hs : ((n % 2 : ℕ) : ℝ) / 2 ≤ s) (hne : ∃ S, SpinSector P ((n + 1) / 2) (n / 2) S)
    (hsec : ∀ a b : ℕ, a + b = n → (∃ S, SpinSector P a b S) → ∃ (E : ℝ) (ψ : ModeSet N → ℂ),
      IsLeastEnergy H (SpinSector P a b) E ∧ IsSpinState H P a b E (max (|(a : ℝ) - b| / 2) s) ψ ∧
      ∀ φ, IsSupported (SpinSector P a b) φ → H *ᵥ φ = (E : ℂ) • φ → ∃ c : ℂ, φ = c • ψ) :
    ∃ (E : ℝ) (ψ : ℕ → ModeSet N → ℂ), IsLeastEnergy H (SpinShell P n) E ∧
      (∀ a ≤ n, |(a : ℝ) - (n - a : ℕ)| ≤ 2 * s → IsSpinState H P a (n - a) E s (ψ a)) ∧
      ∀ φ, IsSupported (SpinShell P n) φ → H *ᵥ φ = (E : ℂ) • φ →
        ∃ c : ℕ → ℂ, φ = ∑ a ∈ (range (n + 1)).filter
          (fun a : ℕ => |(a : ℝ) - (n - a : ℕ)| ≤ 2 * s), c a • ψ a := by
  classical
  set a₀ := (n + 1) / 2 with ha₀
  have hb₀ : n - a₀ = n / 2 := by omega
  have hsum₀ : a₀ + n / 2 = n := by omega
  have h01 : |(a₀ : ℝ) - (n / 2 : ℕ)| = ((n % 2 : ℕ) : ℝ) := by
    have : a₀ = n / 2 + n % 2 := by omega
    rw [this]
    push_cast
    rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg _)]
  have hs₀ : |(a₀ : ℝ) - (n / 2 : ℕ)| ≤ 2 * s := by
    rw [h01]
    linarith
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have hmax₀ : max (|(a₀ : ℝ) - (n / 2 : ℕ)| / 2) s = s := max_eq_right (by rw [h01]; exact hs)
  obtain ⟨E₀, ψ₀, hE₀, hψ₀, huniq₀⟩ := hsec a₀ (n / 2) hsum₀ hne
  rw [hmax₀] at hψ₀
  -- every other sector lies higher, unless it contains a member of the multiplet
  have key : ∀ a b, a + b = n → ∀ E ψ,
      IsSpinState H P a b E (max (|(a : ℝ) - b| / 2) s) ψ →
      E₀ ≤ E ∧ (E = E₀ → |(a : ℝ) - b| ≤ 2 * s) := fun a b hab E ψ hψ =>
    le_of_sector_ground hc hE₀ hψ₀ huniq₀ hs0 hs₀ (hsum₀.trans hab.symm) hψ
  -- the members of the multiplet are the ground states of their sectors
  have hmem : ∀ a ≤ n, |(a : ℝ) - (n - a : ℕ)| ≤ 2 * s →
      ∃ ψ, IsSpinState H P a (n - a) E₀ s ψ ∧
        ∀ φ, IsSupported (SpinSector P a (n - a)) φ → H *ᵥ φ = (E₀ : ℂ) • φ →
          ∃ c : ℂ, φ = c • ψ := by
    intro a ha has
    obtain ⟨φ, hφ⟩ := exists_eigenvector_of_multiplet hc hψ₀ hs₀ (a' := a) (b' := n - a)
      (by omega) has
    have hnonempty : ∃ S, SpinSector P a (n - a) S := by
      obtain ⟨S, hS⟩ := Function.ne_iff.1 hφ.ne_zero
      exact ⟨S, not_not.1 fun h => hS (hφ.supported S h)⟩
    obtain ⟨E, ψ, hE, hψ, huniq⟩ := hsec a (n - a) (by omega) hnonempty
    have hEE : E = E₀ := by
      exact le_antisymm (hE.le_of_eigenvector hφ.supported hφ.ne_zero hφ.energy)
        (key a (n - a) (by omega) E ψ hψ).1
    rw [max_eq_right (by linarith), hEE] at hψ
    exact ⟨ψ, hψ, hEE ▸ huniq⟩
  have hex : ∀ a, ∃ ψ : ModeSet N → ℂ, a ≤ n → |(a : ℝ) - (n - a : ℕ)| ≤ 2 * s →
      IsSpinState H P a (n - a) E₀ s ψ ∧
        ∀ φ, IsSupported (SpinSector P a (n - a)) φ → H *ᵥ φ = (E₀ : ℂ) • φ →
          ∃ c : ℂ, φ = c • ψ := by
    intro a
    by_cases h : a ≤ n ∧ |(a : ℝ) - (n - a : ℕ)| ≤ 2 * s
    · obtain ⟨ψ, hψ⟩ := hmem a h.1 h.2
      exact ⟨ψ, fun _ _ => hψ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose ψ hψ using hex
  have hpartE : ∀ φ (E : ℝ), H *ᵥ φ = (E : ℂ) • φ → ∀ a,
      H *ᵥ upPart φ a = (E : ℂ) • upPart φ a :=
    fun φ E h a => mulVec_ite_eq_smul_of_iff (fun S T hT => by rw [(hN S T hT).1]) h
  have hshell : PreservesSupport (SpinShell P n) H := by
    intro S T hT hS
    by_contra h
    obtain ⟨h0, h1, hP⟩ := hN S T h
    refine hS ⟨?_, hP.2 hT.2⟩
    rw [card_eq_card_spinSet, h0, h1, ← card_eq_card_spinSet, hT.1]
  -- the lowest energy of the shell
  have hleast : IsLeastEnergy H (SpinShell P n) E₀ := by
    have hψ₀shell : IsSupported (SpinShell P n) ψ₀ := fun S hS =>
      hψ₀.supported S fun h => hS (hsum₀ ▸ h.shell)
    have hSne : ∃ S, SpinShell P n S := by
      obtain ⟨S, hS⟩ := hne
      exact ⟨S, hsum₀ ▸ hS.shell⟩
    obtain ⟨E, hE⟩ := exists_isLeastEnergy hH hshell hSne
    obtain ⟨φ, hφ0, hφs, hφ⟩ := hE.exists_eigenvector
    have h1 : E ≤ E₀ := hE.le_of_eigenvector hψ₀shell hψ₀.ne_zero hψ₀.energy
    have h2 : E₀ ≤ E := by
      obtain ⟨a, ha, hpa⟩ : ∃ a ∈ range (n + 1), upPart φ a ≠ 0 := by
        by_contra h
        push Not at h
        exact hφ0 ((sum_upPart hφs).symm.trans (sum_eq_zero h))
      rw [mem_range] at ha
      have hnonempty := exists_sector_of_upPart_ne_zero hφs hpa
      obtain ⟨Ea, ψa, hEa, hψa, -⟩ := hsec a (n - a) (by omega) hnonempty
      exact (key a (n - a) (by omega) Ea ψa hψa).1.trans
        (hEa.le_of_eigenvector (isSupported_upPart hφs a) hpa (hpartE φ E hφ a))
    exact le_antisymm h1 h2 ▸ hE
  refine ⟨E₀, ψ, hleast, fun a ha has => (hψ a ha has).1, fun φ hφs hφ => ?_⟩
  have hc' : ∀ a, ∃ c : ℂ, a ∈ (range (n + 1)).filter
      (fun a : ℕ => |(a : ℝ) - (n - a : ℕ)| ≤ 2 * s) → upPart φ a = c • ψ a := by
    intro a
    by_cases h : a ∈ (range (n + 1)).filter fun a : ℕ => |(a : ℝ) - (n - a : ℕ)| ≤ 2 * s
    · have h' := mem_filter.1 h
      rw [mem_range] at h'
      obtain ⟨c, hcc⟩ := (hψ a (by omega) h'.2).2 _ (isSupported_upPart hφs a) (hpartE φ E₀ hφ a)
      exact ⟨c, fun _ => hcc⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose c hc' using hc'
  refine ⟨c, ?_⟩
  rw [sum_congr rfl fun a ha => (hc' a ha).symm, sum_filter_of_ne]
  · exact (sum_upPart hφs).symm
  intro a ha hpa
  rw [mem_range] at ha
  obtain ⟨Ea, ψa, hEa, hψa, -⟩ :=
    hsec a (n - a) (by omega) (exists_sector_of_upPart_ne_zero hφs hpa)
  have hk := key a (n - a) (by omega) Ea ψa hψa
  exact hk.2 (le_antisymm (hEa.le_of_eigenvector (isSupported_upPart hφs a) hpa
    (hpartE φ E₀ hφ a)) hk.1)

/-! ### The smallest multiplets

The conclusion of `ground_multiplet` for the spins `0`, `1/2` and `1`. -/

/-- The sectors of `n` electrons that a multiplet of the spin `j` reaches. -/
private theorem filter_multiplet {n m : ℕ} {s : ℝ} (hs : 2 * s = m) (A : Finset ℕ)
    (hA : ∀ a, a ∈ A ↔ a ≤ n ∧ 2 * a ≤ n + m ∧ n ≤ 2 * a + m) :
    ((range (n + 1)).filter fun a : ℕ => |(a : ℝ) - (n - a : ℕ)| ≤ 2 * s) = A := by
  ext a
  rw [mem_filter, mem_range, hA, Nat.lt_succ_iff, hs]
  exact and_congr_right fun ha => abs_sub_natCast_le_iff ha

variable {ψ : ℕ → ModeSet N → ℂ} {s : ℝ} {k : ℕ}

private theorem multiplet_members {m : ℕ} (hs : 2 * s = m)
    (hψ : ∀ a ≤ n, |(a : ℝ) - (n - a : ℕ)| ≤ 2 * s → IsSpinState H P a (n - a) E s (ψ a))
    {a b : ℕ} (hab : a + b = n) (h1 : a ≤ b + m) (h2 : b ≤ a + m) :
    IsSpinState H P a b E s (ψ a) := by
  have := hψ a (by omega) (by
    rw [hs]
    exact (abs_sub_natCast_le_iff (by omega)).2 (by omega))
  rwa [show n - a = b by omega] at this

/-- A singlet multiplet of `2k` electrons is one state. -/
theorem singlet_of_multiplet (hs : s = 0)
    (hψ : ∀ a ≤ 2 * k, |(a : ℝ) - (2 * k - a : ℕ)| ≤ 2 * s →
      IsSpinState H P a (2 * k - a) E s (ψ a))
    (hdec : ∀ φ, IsSupported (SpinShell P (2 * k)) φ → H *ᵥ φ = (E : ℂ) • φ →
      ∃ c : ℕ → ℂ, φ = ∑ a ∈ (range (2 * k + 1)).filter
        (fun a : ℕ => |(a : ℝ) - (2 * k - a : ℕ)| ≤ 2 * s), c a • ψ a) :
    IsSpinState H P k k E 0 (ψ k)
      ∧ ∀ φ, IsSupported (SpinShell P (2 * k)) φ → H *ᵥ φ = (E : ℂ) • φ →
          ∃ c : ℂ, φ = c • ψ k := by
  have h2s : 2 * s = (0 : ℕ) := by rw [hs, mul_zero, Nat.cast_zero]
  have h := multiplet_members (a := k) (b := k) h2s hψ (by omega) le_rfl le_rfl
  rw [hs] at h
  refine ⟨h, fun φ hφs hφ => ?_⟩
  obtain ⟨c, hc⟩ := hdec φ hφs hφ
  rw [filter_multiplet h2s {k} fun a => by rw [mem_singleton]; omega, sum_singleton] at hc
  exact ⟨c k, hc⟩

/-- A doublet of `2k + 1` electrons consists of two states. -/
theorem doublet_of_multiplet (hs : s = 1 / 2)
    (hψ : ∀ a ≤ 2 * k + 1, |(a : ℝ) - (2 * k + 1 - a : ℕ)| ≤ 2 * s →
      IsSpinState H P a (2 * k + 1 - a) E s (ψ a))
    (hdec : ∀ φ, IsSupported (SpinShell P (2 * k + 1)) φ → H *ᵥ φ = (E : ℂ) • φ →
      ∃ c : ℕ → ℂ, φ = ∑ a ∈ (range (2 * k + 1 + 1)).filter
        (fun a : ℕ => |(a : ℝ) - (2 * k + 1 - a : ℕ)| ≤ 2 * s), c a • ψ a) :
    IsSpinState H P (k + 1) k E (1 / 2) (ψ (k + 1)) ∧ IsSpinState H P k (k + 1) E (1 / 2) (ψ k)
      ∧ ∀ φ, IsSupported (SpinShell P (2 * k + 1)) φ → H *ᵥ φ = (E : ℂ) • φ →
          ∃ c d : ℂ, φ = c • ψ (k + 1) + d • ψ k := by
  have h2s : 2 * s = (1 : ℕ) := by rw [hs, mul_one_div_cancel two_ne_zero, Nat.cast_one]
  have h := multiplet_members (a := k + 1) (b := k) h2s hψ (by omega) le_rfl (by omega)
  have h' := multiplet_members (a := k) (b := k + 1) h2s hψ (by omega) (by omega) le_rfl
  rw [hs] at h h'
  refine ⟨h, h', fun φ hφs hφ => ?_⟩
  obtain ⟨c, hc⟩ := hdec φ hφs hφ
  rw [filter_multiplet h2s {k + 1, k} fun a => by rw [mem_insert, mem_singleton]; omega,
    sum_pair (by omega)] at hc
  exact ⟨c (k + 1), c k, hc⟩

/-- A triplet of `2k + 2` electrons consists of three states. -/
theorem triplet_of_multiplet (hs : s = 1)
    (hψ : ∀ a ≤ 2 * k + 2, |(a : ℝ) - (2 * k + 2 - a : ℕ)| ≤ 2 * s →
      IsSpinState H P a (2 * k + 2 - a) E s (ψ a))
    (hdec : ∀ φ, IsSupported (SpinShell P (2 * k + 2)) φ → H *ᵥ φ = (E : ℂ) • φ →
      ∃ c : ℕ → ℂ, φ = ∑ a ∈ (range (2 * k + 2 + 1)).filter
        (fun a : ℕ => |(a : ℝ) - (2 * k + 2 - a : ℕ)| ≤ 2 * s), c a • ψ a) :
    IsSpinState H P (k + 2) k E 1 (ψ (k + 2)) ∧ IsSpinState H P (k + 1) (k + 1) E 1 (ψ (k + 1))
      ∧ IsSpinState H P k (k + 2) E 1 (ψ k)
      ∧ ∀ φ, IsSupported (SpinShell P (2 * k + 2)) φ → H *ᵥ φ = (E : ℂ) • φ →
          ∃ x y z : ℂ, φ = x • ψ (k + 2) + y • ψ (k + 1) + z • ψ k := by
  have h2s : 2 * s = (2 : ℕ) := by rw [hs, mul_one, Nat.cast_two]
  have h := multiplet_members (a := k + 2) (b := k) h2s hψ (by omega) le_rfl (by omega)
  have h' := multiplet_members (a := k + 1) (b := k + 1) h2s hψ (by omega) (by omega) (by omega)
  have h'' := multiplet_members (a := k) (b := k + 2) h2s hψ (by omega) (by omega) le_rfl
  rw [hs] at h h' h''
  refine ⟨h, h', h'', fun φ hφs hφ => ?_⟩
  obtain ⟨c, hc⟩ := hdec φ hφs hφ
  rw [filter_multiplet h2s {k + 2, k + 1, k} fun a => by
      rw [mem_insert, mem_insert, mem_singleton]; omega,
    sum_insert (by simp), sum_pair (by omega), ← add_assoc] at hc
  exact ⟨c (k + 2), c (k + 1), c k, hc⟩

end PhysicsMath.CondensedMatter.HubbardModel
