module

public import PhysicsMath.CondensedMatter.HubbardModel.OpenChain.LiebMattis

/-!
# The exchange between an impurity spin and an electron at the first site of a chain

The impurity is the site `0`, which holds exactly one electron and takes no part in the hopping;
the sites `1, 2, …` are an open chain of electrons. The exchange is `J S_0 · S_1`, with `S_x` the
spin of the electrons at the site `x`. It commutes with the total spin. Its off-diagonal part
`(J/2)(S_0^+ S_1^- + h.c.)` exchanges the spins of the two sites, and because
`c†_{0↑} c_{0↓} c†_{1↓} c_{1↑} = -(c†_{0↑} c_{1↑})(c†_{1↓} c_{0↓})` it has the matrix element `-J/2`
in the ordering with all up electrons first.

## Physical assumptions
Those of `HubbardModel/Basic.lean`. The coupling `J S_0 · S_1` of the impurity spin to the spin of
the electrons at one site is an input that describes the system.

## Main definitions
- `siteSpin x i`: the component `i` of the spin of the electrons at the site `x`
- `exchange x y`: `S_x · S_y`

## Main results
- `commute_exchange_electronSpin`
- `exchange_eq_flip`: `S_x · S_y = (S_x^+ S_y^- + S_x^- S_y^+)/2 + S_x^z S_y^z`
- `flip_mulVec_occupationKet`: the exchange of two spins has no sign among occupation states
- `exchangeSign_swap_first`: its sign in the ordering with all up electrons first

## References
- D. C. Mattis, *Symmetry of Ground State in a Dilute Magnetic Metal Alloy*, Phys. Rev. Lett. 19,
  1478 (1967)
-/

@[expose] public section

open Matrix Finset
open scoped Kronecker

namespace PhysicsMath.CondensedMatter.KondoEffect

open PhysicsMath.CondensedMatter.HubbardModel PhysicsMath.CondensedMatter.TopologicalChains
open PhysicsMath.Mathematics

variable {N : ℕ}

/-- `∑_{στ} C_στ c†_{xσ} c_{xτ}`: the spin matrix `C` at the site `x`. -/
def siteBilinear (x : Fin N) (C : Matrix (Fin 2) (Fin 2) ℂ) : HubbardOp N :=
  dGamma electron (Matrix.single x x (1 : ℂ) ⊗ₖ C)

/-- The component `i` of the spin of the electrons at the site `x`. -/
noncomputable def siteSpin (x : Fin N) (i : Fin 3) : HubbardOp N :=
  siteBilinear x ((2⁻¹ : ℂ) • pauliSigma i)

/-- The **exchange** `S_x · S_y`. -/
noncomputable def exchange (x y : Fin N) : HubbardOp N := ∑ i, siteSpin x i * siteSpin y i

theorem siteBilinear_add (x : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteBilinear x (A + B) = siteBilinear x A + siteBilinear x B := by
  simp only [siteBilinear, dGamma, kronecker_add, Matrix.add_apply, add_smul, sum_add_distrib]

theorem siteBilinear_smul (x : Fin N) (c : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    siteBilinear x (c • B) = c • siteBilinear x B := by
  simp only [siteBilinear, dGamma, kronecker_smul, Matrix.smul_apply, smul_sum, smul_smul,
    smul_eq_mul]

theorem siteBilinear_single (x : Fin N) (σ τ : Fin 2) :
    siteBilinear x (Matrix.single σ τ 1) = (electron (x, σ))ᴴ * electron (x, τ) := by
  rw [siteBilinear, dGamma, sum_eq_single (x, σ)]
  · rw [sum_eq_single (x, τ)]
    · simp
    · rintro ⟨y, ρ⟩ _ hq
      by_cases h : x = y
      · have : τ ≠ ρ := fun e => hq (by rw [h, e])
        simp [h, this]
      · simp [h]
    · simp
  · rintro ⟨y, ρ⟩ _ hq
    refine sum_eq_zero fun q _ => ?_
    by_cases h : x = y
    · have : σ ≠ ρ := fun e => hq (by rw [h, e])
      simp [h, this]
    · simp [h]
  · simp

theorem conjTranspose_siteBilinear (x : Fin N) (C : Matrix (Fin 2) (Fin 2) ℂ) :
    (siteBilinear x C)ᴴ = siteBilinear x Cᴴ := by
  rw [siteBilinear, conjTranspose_dGamma, conjTranspose_kronecker, conjTranspose_single, star_one,
    siteBilinear]

theorem commute_siteBilinear {x y : Fin N} (h : x ≠ y) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Commute (siteBilinear x A) (siteBilinear y B) := by
  refine isAnticommuting_electron.commute_dGamma ?_
  rw [commute_iff_eq, ← mul_kronecker_mul, ← mul_kronecker_mul,
    single_mul_single_of_ne 1 x x y h, single_mul_single_of_ne 1 y y x h.symm,
    zero_kronecker, zero_kronecker]

theorem isHermitian_exchange {x y : Fin N} (h : x ≠ y) : (exchange x y).IsHermitian := by
  rw [IsHermitian, exchange, conjTranspose_sum]
  refine sum_congr rfl fun i _ => ?_
  have hs : ∀ z : Fin N, (siteSpin z i)ᴴ = siteSpin z i := fun z => by
    rw [siteSpin, conjTranspose_siteBilinear, conjTranspose_smul, conjTranspose_pauliSigma,
      star_inv₀, star_ofNat]
  rw [conjTranspose_mul, hs, hs]
  exact (commute_siteBilinear h.symm _ _).eq

/-! ### The exchange conserves the total spin -/

private theorem spinBilinear_commutator_siteBilinear (x : Fin N)
    (B C : Matrix (Fin 2) (Fin 2) ℂ) :
    spinBilinear B * siteBilinear x C - siteBilinear x C * spinBilinear B
      = siteBilinear x (B * C - C * B) := by
  rw [spinBilinear, siteBilinear, isAnticommuting_electron.dGamma_commutator, siteBilinear,
    ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  congr 1
  ext p q
  simp only [Matrix.sub_apply, kroneckerMap_apply, mul_sub]

private theorem spin_lie (x : Fin N) {b a c : Fin 3} {k : ℂ}
    (h : pauliSigma b * pauliSigma a - pauliSigma a * pauliSigma b = (2 * k) • pauliSigma c) :
    (electronSpin b : HubbardOp N) * siteSpin x a - siteSpin x a * electronSpin b
      = k • siteSpin x c := by
  rw [electronSpin, siteSpin, siteSpin, spinBilinear_commutator_siteBilinear,
    ← siteBilinear_smul]
  congr 1
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul,
    ← smul_sub, h, smul_smul, smul_smul]
  congr 1
  ring

/-- **The exchange conserves the total spin.** -/
theorem commute_exchange_electronSpin (x y : Fin N) (b : Fin 3) :
    Commute (exchange x y) (electronSpin b) := by
  have key : ∀ S X Y : HubbardOp N, S * (X * Y) - X * Y * S
      = (S * X - X * S) * Y + X * (S * Y - Y * S) := fun S X Y => by noncomm_ring
  have l01 := fun z : Fin N => spin_lie z (b := 0) (a := 1) (c := 2) (k := Complex.I)
    (by rw [pauliSigma_zero_mul_one, pauliSigma_one_mul_zero]; module)
  have l12 := fun z : Fin N => spin_lie z (b := 1) (a := 2) (c := 0) (k := Complex.I)
    (by rw [pauliSigma_one_mul_two, pauliSigma_two_mul_one]; module)
  have l20 := fun z : Fin N => spin_lie z (b := 2) (a := 0) (c := 1) (k := Complex.I)
    (by rw [pauliSigma_two_mul_zero, pauliSigma_zero_mul_two]; module)
  have l10 := fun z : Fin N => spin_lie z (b := 1) (a := 0) (c := 2) (k := -Complex.I)
    (by rw [pauliSigma_zero_mul_one, pauliSigma_one_mul_zero]; module)
  have l21 := fun z : Fin N => spin_lie z (b := 2) (a := 1) (c := 0) (k := -Complex.I)
    (by rw [pauliSigma_one_mul_two, pauliSigma_two_mul_one]; module)
  have l02 := fun z : Fin N => spin_lie z (b := 0) (a := 2) (c := 1) (k := -Complex.I)
    (by rw [pauliSigma_two_mul_zero, pauliSigma_zero_mul_two]; module)
  have l00 : ∀ (z : Fin N) (i : Fin 3),
      (electronSpin i : HubbardOp N) * siteSpin z i - siteSpin z i * electronSpin i = 0 := by
    intro z i
    have := spin_lie z (b := i) (a := i) (c := i) (k := 0) (by rw [sub_self]; module)
    rwa [zero_smul] at this
  refine Commute.symm ?_
  rw [commute_iff_eq, ← sub_eq_zero, exchange, mul_sum, sum_mul, ← sum_sub_distrib]
  simp only [key, Fin.sum_univ_three]
  fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, l00, l01, l12, l20, l10, l21, l02,
      zero_mul, mul_zero, add_zero, zero_add, smul_mul_assoc, mul_smul_comm] <;>
    module

/-! ### The exchange of two spins -/

/-- `S_x^+ S_y^- = c†_{x↑} c_{x↓} c†_{y↓} c_{y↑}`. -/
def flip (x y : Fin N) : HubbardOp N :=
  siteBilinear x (Matrix.single 0 1 1) * siteBilinear y (Matrix.single 1 0 1)

/-- `S_x · S_y = (S_x^+ S_y^- + S_x^- S_y^+)/2 + S_x^z S_y^z`. -/
theorem exchange_eq_flip {x y : Fin N} (h : x ≠ y) :
    exchange x y = (2⁻¹ : ℂ) • (flip x y + flip y x) + siteSpin x 2 * siteSpin y 2 := by
  have h0 : (2⁻¹ : ℂ) • pauliSigma 0
      = (2⁻¹ : ℂ) • (Matrix.single 0 1 1 + Matrix.single 1 0 1) := by
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma]
  have h1 : (2⁻¹ : ℂ) • pauliSigma 1 = (2⁻¹ * Complex.I : ℂ) • Matrix.single 1 0 1
      + (-(2⁻¹ * Complex.I) : ℂ) • Matrix.single 0 1 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pauliSigma]
  have hc : flip y x = siteBilinear x (Matrix.single 1 0 1)
      * siteBilinear y (Matrix.single 0 1 1) := (commute_siteBilinear h.symm _ _).eq
  have hx : ∀ z : Fin N, siteSpin z 0
      = (2⁻¹ : ℂ) • (siteBilinear z (Matrix.single 0 1 1)
        + siteBilinear z (Matrix.single 1 0 1)) := fun z => by
    rw [siteSpin, h0, siteBilinear_smul, siteBilinear_add]
  have hy : ∀ z : Fin N, siteSpin z 1
      = (2⁻¹ * Complex.I : ℂ) • siteBilinear z (Matrix.single 1 0 1)
        + (-(2⁻¹ * Complex.I) : ℂ) • siteBilinear z (Matrix.single 0 1 1) := fun z => by
    rw [siteSpin, h1, siteBilinear_add, siteBilinear_smul, siteBilinear_smul]
  rw [exchange, Fin.sum_univ_three, hx, hx, hy, hy, hc, flip]
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_add, smul_smul]
  match_scalars <;> ring_nf <;> rw [Complex.I_sq] <;> ring

/-- A spin flip at one site has no sign: the two modes of a site are neighbours. -/
theorem siteFlip_mulVec_occupationKet (x : Fin N) {σ τ : Fin 2} (h : σ ≠ τ) (T : ModeSet N) :
    siteBilinear x (Matrix.single σ τ 1) *ᵥ occupationKet T
      = if mode (x, τ) ∈ T ∧ mode (x, σ) ∉ T then
          occupationKet (insert (mode (x, σ)) (T.erase (mode (x, τ)))) else 0 := by
  have hb : IsChainBond 0 (mode (x, σ)) (mode (x, τ)) := by
    refine ⟨Nat.zero_le _, Nat.zero_le _, ?_⟩
    simp only [mode, finProdFinEquiv_apply_val]
    have : σ.val ≠ τ.val := Fin.val_ne_of_ne h
    omega
  rw [siteBilinear_single]
  exact annihilate_hop_single hb T

/-- The basis state `T` with the spin of the site `x` turned up and that of `y` turned down. -/
def flipSet (x y : Fin N) (T : ModeSet N) : ModeSet N :=
  insert (mode (x, 0)) ((insert (mode (y, 1)) (T.erase (mode (y, 0)))).erase (mode (x, 1)))

/-- The site `y` of `T` points up and the site `x` down, each with a single electron. -/
def CanFlip (x y : Fin N) (T : ModeSet N) : Prop :=
  mode (y, 0) ∈ T ∧ mode (y, 1) ∉ T ∧ mode (x, 1) ∈ T ∧ mode (x, 0) ∉ T

instance (x y : Fin N) (T : ModeSet N) : Decidable (CanFlip x y T) := by
  unfold CanFlip
  infer_instance

private theorem mode_ne_of_site {x y : Fin N} (h : x ≠ y) (σ τ : Fin 2) :
    mode (x, σ) ≠ mode (y, τ) := fun e => h (Prod.mk.inj (finProdFinEquiv.injective e)).1

theorem flip_mulVec_occupationKet {x y : Fin N} (h : x ≠ y) (T : ModeSet N) :
    flip x y *ᵥ occupationKet T
      = if CanFlip x y T then occupationKet (flipSet x y T) else 0 := by
  rw [flip, ← mulVec_mulVec, siteFlip_mulVec_occupationKet y one_ne_zero]
  by_cases hy : mode (y, 0) ∈ T ∧ mode (y, 1) ∉ T
  swap
  · rw [ite_eq_right hy, mulVec_zero, ite_eq_right fun h' : CanFlip x y T => hy ⟨h'.1, h'.2.1⟩]
  rw [ite_eq_left hy, siteFlip_mulVec_occupationKet x zero_ne_one]
  have h1 : mode (x, 1) ∈ insert (mode (y, 1)) (T.erase (mode (y, 0))) ↔ mode (x, 1) ∈ T := by
    simp [mode_ne_of_site h]
  have h0 : mode (x, 0) ∈ insert (mode (y, 1)) (T.erase (mode (y, 0))) ↔ mode (x, 0) ∈ T := by
    simp [mode_ne_of_site h]
  have : CanFlip x y T ↔ mode (x, 1) ∈ T ∧ mode (x, 0) ∉ T :=
    ⟨fun h' => ⟨h'.2.2.1, h'.2.2.2⟩, fun h' => ⟨hy.1, hy.2, h'⟩⟩
  simp only [h0, h1, this, flipSet]

theorem flip_apply {x y : Fin N} (h : x ≠ y) (S T : ModeSet N) :
    flip x y S T = if CanFlip x y T ∧ S = flipSet x y T then 1 else 0 := by
  have h1 := congrFun (flip_mulVec_occupationKet h T) S
  rw [occupationKet, mulVec_single_one, col_apply] at h1
  rw [h1, ite_and]
  split_ifs with h2 h3
  · rw [occupationKet, h3, Pi.single_eq_same]
  · rw [occupationKet, Pi.single_eq_of_ne h3]
  · rfl

/-! ### The sign of the exchange of the spins of the sites `0` and `1` -/

/-- Exchanging the spins of the first two sites reverses the sign of the ordering with all up
electrons first. -/
theorem exchangeSign_swap_first {A B : Finset (Fin (N + 2))} (hA0 : (0 : Fin (N + 2)) ∉ A)
    (hA1 : (1 : Fin (N + 2)) ∉ A) (hB0 : (0 : Fin (N + 2)) ∉ B) (hB1 : (1 : Fin (N + 2)) ∉ B) :
    exchangeSign (insert 0 A) (insert 1 B) = -exchangeSign (insert 1 A) (insert 0 B) := by
  have h0 : (insert (1 : Fin (N + 2)) B).filter (· < 0) = ∅ := by
    refine filter_eq_empty_iff.2 fun z _ => ?_
    exact Fin.not_lt_zero z
  have h1 : (insert (0 : Fin (N + 2)) B).filter (· < 1) = {0} := by
    ext z
    rw [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, hz⟩
      rw [Fin.lt_def, Fin.val_one] at hz
      exact Fin.ext (by rw [Fin.val_zero]; omega)
    · rintro rfl
      exact ⟨Or.inl rfl, by simp⟩
  have hA : ∏ a ∈ A, (-1 : ℂ) ^ ((insert (1 : Fin (N + 2)) B).filter (· < a)).card
      = ∏ a ∈ A, (-1 : ℂ) ^ ((insert (0 : Fin (N + 2)) B).filter (· < a)).card := by
    refine prod_congr rfl fun a ha => ?_
    have h2 : 1 < a.val := by
      have e0 : a.val ≠ 0 := fun e => hA0 (by rwa [show a = 0 from Fin.ext e] at ha)
      have e1 : a.val ≠ 1 := fun e => hA1 (by
        rwa [show a = 1 from Fin.ext (e.trans (Fin.val_one _).symm)] at ha)
      omega
    have l0 : (0 : Fin (N + 2)) < a := by
      rw [Fin.lt_def, Fin.val_zero]
      omega
    have l1 : (1 : Fin (N + 2)) < a := by
      rwa [Fin.lt_def, Fin.val_one]
    rw [filter_insert, filter_insert, ite_eq_left l1, ite_eq_left l0,
      card_insert_of_notMem fun h => hB1 (mem_of_mem_filter _ h),
      card_insert_of_notMem fun h => hB0 (mem_of_mem_filter _ h)]
  rw [exchangeSign, exchangeSign, prod_insert hA0, prod_insert hA1, h0, h1, hA, card_empty,
    card_singleton, pow_zero, pow_one, one_mul, neg_one_mul, neg_neg]

end PhysicsMath.CondensedMatter.KondoEffect
