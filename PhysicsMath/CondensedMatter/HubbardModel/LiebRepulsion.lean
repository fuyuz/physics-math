module

public import PhysicsMath.CondensedMatter.HubbardModel.LiebAttraction
public import PhysicsMath.CondensedMatter.HubbardModel.ParticleHole

/-!
# Lieb's theorem for repelling electrons at half filling: uniqueness

On a connected bipartite lattice with `U > 0` and as many electrons as sites, the ground state of
the Hubbard model with given `N_↑` and `N_↓` is unique (Lieb).

The particle-hole transformation of the down electrons turns the repulsion into an attraction
(`HubbardModel/ParticleHole.lean`), for which `HubbardModel/LiebAttraction.lean` gives a unique
ground state.

## Physical assumptions
Those of `HubbardModel/Basic.lean`.

## Main results
- `exists_particleHole_ket`: the transformation takes a basis state to a multiple of the basis
  state with the down electrons replaced by holes
- `lieb_repulsion_unique`: the ground state with `N_↑ = n`, `N_↓ = N - n` is unique

The spin of the ground state is in `HubbardModel/LiebSinglet.lean`.

## References
- E. H. Lieb, Phys. Rev. Lett. **62**, 1201 (1989)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.HubbardModel

open PhysicsMath.CondensedMatter.TopologicalChains PhysicsMath.Mathematics
open PhysicsMath.CondensedMatter.QuantumSpins PhysicsMath.QuantumMechanics.ManyBody

variable {N : ℕ}

/-! ### The particle-hole transformation on the basis states -/

private theorem particleHole_adjoint_mul (ε : Fin N → ℝ) :
    (particleHole ε)ᴴ * particleHole ε = 1 :=
  Unitary.star_mul_self_of_mem (particleHole_mem_unitary ε)

private theorem particleHole_mul_adjoint (ε : Fin N → ℝ) :
    particleHole ε * (particleHole ε)ᴴ = 1 :=
  Unitary.mul_star_self_of_mem (particleHole_mem_unitary ε)

/-- `V A = (V A V†) V`. -/
theorem particleHole_intertwine (ε : Fin N → ℝ) (A : HubbardOp N) :
    particleHole ε * A = particleHole ε * A * (particleHole ε)ᴴ * particleHole ε := by
  rw [Matrix.mul_assoc (particleHole ε * A), particleHole_adjoint_mul, Matrix.mul_one]

/-- Conjugation by the particle-hole transformation is multiplicative. -/
theorem particleHole_conj_mul (ε : Fin N → ℝ) (A B : HubbardOp N) :
    particleHole ε * (A * B) * (particleHole ε)ᴴ
      = particleHole ε * A * (particleHole ε)ᴴ * (particleHole ε * B * (particleHole ε)ᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (particleHole ε)ᴴ (particleHole ε), particleHole_adjoint_mul,
    Matrix.one_mul]

/-- The image of a creator is the adjoint of the image of the annihilator. -/
theorem particleHole_conj_create (ε : Fin N → ℝ) (p : Fin N × Fin 2) (c : ℂ)
    (A : HubbardOp N) (h : particleHole ε * electron p * (particleHole ε)ᴴ = c • A) :
    particleHole ε * (electron p)ᴴ * (particleHole ε)ᴴ = star c • Aᴴ := by
  have h' := congrArg conjTranspose h
  rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, ← Matrix.mul_assoc,
    conjTranspose_smul] at h'

/-- The configuration with the occupation of the down electrons exchanged. -/
def flipDown (S : ModeSet N) : ModeSet N := pairSet (spinSet S 0) (spinSet S 1)ᶜ

private theorem mode_mem_flipDown_zero (S : ModeSet N) (x : Fin N) :
    mode (x, 0) ∈ flipDown S ↔ mode (x, 0) ∈ S := by
  rw [flipDown, mode_mem_pairSet, ite_eq_left rfl, mem_spinSet]

private theorem mode_mem_flipDown_one (S : ModeSet N) (x : Fin N) :
    mode (x, 1) ∈ flipDown S ↔ mode (x, 1) ∉ S := by
  rw [flipDown, mode_mem_pairSet, ite_eq_right one_ne_zero, mem_compl, mem_spinSet]

/-- The particle-hole transformation takes a basis state to a multiple of the basis state with
the down electrons replaced by holes. -/
theorem exists_particleHole_ket {ε : Fin N → ℝ} (hε : ∀ x, ε x = 1 ∨ ε x = -1)
    (S : ModeSet N) :
    ∃ d : ℂ, d ≠ 0 ∧ particleHole ε *ᵥ occupationKet S = d • occupationKet (flipDown S) := by
  set v := particleHole ε *ᵥ occupationKet S with hv
  have hn : ∀ p : Fin N × Fin 2, density p *ᵥ v
      = (if mode p ∈ flipDown S then (1 : ℂ) else 0) • v := by
    rintro ⟨x, σ⟩
    have hd : ∀ σ : Fin 2, density (x, σ) *ᵥ occupationKet S
        = (if mode (x, σ) ∈ S then (1 : ℂ) else 0) • occupationKet S := fun σ => by
      funext T
      rw [density_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_ne T S with rfl | h
      · rfl
      · rw [occupationKet, Pi.single_eq_of_ne h, mul_zero, mul_zero]
    have hup : particleHole ε * density (x, 0) = density (x, 0) * particleHole ε := by
      rw [particleHole_intertwine, density, particleHole_conj_mul,
        particleHole_conj_create ε (x, 0) _ _ (particleHole_conj_up ε x), particleHole_conj_up,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_pow, star_neg, star_one, ← mul_pow,
        neg_one_mul, neg_neg, one_pow, one_smul]
    have hdown : particleHole ε * density (x, 1) = (1 - density (x, 1)) * particleHole ε := by
      have hc : star (-((-1 : ℂ) ^ N * ε x)) * -((-1 : ℂ) ^ N * ε x) = 1 := by
        have h1 : ((-1 : ℂ) ^ N) * (-1) ^ N = 1 := by
          rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
        have h2 : (ε x : ℂ) * ε x = 1 := by
          rcases hε x with h | h <;> simp [h]
        rw [star_neg, star_mul', star_pow, star_neg, star_one, Complex.star_def,
          Complex.conj_ofReal, neg_mul_neg, mul_mul_mul_comm, h1, h2, one_mul]
      have hcar : electron (x, 1) * (electron (x, 1))ᴴ = 1 - density (x, 1) := by
        rw [isAnticommuting_electron.annihilate_mul_create, ite_eq_left rfl, density]
      rw [particleHole_intertwine, density, particleHole_conj_mul,
        particleHole_conj_create ε (x, 1) _ _ (particleHole_conj_down hε x),
        particleHole_conj_down hε, conjTranspose_conjTranspose, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, hc, one_smul, hcar, density]
    fin_cases σ
    · simp only [Fin.zero_eta, mode_mem_flipDown_zero]
      rw [hv, mulVec_mulVec, ← hup, ← mulVec_mulVec, hd 0, mulVec_smul]
    · simp only [Fin.mk_one, mode_mem_flipDown_one]
      have h : density (x, 1) * particleHole ε = particleHole ε * (1 - density (x, 1)) := by
        rw [Matrix.mul_sub, Matrix.mul_one, hdown, Matrix.sub_mul, Matrix.one_mul, sub_sub_cancel]
      rw [hv, mulVec_mulVec, h, ← mulVec_mulVec, sub_mulVec, one_mulVec, hd 1]
      split_ifs with h1
      · rw [one_smul, sub_self, mulVec_zero, zero_smul]
      · rw [zero_smul, sub_zero, one_smul]
  have h0 : ∀ T, T ≠ flipDown S → v T = 0 := by
    intro T hT
    obtain ⟨j, hj⟩ : ∃ j, ¬(j ∈ T ↔ j ∈ flipDown S) := by
      by_contra h
      exact hT (Finset.ext fun j => not_not.1 fun hj => h ⟨j, hj⟩)
    obtain ⟨p, rfl⟩ := finProdFinEquiv.surjective j
    have h := congrFun (hn p) T
    rw [density_mulVec_apply, Pi.smul_apply, smul_eq_mul] at h
    change (if mode p ∈ T then (1 : ℂ) else 0) * v T
      = (if mode p ∈ flipDown S then (1 : ℂ) else 0) * v T at h
    change ¬(mode p ∈ T ↔ mode p ∈ flipDown S) at hj
    by_cases h1 : mode p ∈ T <;> by_cases h2 : mode p ∈ flipDown S
    · exact absurd (iff_of_true h1 h2) hj
    · simpa [h1, h2] using h
    · simpa [h1, h2, eq_comm] using h
    · exact absurd (iff_of_false h1 h2) hj
  have hvd : v = v (flipDown S) • occupationKet (flipDown S) := by
    funext T
    rcases eq_or_ne T (flipDown S) with rfl | h
    · rw [Pi.smul_apply, occupationKet, Pi.single_eq_same, smul_eq_mul, mul_one]
    · rw [h0 T h, Pi.smul_apply, occupationKet, Pi.single_eq_of_ne h, smul_zero]
  refine ⟨v (flipDown S), fun h => ?_, hvd⟩
  have h1 : (particleHole ε)ᴴ *ᵥ v = occupationKet S := by
    rw [hv, mulVec_mulVec, particleHole_adjoint_mul, one_mulVec]
  rw [hvd, h, zero_smul, mulVec_zero] at h1
  have h2 := congrFun h1 S
  rw [occupationKet, Pi.single_eq_same] at h2
  exact zero_ne_one h2

/-! ### The sectors -/

private theorem adjoint_mulVec_apply {ε : Fin N → ℝ} {S : ModeSet N} {d : ℂ}
    (h : particleHole ε *ᵥ occupationKet S = d • occupationKet (flipDown S))
    (φ : ModeSet N → ℂ) : ((particleHole ε)ᴴ *ᵥ φ) S = star d * φ (flipDown S) := by
  have h1 : ∀ (T : ModeSet N) (χ : ModeSet N → ℂ), star (occupationKet T) ⬝ᵥ χ = χ T := by
    intro T χ
    rw [occupationKet, ← Pi.single_star, star_one, single_one_dotProduct]
  rw [← h1 S ((particleHole ε)ᴴ *ᵥ φ), dotProduct_mulVec, ← star_mulVec, h, star_smul,
    smul_dotProduct, h1, smul_eq_mul]

private theorem spinSet_flipDown (S : ModeSet N) :
    (spinSet (flipDown S) 0).card = (spinSet S 0).card
      ∧ (spinSet (flipDown S) 1).card = N - (spinSet S 1).card := by
  rw [flipDown, spinSet_pairSet_zero, spinSet_pairSet_one, card_compl, Fintype.card_fin]
  exact ⟨rfl, rfl⟩

private theorem flipDown_flipDown (S : ModeSet N) : flipDown (flipDown S) = S := by
  rw [flipDown, flipDown, spinSet_pairSet_zero, spinSet_pairSet_one, compl_compl,
    pairSet_spinSet]

variable {n : ℕ} {ε : Fin N → ℝ}

/-- `V†` takes the sector `(n, n)` to the sector `(n, N - n)`. -/
private theorem isSupported_adjoint (hε : ∀ x, ε x = 1 ∨ ε x = -1) {φ : ModeSet N → ℂ}
    (hφ : IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n) φ) :
    IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = N - n)
      ((particleHole ε)ᴴ *ᵥ φ) := by
  intro S hS
  obtain ⟨d, -, h⟩ := exists_particleHole_ket hε S
  rw [adjoint_mulVec_apply h, hφ, mul_zero]
  rintro ⟨h0, h1⟩
  rw [(spinSet_flipDown S).1] at h0
  rw [(spinSet_flipDown S).2] at h1
  have := card_le_univ (spinSet S 1)
  rw [Fintype.card_fin] at this
  exact hS ⟨h0, by omega⟩

/-- `V` takes the sector `(n, N - n)` to the sector `(n, n)`. -/
private theorem isSupported_particleHole (hε : ∀ x, ε x = 1 ∨ ε x = -1) (hn : n ≤ N)
    {ψ : ModeSet N → ℂ}
    (hψ : IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = N - n) ψ) :
    IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n)
      (particleHole ε *ᵥ ψ) := by
  intro T hT
  have hψs : ψ = ∑ S, ψ S • occupationKet S := by
    funext U
    simp [occupationKet, Finset.sum_apply, Pi.single_apply]
  rw [hψs, mulVec_sum, Finset.sum_apply]
  refine sum_eq_zero fun S _ => ?_
  obtain ⟨d, -, h⟩ := exists_particleHole_ket hε S
  rw [mulVec_smul, h, Pi.smul_apply, Pi.smul_apply]
  by_cases hS : (spinSet S 0).card = n ∧ (spinSet S 1).card = N - n
  swap
  · rw [hψ S hS, zero_smul]
  rw [occupationKet, Pi.single_eq_of_ne, smul_zero, smul_zero]
  rintro rfl
  refine hT ⟨(spinSet_flipDown S).1.trans hS.1, ?_⟩
  rw [(spinSet_flipDown S).2, hS.2]
  omega

/-! ### Uniqueness -/

/-- On the sector `(n, N - n)` the repulsion is the attraction, shifted by `U n`. -/
private theorem particleHole_hubbard_mulVec {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (hb : IsBipartiteHopping t ε) (hn : n ≤ N) (U : ℝ) {ψ : ModeSet N → ℂ}
    (hψ : IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = N - n) ψ) :
    particleHole ε *ᵥ (hubbard t U *ᵥ ψ)
      = hubbard t (-U) *ᵥ (particleHole ε *ᵥ ψ)
        + ((U * n : ℝ) : ℂ) • (particleHole ε *ᵥ ψ) := by
  have h0 : spinNumber 0 *ᵥ (particleHole ε *ᵥ ψ) = (n : ℂ) • (particleHole ε *ᵥ ψ) := by
    funext S
    rw [spinNumber_eq_diagonal, mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases h : (spinSet S 0).card = n ∧ (spinSet S 1).card = n
    · rw [h.1]
    · rw [isSupported_particleHole hb.sign hn hψ S h, mul_zero, mul_zero]
  rw [mulVec_mulVec, particleHole_intertwine, particleHole_conj_hubbard ht hb, ← mulVec_mulVec,
    add_mulVec, smul_mulVec, h0, smul_smul, Complex.ofReal_mul, Complex.ofReal_natCast]

private theorem sqNorm_particleHole (ψ : ModeSet N → ℂ) :
    sqNorm (particleHole ε *ᵥ ψ) = sqNorm ψ := by
  rw [sqNorm, sqNorm, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, particleHole_adjoint_mul,
    one_mulVec]

/-- The ground state of the repulsive model is obtained from that of the attractive one. -/
theorem repulsion_of_attraction {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (hb : IsBipartiteHopping t ε) (hn : n ≤ N) (U : ℝ) {E : ℝ} {φ : ModeSet N → ℂ}
    (hE : IsLeastEnergy (hubbard t (-U))
      (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n) E)
    (hφ0 : φ ≠ 0)
    (hφs : IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n) φ)
    (hφE : hubbard t (-U) *ᵥ φ = (E : ℂ) • φ)
    (hun : ∀ χ, IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = n) χ →
      hubbard t (-U) *ᵥ χ = (E : ℂ) • χ → ∃ c : ℂ, χ = c • φ) :
    let ψ := (particleHole ε)ᴴ *ᵥ φ
    IsLeastEnergy (hubbard t U)
        (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = N - n) (E + U * n)
      ∧ ψ ≠ 0
      ∧ IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = N - n) ψ
      ∧ hubbard t U *ᵥ ψ = ((E + U * n : ℝ) : ℂ) • ψ
      ∧ ∀ χ, IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = N - n) χ →
          hubbard t U *ᵥ χ = ((E + U * n : ℝ) : ℂ) • χ → ∃ c : ℂ, χ = c • ψ := by
  intro ψ
  have hVψ : particleHole ε *ᵥ ψ = φ := by
    rw [mulVec_mulVec, particleHole_mul_adjoint, one_mulVec]
  have hback : ∀ χ : ModeSet N → ℂ, (particleHole ε)ᴴ *ᵥ (particleHole ε *ᵥ χ) = χ := fun χ => by
    rw [mulVec_mulVec, particleHole_adjoint_mul, one_mulVec]
  have hψ0 : ψ ≠ 0 := fun h => hφ0 (by rw [← hVψ, h, mulVec_zero])
  have hψs : IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = N - n) ψ :=
    isSupported_adjoint hb.sign hφs
  have hψE : hubbard t U *ᵥ ψ = ((E + U * n : ℝ) : ℂ) • ψ := by
    have h := particleHole_hubbard_mulVec ht hb hn U hψs
    rw [hVψ, hφE, ← add_smul, ← Complex.ofReal_add] at h
    rw [← hback (hubbard t U *ᵥ ψ), h, mulVec_smul]
  refine ⟨⟨⟨ψ, hψ0, hψs, hψE⟩, fun χ hχ => ?_⟩, hψ0, hψs, hψE, fun χ hχ hχE => ?_⟩
  · have h := particleHole_hubbard_mulVec ht hb hn U hχ
    have hq : quadForm (hubbard t U) χ
        = quadForm (hubbard t (-U)) (particleHole ε *ᵥ χ) + U * n * sqNorm χ := by
      have h1 : star χ ⬝ᵥ (hubbard t U *ᵥ χ)
          = star (particleHole ε *ᵥ χ) ⬝ᵥ (particleHole ε *ᵥ (hubbard t U *ᵥ χ)) := by
        rw [star_mulVec, ← dotProduct_mulVec, hback]
      rw [quadForm, h1, h, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul,
        Complex.re_ofReal_mul, ← sqNorm_particleHole (ε := ε) χ]
      rfl
    rw [hq, add_mul]
    refine add_le_add ?_ le_rfl
    have h2 := hE.le_quadForm _ (isSupported_particleHole hb.sign hn hχ)
    rwa [sqNorm_particleHole] at h2
  · have h := particleHole_hubbard_mulVec ht hb hn U hχ
    rw [hχE, mulVec_smul, Complex.ofReal_add, add_smul] at h
    obtain ⟨c, hc⟩ := hun _ (isSupported_particleHole hb.sign hn hχ) (add_right_cancel h).symm
    exact ⟨c, by rw [← hback χ, hc, mulVec_smul]⟩

/-- **Lieb's theorem, uniqueness**: on a connected bipartite lattice with `U > 0` the ground state
at half filling is unique for every `N_↑`. -/
theorem lieb_repulsion_unique {t : Matrix (Fin N) (Fin N) ℝ} (ht : t.IsSymm)
    (hb : IsBipartiteHopping t ε) (hG : (couplingGraph fun x y => t x y).Preconnected) {U : ℝ}
    (hU : 0 < U) (hn : n ≤ N) :
    ∃ (E : ℝ) (ψ : ModeSet N → ℂ),
      IsLeastEnergy (hubbard t U)
          (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = N - n) E
        ∧ ψ ≠ 0 ∧ IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = N - n) ψ
        ∧ hubbard t U *ᵥ ψ = (E : ℂ) • ψ
        ∧ ∀ χ, IsSupported (fun S => (spinSet S 0).card = n ∧ (spinSet S 1).card = N - n) χ →
            hubbard t U *ᵥ χ = (E : ℂ) • χ → ∃ c : ℂ, χ = c • ψ := by
  obtain ⟨E, φ, hE, hφ0, hφs, hφE, hun, -, -⟩ :=
    lieb_attraction ht hG (neg_lt_zero.2 hU) hn
  exact ⟨_, _, repulsion_of_attraction ht hb hn U hE hφ0 hφs hφE hun⟩

end PhysicsMath.CondensedMatter.HubbardModel
