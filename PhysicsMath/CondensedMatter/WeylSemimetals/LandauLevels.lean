module

public import PhysicsMath.CondensedMatter.QuantumHall.TorusLevels

/-!
# Landau levels of a Weyl particle

A Weyl particle of chirality `χ = ±1` and velocity `v` in a uniform magnetic field `B` along the
third axis, `H = χ v σ·(p - qA)`, with the momentum `ħk` along the field. Across the field the
sample is the torus of `QuantumHall/TorusLevels.lean`, pierced by `N` flux quanta,
`qB L₁ L₂ = N h`. With `c = √(2ħqB)` and the ladder operators `[a, a†] = 1`,

`H = χ v (ħk σ_z + c (a σ₊ + a† σ₋))`, `H² = v² (ħ²k² + c² (a†a + (1 - σ_z)/2))`.

The energies are `χ v ħ k` — **one branch, which runs in one direction only** — and
`±v √(ħ²k² + 2nħqB)` for `n ≥ 1`, each with `N` states, and there are no others.

## Physical assumptions
Non-interacting particles with the given linear Hamiltonian, as for electrons near a Weyl point,
minimally coupled to a given uniform magnetic field with `qB > 0`; no Zeeman term. The states are
smooth two-component functions on the torus, and the wave number `k` along the field is given. The
structure `ChargedParticle` of the library carries `q`, `B` and `ħ`; its mass is not used.

## Main definitions
- `coupling p`: `c = √(2ħqB)`
- `landauHamiltonian p χ v k L₁ L₂ θ₁ θ₂`
- `landauEnergy p v n k`: `v √(ħ²k² + 2nħqB)`

## Main results
- `coe_landauHamiltonian_fst`, `coe_landauHamiltonian_snd`: it is `χ v σ·(p - qA)`
- `landauHamiltonian_sq`
- `finrank_eigenspace_zeroLevel`: **the level `0` has the energy `χvħk`** and `N` states
- `finrank_eigenspace_landauLevel`: the levels `±v√(ħ²k² + 2nħqB)`, `n ≥ 1`, have `N` states
- `eigenvalue_landauHamiltonian`: there are no other energies

## Not covered
Completeness of the eigenfunctions in `L²`, tilted and anisotropic cones, the Zeeman coupling.

## References
- H. B. Nielsen, M. Ninomiya, *The Adler–Bell–Jackiw anomaly and Weyl fermions in a crystal*,
  Phys. Lett. B **130**, 389 (1983)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.WeylSemimetals

open Complex PhysicsMath.CondensedMatter.QuantumHall
open scoped Real ComplexConjugate

variable (p : ChargedParticle)

/-- The coupling `c = √(2ħqB)` between the two components. -/
noncomputable def coupling : ℝ := √(2 * p.hbar * p.charge * p.field)

theorem coupling_sq : coupling p ^ 2 = 2 * p.hbar * p.charge * p.field := by
  refine Real.sq_sqrt ?_
  have := mul_pos (mul_pos two_pos p.hbar_pos) p.charge_field_pos
  linear_combination this.le

theorem coupling_pos : 0 < coupling p := by
  refine Real.sqrt_pos.2 ?_
  have := mul_pos (mul_pos two_pos p.hbar_pos) p.charge_field_pos
  linear_combination this

/-- The energy `v √(ħ²k² + 2nħqB)` of the `n`-th Landau level. -/
noncomputable def landauEnergy (v : ℝ) (n : ℕ) (k : ℝ) : ℝ :=
  v * √((p.hbar * k) ^ 2 + 2 * n * p.hbar * p.charge * p.field)

theorem landauEnergy_sq (v : ℝ) (n : ℕ) (k : ℝ) :
    landauEnergy p v n k ^ 2 = v ^ 2 * ((p.hbar * k) ^ 2 + n * coupling p ^ 2) := by
  have h : 0 ≤ (p.hbar * k) ^ 2 + 2 * n * p.hbar * p.charge * p.field := by
    have := mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * n)
      p.hbar_pos.le) p.charge_field_pos.le) zero_le_one
    nlinarith [sq_nonneg (p.hbar * k)]
  rw [landauEnergy, mul_pow, Real.sq_sqrt h, coupling_sq]
  ring

/-- The energies of the levels `n ≥ 1` stay away from zero. -/
theorem landauEnergy_pos {v : ℝ} (hv : 0 < v) {n : ℕ} (hn : 1 ≤ n) (k : ℝ) :
    0 < landauEnergy p v n k := by
  refine mul_pos hv (Real.sqrt_pos.2 ?_)
  have h : (0 : ℝ) < 2 * n * p.hbar * (p.charge * p.field) :=
    mul_pos (mul_pos (mul_pos two_pos (Nat.cast_pos.2 hn)) p.hbar_pos) p.charge_field_pos
  nlinarith [sq_nonneg (p.hbar * k)]

variable (χ v k L₁ L₂ θ₁ θ₂ : ℝ)

/-- The **Weyl Hamiltonian in a magnetic field**, `χ v (ħk σ_z + c (a† σ₋ + a σ₊))`, on
two-component states of the torus. -/
noncomputable def landauHamiltonian :
    Module.End ℂ (torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂) :=
  ((χ * v : ℝ) : ℂ) •
    ((((p.hbar * k : ℝ) : ℂ) • LinearMap.fst ℂ (torusStates p L₁ L₂ θ₁ θ₂)
          (torusStates p L₁ L₂ θ₁ θ₂)
        + (coupling p : ℂ) • (torusRaise p L₁ L₂ θ₁ θ₂ ∘ₗ
          LinearMap.snd ℂ (torusStates p L₁ L₂ θ₁ θ₂) (torusStates p L₁ L₂ θ₁ θ₂))).prod
      ((coupling p : ℂ) • (torusLower p L₁ L₂ θ₁ θ₂ ∘ₗ
          LinearMap.fst ℂ (torusStates p L₁ L₂ θ₁ θ₂) (torusStates p L₁ L₂ θ₁ θ₂))
        + (-((p.hbar * k : ℝ) : ℂ)) • LinearMap.snd ℂ (torusStates p L₁ L₂ θ₁ θ₂)
          (torusStates p L₁ L₂ θ₁ θ₂)))

variable {p χ v k L₁ L₂ θ₁ θ₂}

theorem landauHamiltonian_apply (u w : torusStates p L₁ L₂ θ₁ θ₂) :
    landauHamiltonian p χ v k L₁ L₂ θ₁ θ₂ (u, w)
      = (((χ * v : ℝ) : ℂ) • (((p.hbar * k : ℝ) : ℂ) • u
            + (coupling p : ℂ) • torusRaise p L₁ L₂ θ₁ θ₂ w),
          ((χ * v : ℝ) : ℂ) • ((coupling p : ℂ) • torusLower p L₁ L₂ θ₁ θ₂ u
            + (-((p.hbar * k : ℝ) : ℂ)) • w)) := rfl

private theorem coupling_mul_ladderScale : (coupling p : ℂ) * ladderScale p = 1 := by
  rw [ladderScale, coupling]
  exact mul_inv_cancel₀ (ofReal_ne_zero.2 (coupling_pos p).ne')

/-- `c a† = π_x - i π_y`: the first component of `χ v σ·(p - qA)`. -/
theorem coe_landauHamiltonian_fst (u w : torusStates p L₁ L₂ θ₁ θ₂) :
    ((landauHamiltonian p χ v k L₁ L₂ θ₁ θ₂ (u, w)).1.1 : smoothFns)
      = ((χ * v : ℝ) : ℂ) • (((p.hbar * k : ℝ) : ℂ) • u.1
        + (πx p (linearGauge p 0) w.1 - I • πy p (linearGauge p 0) w.1)) := by
  have h : (coupling p : ℂ) • (torusRaise p L₁ L₂ θ₁ θ₂ w).1
      = πx p (linearGauge p 0) w.1 - I • πy p (linearGauge p 0) w.1 := by
    change (coupling p : ℂ) • (ladderScale p • (πx p (linearGauge p 0) w.1
      - I • πy p (linearGauge p 0) w.1)) = _
    rw [smul_smul, coupling_mul_ladderScale, one_smul]
  rw [landauHamiltonian_apply, ← h]
  rfl

/-- `c a = π_x + i π_y`: the second component of `χ v σ·(p - qA)`. -/
theorem coe_landauHamiltonian_snd (u w : torusStates p L₁ L₂ θ₁ θ₂) :
    ((landauHamiltonian p χ v k L₁ L₂ θ₁ θ₂ (u, w)).2.1 : smoothFns)
      = ((χ * v : ℝ) : ℂ) • ((πx p (linearGauge p 0) u.1 + I • πy p (linearGauge p 0) u.1)
        + (-((p.hbar * k : ℝ) : ℂ)) • w.1) := by
  have h : (coupling p : ℂ) • (torusLower p L₁ L₂ θ₁ θ₂ u).1
      = πx p (linearGauge p 0) u.1 + I • πy p (linearGauge p 0) u.1 := by
    change (coupling p : ℂ) • (ladderScale p • (πx p (linearGauge p 0) u.1
      + I • πy p (linearGauge p 0) u.1)) = _
    rw [smul_smul, coupling_mul_ladderScale, one_smul]
  rw [landauHamiltonian_apply, ← h]
  rfl

private theorem lower_raise' (w : torusStates p L₁ L₂ θ₁ θ₂) :
    torusLower p L₁ L₂ θ₁ θ₂ (torusRaise p L₁ L₂ θ₁ θ₂ w)
      = torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ w) + w := by
  linear_combination (norm := module) torusLower_torusRaise p L₁ L₂ θ₁ θ₂ w

/-- **`H² = v² (ħ²k² + c² (a†a + (1 - σ_z)/2))`** for `χ = ±1`. -/
theorem landauHamiltonian_sq (hχ : χ ^ 2 = 1) (u w : torusStates p L₁ L₂ θ₁ θ₂) :
    landauHamiltonian p χ v k L₁ L₂ θ₁ θ₂ (landauHamiltonian p χ v k L₁ L₂ θ₁ θ₂ (u, w))
      = (((v ^ 2 : ℝ) : ℂ) • ((((p.hbar * k) ^ 2 : ℝ) : ℂ) • u
            + ((coupling p ^ 2 : ℝ) : ℂ)
              • torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u)),
          ((v ^ 2 : ℝ) : ℂ) • ((((p.hbar * k) ^ 2 : ℝ) : ℂ) • w
            + ((coupling p ^ 2 : ℝ) : ℂ)
              • (torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ w) + w))) := by
  have h : (χ : ℂ) ^ 2 = 1 := by exact_mod_cast hχ
  rw [landauHamiltonian_apply, landauHamiltonian_apply]
  refine Prod.ext ?_ ?_
  · simp only [map_smul, map_add]
    push_cast
    match_scalars <;> ring_nf <;> simp only [h] <;> ring
  · simp only [map_smul, map_add, lower_raise']
    push_cast
    match_scalars <;> ring_nf <;> simp only [h] <;> ring

/-- `a† w = 0` only for `w = 0`: `a a† = a†a + 1` is positive. -/
private theorem eq_zero_of_lower_raise (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    {w : torusStates p L₁ L₂ θ₁ θ₂}
    (h : torusLower p L₁ L₂ θ₁ θ₂ (torusRaise p L₁ L₂ θ₁ θ₂ w) = 0) : w = 0 := by
  by_contra h0
  have h' : torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ w) = (-1 : ℂ) • w := by
    rw [lower_raise'] at h
    linear_combination (norm := module) h
  have := torus_number_nonneg h₁ h₂ (-1) w h0 h'
  norm_num at this

/-- The eigenvalue equation in components, with `λ = E/(χv)`. -/
private theorem eigen_components (hχv : χ * v ≠ 0) {u w : torusStates p L₁ L₂ θ₁ θ₂} {l : ℝ}
    {E : ℂ} (hE : E = ((χ * v * l : ℝ) : ℂ))
    (h : landauHamiltonian p χ v k L₁ L₂ θ₁ θ₂ (u, w) = E • (u, w)) :
    (coupling p : ℂ) • torusRaise p L₁ L₂ θ₁ θ₂ w = ((l - p.hbar * k : ℝ) : ℂ) • u ∧
      (coupling p : ℂ) • torusLower p L₁ L₂ θ₁ θ₂ u = ((l + p.hbar * k : ℝ) : ℂ) • w := by
  have hc : ((χ * v : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hχv
  rw [landauHamiltonian_apply, hE, ofReal_mul (χ * v)] at h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  rw [Prod.smul_fst, mul_smul] at h1
  rw [Prod.smul_snd, mul_smul] at h2
  have h1' := smul_right_injective _ hc h1
  have h2' := smul_right_injective _ hc h2
  simp only at h1' h2'
  constructor
  · rw [ofReal_sub]
    linear_combination (norm := module) h1'
  · rw [ofReal_add]
    linear_combination (norm := module) h2'

/-- The number operator on the first component. -/
private theorem number_eq {u w : torusStates p L₁ L₂ θ₁ θ₂}
    {l : ℝ}
    (h1 : (coupling p : ℂ) • torusRaise p L₁ L₂ θ₁ θ₂ w = ((l - p.hbar * k : ℝ) : ℂ) • u)
    (h2 : (coupling p : ℂ) • torusLower p L₁ L₂ θ₁ θ₂ u = ((l + p.hbar * k : ℝ) : ℂ) • w) :
    torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u)
      = (((l ^ 2 - (p.hbar * k) ^ 2) / coupling p ^ 2 : ℝ) : ℂ) • u := by
  have hc : (coupling p : ℂ) ≠ 0 := ofReal_ne_zero.2 (coupling_pos p).ne'
  have e : ((coupling p : ℂ) ^ 2) • torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u)
      = (((l + p.hbar * k : ℝ) : ℂ) * ((l - p.hbar * k : ℝ) : ℂ)) • u := by
    have e2 := congrArg (torusRaise p L₁ L₂ θ₁ θ₂) h2
    rw [map_smul, map_smul] at e2
    linear_combination (norm := module)
      (coupling p : ℂ) • e2 + ((l + p.hbar * k : ℝ) : ℂ) • h1
  refine smul_right_injective _ (pow_ne_zero 2 hc) ?_
  change (coupling p : ℂ) ^ 2 • _ = (coupling p : ℂ) ^ 2 • _
  rw [e, smul_smul]
  congr 1
  push_cast
  field_simp
  ring

/-- **There are no other energies**: an eigenvalue of the Weyl Hamiltonian in a magnetic field is
`χvħk` or `±v√(ħ²k² + 2nħqB)` with `n ≥ 1`. -/
theorem eigenvalue_landauHamiltonian (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hχ : χ ^ 2 = 1) (hv : 0 < v)
    {ψ : torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂} (h0 : ψ ≠ 0) {E : ℂ}
    (h : landauHamiltonian p χ v k L₁ L₂ θ₁ θ₂ ψ = E • ψ) :
    E = ((χ * v * p.hbar * k : ℝ) : ℂ) ∨ ∃ n : ℕ, 1 ≤ n ∧
      (E = (landauEnergy p v n k : ℂ) ∨ E = -(landauEnergy p v n k : ℂ)) := by
  obtain ⟨u, w⟩ := ψ
  have hχ0 : χ ≠ 0 := fun h => by simp [h] at hχ
  have hχv : χ * v ≠ 0 := mul_ne_zero hχ0 hv.ne'
  have hc : (coupling p : ℂ) ≠ 0 := ofReal_ne_zero.2 (coupling_pos p).ne'
  -- the energies are real, since `H²` is positive
  set lC : ℂ := E / ((χ * v : ℝ) : ℂ) with hlC
  have hE : E = ((χ * v : ℝ) : ℂ) * lC := by
    rw [hlC, mul_div_cancel₀ _ (ofReal_ne_zero.2 hχv)]
  have hcomp : (coupling p : ℂ) • torusRaise p L₁ L₂ θ₁ θ₂ w
        = (lC - ((p.hbar * k : ℝ) : ℂ)) • u ∧
      (coupling p : ℂ) • torusLower p L₁ L₂ θ₁ θ₂ u
        = (lC + ((p.hbar * k : ℝ) : ℂ)) • w := by
    have h' := h
    rw [landauHamiltonian_apply, hE] at h'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h'
    rw [Prod.smul_fst, mul_smul] at e1
    rw [Prod.smul_snd, mul_smul] at e2
    have e1' := smul_right_injective _ (ofReal_ne_zero.2 hχv) e1
    have e2' := smul_right_injective _ (ofReal_ne_zero.2 hχv) e2
    simp only at e1' e2'
    exact ⟨by linear_combination (norm := module) e1',
      by linear_combination (norm := module) e2'⟩
  obtain ⟨c1, c2⟩ := hcomp
  have hu : u ≠ 0 := by
    intro hu
    have hw : w ≠ 0 := fun hw => h0 (by rw [hu, hw, Prod.mk_zero_zero])
    have hr : torusRaise p L₁ L₂ θ₁ θ₂ w = 0 := by
      rw [hu, smul_zero] at c1
      exact (smul_eq_zero.1 c1).resolve_left hc
    exact hw (eq_zero_of_lower_raise h₁ h₂ (by rw [hr, map_zero]))
  have hN : torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u)
      = ((lC ^ 2 - ((p.hbar * k : ℝ) : ℂ) ^ 2) / (coupling p : ℂ) ^ 2) • u := by
    have e : ((coupling p : ℂ) ^ 2) • torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u)
        = ((lC + ((p.hbar * k : ℝ) : ℂ)) * (lC - ((p.hbar * k : ℝ) : ℂ))) • u := by
      have e2 := congrArg (torusRaise p L₁ L₂ θ₁ θ₂) c2
      rw [map_smul, map_smul] at e2
      linear_combination (norm := module)
        (coupling p : ℂ) • e2 + (lC + ((p.hbar * k : ℝ) : ℂ)) • c1
    refine smul_right_injective _ (pow_ne_zero 2 hc) ?_
    change (coupling p : ℂ) ^ 2 • _ = (coupling p : ℂ) ^ 2 • _
    rw [e, smul_smul]
    congr 1
    field_simp
    ring
  set ν : ℂ := (lC ^ 2 - ((p.hbar * k : ℝ) : ℂ) ^ 2) / (coupling p : ℂ) ^ 2 with hν
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ν = n := by
    have hH : torusHamiltonian p L₁ L₂ θ₁ θ₂ u
        = (((p.hbar * p.cyclotronFreq : ℝ) : ℂ) * (ν + 1 / 2)) • u := by
      have e : torusHamiltonian p L₁ L₂ θ₁ θ₂ u = ((p.hbar * p.cyclotronFreq : ℝ) : ℂ)
          • (torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ u) + (1 / 2 : ℂ) • u) := rfl
      rw [e, hN, ← add_smul, smul_smul]
    obtain ⟨n, hn⟩ := exists_torus_energy_eq h₁ h₂ hu hH
    refine ⟨n, ?_⟩
    have hw : ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (mul_pos p.hbar_pos p.cyclotronFreq_pos).ne'
    rw [ofReal_mul (p.hbar * p.cyclotronFreq)] at hn
    have := mul_left_cancel₀ hw hn
    push_cast at this
    linear_combination this
  have hsq : lC ^ 2 = ((p.hbar * k : ℝ) : ℂ) ^ 2 + n * (coupling p : ℂ) ^ 2 := by
    rw [← hn, hν, div_mul_cancel₀ _ (pow_ne_zero 2 hc), add_sub_cancel]
  rcases Nat.eq_zero_or_pos n with h0n | hpos
  · left
    have hl : lC = ((p.hbar * k : ℝ) : ℂ) := by
      rw [h0n, Nat.cast_zero, zero_mul, add_zero, sq_eq_sq_iff_eq_or_eq_neg] at hsq
      rcases hsq with hs | hs
      · exact hs
      rw [hs, neg_add_cancel, zero_smul] at c2
      have hlow : torusLower p L₁ L₂ θ₁ θ₂ u = 0 := (smul_eq_zero.1 c2).resolve_left hc
      have hw : w = 0 := by
        refine eq_zero_of_lower_raise h₁ h₂ ((smul_eq_zero.1 ?_).resolve_left hc)
        rw [← map_smul, c1, map_smul, hlow, smul_zero]
      rw [hw, map_zero, smul_zero] at c1
      have hk := (smul_eq_zero.1 c1.symm).resolve_right hu
      rw [hs, sub_eq_zero] at hk
      rw [hs, hk]
    rw [hE, hl]
    push_cast
    ring
  · right
    refine ⟨n, hpos, ?_⟩
    have h2 : E ^ 2 = (landauEnergy p v n k : ℂ) ^ 2 := by
      have e : (landauEnergy p v n k : ℂ) ^ 2
          = (v : ℂ) ^ 2 * (((p.hbar * k : ℝ) : ℂ) ^ 2 + n * (coupling p : ℂ) ^ 2) := by
        exact_mod_cast landauEnergy_sq p v n k
      have hχC : (χ : ℂ) ^ 2 = 1 := by exact_mod_cast hχ
      rw [e, ← hsq, hE]
      push_cast
      linear_combination ((v : ℂ) ^ 2 * lC ^ 2) * hχC
    exact sq_eq_sq_iff_eq_or_eq_neg.1 h2

/-! ### The number of states -/

/-- The eigenvectors of the energy `χvħk` are `(u, 0)` with `a u = 0`: the lowest level. -/
private theorem mem_eigenspace_zeroLevel_iff (h₁ : 0 < L₁) (h₂ : 0 < L₂) (hχv : χ * v ≠ 0)
    (u w : torusStates p L₁ L₂ θ₁ θ₂) :
    landauHamiltonian p χ v k L₁ L₂ θ₁ θ₂ (u, w) = ((χ * v * p.hbar * k : ℝ) : ℂ) • (u, w)
      ↔ u ∈ lowestLevel p L₁ L₂ θ₁ θ₂ ∧ w = 0 := by
  have hc : (coupling p : ℂ) ≠ 0 := ofReal_ne_zero.2 (coupling_pos p).ne'
  rw [lowestLevel, LinearMap.mem_ker]
  constructor
  · intro h
    obtain ⟨c1, c2⟩ := eigen_components hχv (l := p.hbar * k) (by rw [mul_assoc]) h
    rw [sub_self, ofReal_zero, zero_smul] at c1
    have hr := (smul_eq_zero.1 c1).resolve_left hc
    have hw : w = 0 := eq_zero_of_lower_raise h₁ h₂ (by rw [hr, map_zero])
    rw [hw, smul_zero] at c2
    exact ⟨(smul_eq_zero.1 c2).resolve_left hc, hw⟩
  · rintro ⟨hu, rfl⟩
    rw [landauHamiltonian_apply, map_zero, hu]
    simp only [smul_zero, add_zero, Prod.smul_mk, smul_smul]
    congr 2
    push_cast
    ring

/-- **The level `0`**: its energy is `χvħk`, and it has one state per flux quantum. -/
theorem finrank_eigenspace_zeroLevel {N : ℕ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (hχv : χ * v ≠ 0) :
    Module.finrank ℂ (Module.End.eigenspace (R := ℂ)
      (M := torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂)
      (landauHamiltonian p χ v k L₁ L₂ θ₁ θ₂) ((χ * v * p.hbar * k : ℝ) : ℂ)) = N := by
  have h : Module.End.eigenspace (R := ℂ)
      (M := torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂)
      (landauHamiltonian p χ v k L₁ L₂ θ₁ θ₂) ((χ * v * p.hbar * k : ℝ) : ℂ)
      = (lowestLevel p L₁ L₂ θ₁ θ₂).map (LinearMap.inl ℂ _ _) := by
    ext ⟨u, w⟩
    rw [Module.End.mem_eigenspace_iff, mem_eigenspace_zeroLevel_iff h₁ h₂ hχv,
      Submodule.mem_map]
    constructor
    · rintro ⟨hu, rfl⟩
      exact ⟨u, hu, rfl⟩
    · rintro ⟨u', hu', he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact ⟨hu', rfl⟩
  rw [h, ← (Submodule.equivMapOfInjective _ LinearMap.inl_injective _).finrank_eq]
  exact finrank_lowestLevel h₁ h₂ hflux

/-- **The levels `±v√(ħ²k² + 2nħqB)`**, `n ≥ 1`, have one state per flux quantum. The
eigenfunctions are `((λ + ħk) φ, c a φ)` with `a†a φ = n φ` and `λ = E/(χv)`. -/
theorem finrank_eigenspace_landauLevel {N n : ℕ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (hflux : L₁ * L₂ = 2 * π * N * p.magneticLength ^ 2) (hχ : χ ^ 2 = 1) (hv : 0 < v)
    (hn : 1 ≤ n) {E : ℝ} (hE : E ^ 2 = landauEnergy p v n k ^ 2) :
    Module.finrank ℂ (Module.End.eigenspace (R := ℂ)
      (M := torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂)
      (landauHamiltonian p χ v k L₁ L₂ θ₁ θ₂) (E : ℂ)) = N := by
  have hχ0 : χ ≠ 0 := fun h => by simp [h] at hχ
  have hχv : χ * v ≠ 0 := mul_ne_zero hχ0 hv.ne'
  have hc : (coupling p : ℂ) ≠ 0 := ofReal_ne_zero.2 (coupling_pos p).ne'
  set l : ℝ := E / (χ * v) with hl
  have hEl : (E : ℂ) = ((χ * v * l : ℝ) : ℂ) := by rw [hl, mul_div_cancel₀ _ hχv]
  have hsq : l ^ 2 = (p.hbar * k) ^ 2 + n * coupling p ^ 2 := by
    rw [hl, div_pow, hE, landauEnergy_sq, mul_pow χ v, hχ, one_mul,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hv.ne')]
  have hm : ((l + p.hbar * k : ℝ) : ℂ) ≠ 0 := by
    refine ofReal_ne_zero.2 fun h => ?_
    have h' : l = -(p.hbar * k) := by linear_combination h
    rw [h', neg_sq, left_eq_add] at hsq
    exact (mul_pos (Nat.cast_pos.2 hn) (pow_pos (coupling_pos p) 2)).ne' hsq
  set S := Module.End.eigenspace (R := ℂ) (M := torusStates p L₁ L₂ θ₁ θ₂)
    (torusHamiltonian p L₁ L₂ θ₁ θ₂) ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ) with hS
  have hmem : ∀ φ : torusStates p L₁ L₂ θ₁ θ₂,
      φ ∈ S ↔ torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ φ) = (n : ℂ) • φ := by
    intro φ
    have hw : ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.2 (mul_pos p.hbar_pos p.cyclotronFreq_pos).ne'
    have e : torusHamiltonian p L₁ L₂ θ₁ θ₂ φ = ((p.hbar * p.cyclotronFreq : ℝ) : ℂ)
        • (torusRaise p L₁ L₂ θ₁ θ₂ (torusLower p L₁ L₂ θ₁ θ₂ φ) + (1 / 2 : ℂ) • φ) := rfl
    have e' : ((p.hbar * p.cyclotronFreq * (n + 1 / 2) : ℝ) : ℂ) • φ
        = ((p.hbar * p.cyclotronFreq : ℝ) : ℂ) • ((n : ℂ) • φ + (1 / 2 : ℂ) • φ) := by
      rw [← add_smul, smul_smul]
      congr 1
      push_cast
      ring
    rw [hS, Module.End.mem_eigenspace_iff, e, e']
    exact ⟨fun h => add_right_cancel (smul_right_injective _ hw h), fun h => by rw [h]⟩
  -- the map `φ ↦ ((λ + ħk) φ, c a φ)`
  set f : torusStates p L₁ L₂ θ₁ θ₂ →ₗ[ℂ]
      torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂ :=
    (((l + p.hbar * k : ℝ) : ℂ) • LinearMap.id).prod
      ((coupling p : ℂ) • torusLower p L₁ L₂ θ₁ θ₂) with hf
  have hfa : ∀ φ, f φ = (((l + p.hbar * k : ℝ) : ℂ) • φ,
      (coupling p : ℂ) • torusLower p L₁ L₂ θ₁ θ₂ φ) := fun φ => rfl
  have hfi : Function.Injective f := fun a b hab =>
    smul_right_injective _ hm (congrArg Prod.fst hab)
  have hmap : Module.End.eigenspace (R := ℂ)
      (M := torusStates p L₁ L₂ θ₁ θ₂ × torusStates p L₁ L₂ θ₁ θ₂)
      (landauHamiltonian p χ v k L₁ L₂ θ₁ θ₂) (E : ℂ) = S.map f := by
    ext ⟨u, w⟩
    rw [Module.End.mem_eigenspace_iff, Submodule.mem_map]
    constructor
    · intro h
      obtain ⟨c1, c2⟩ := eigen_components hχv hEl h
      have hu : u ∈ S := by
        rw [hmem, number_eq c1 c2, hsq, add_sub_cancel_left,
          mul_div_cancel_right₀ _ (pow_ne_zero 2 (coupling_pos p).ne'), ofReal_natCast]
      refine ⟨((l + p.hbar * k : ℝ) : ℂ)⁻¹ • u, S.smul_mem _ hu, ?_⟩
      rw [hfa, smul_inv_smul₀ hm, map_smul, smul_comm, c2, inv_smul_smul₀ hm]
    · rintro ⟨φ, hφ, he⟩
      rw [hmem] at hφ
      rw [← he, hfa, landauHamiltonian_apply, hEl]
      have hsqC : (l : ℂ) ^ 2 = ((p.hbar : ℂ) * k) ^ 2 + n * (coupling p : ℂ) ^ 2 := by
        exact_mod_cast hsq
      refine Prod.ext ?_ ?_
      · simp only [map_smul, hφ, Prod.smul_fst]
        push_cast
        match_scalars
        linear_combination (-((χ : ℂ) * v)) * hsqC
      · simp only [map_smul, Prod.smul_snd]
        push_cast
        module
  rw [hmap, ← (Submodule.equivMapOfInjective _ hfi _).finrank_eq]
  exact finrank_torusHamiltonian_eigenspace h₁ h₂ hflux n

end PhysicsMath.CondensedMatter.WeylSemimetals
