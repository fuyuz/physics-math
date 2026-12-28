module

public import PhysicsMath.QuantumMechanics.DecayingStates.GoldenRule
public import PhysicsMath.QuantumMechanics.OpenSystems.TwoLevel

/-!
# An atom that emits

A two-level atom with the ground state `g` and the excited state `e`, and a continuum of which at
most one quantum is present. The states are

`α |g, vac⟩ + a |e, vac⟩ + ∫ φ(x) |g, x⟩ dμ`,

the amplitude of `|g, vac⟩` does not move, and `(a, φ)` obeys the Hamiltonian of one level coupled
to a continuum. The state of the atom alone is the partial trace over the field,

`ρ_gg = |α|² + ‖φ‖²`, `ρ_ee = |a|²`, `ρ_eg = a conj(α)`.

In the limit of weak coupling, `τ = λ² t`, and in the rotating frame of the free atom it obeys the
Lindblad equation with the single jump operator `√Γ |g⟩⟨e|` and the energy shift `Δ`, where
`G = ∫₀^∞ K`, `Γ = 2 Re G/ħ²` and `Δ = δ/ħ + Im G/ħ²`. So the master equation of
`OpenSystems` follows here from a reversible evolution.

## Physical assumptions
The Schrödinger equation; the Hamiltonian is an input, and so is the initial state with the field
in the vacuum.

## Main definitions
- `FriedrichsModel.atomHamiltonian`
- `reducedAtom`, `rotatingAtom`: the state of the atom

## Main results
- `FriedrichsModel.tendsto_rotatingAtom`: **the Lindblad equation of spontaneous emission**

## Not covered
Positive temperature, more than one quantum in the field, and a general system coupled to a bath
(Davies).

## References
- V. Weisskopf, E. Wigner, *Berechnung der natürlichen Linienbreite auf Grund der Diracschen
  Lichttheorie*, Z. Phys. **63**, 54 (1930)
- E. B. Davies, *Markovian master equations*, Commun. Math. Phys. **39**, 91 (1974) (a general
  system, not covered)
-/

@[expose] public section

open MeasureTheory Complex ContinuousLinearMap Filter Set InnerProductSpace
open scoped InnerProductSpace ComplexConjugate Topology NNReal

namespace PhysicsMath.QuantumMechanics.DecayingStates

open Foundations MixedStates OpenSystems

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The states `α |g, vac⟩ + (a |e, vac⟩ + ∫ φ(x) |g, x⟩)` as pairs `(α, (a, φ))`. -/
abbrev AtomSpace (μ : Measure X) := WithLp 2 (ℂ × Space Unit μ)

/-- **The state of the atom**: the partial trace over the field, in the basis `(g, e)`. -/
noncomputable def reducedAtom (χ : AtomSpace μ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((‖χ.fst‖ ^ 2 + ‖χ.snd.snd‖ ^ 2 : ℝ) : ℂ), χ.fst * conj (χ.snd.fst ());
     χ.snd.fst () * conj χ.fst, ((‖χ.snd.fst ()‖ ^ 2 : ℝ) : ℂ)]

/-- The state of the atom in the rotating frame of the free atom with the frequency `ω`. -/
noncomputable def rotatingAtom (ω t : ℝ) (χ : AtomSpace μ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![reducedAtom χ 0 0, reducedAtom χ 0 1 * conj (cexp ((ω * t : ℝ) * I));
     reducedAtom χ 1 0 * cexp ((ω * t : ℝ) * I), reducedAtom χ 1 1]

namespace FriedrichsModel

variable (M : FriedrichsModel Unit X μ) {ħ lam : ℝ}

/-- `0 ⊕ H` as a bounded operator: the energy of `|g, vac⟩` is zero. -/
noncomputable def atomHamiltonianCLM (lam : ℝ) : AtomSpace μ →L[ℂ] AtomSpace μ :=
  let e := WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Space Unit μ)
  e.symm.toContinuousLinearMap.comp ((0 : AtomSpace μ →L[ℂ] ℂ).prod
    ((M.hamiltonian lam : Space Unit μ →L[ℂ] Space Unit μ).comp
      ((ContinuousLinearMap.snd ℂ _ _).comp e.toContinuousLinearMap)))

/-- **The Hamiltonian of the atom and the field.** -/
noncomputable def atomHamiltonian (lam : ℝ) : Observable (AtomSpace μ) :=
  ⟨M.atomHamiltonianCLM lam, by
    refine selfAdjoint.mem_iff.2 (isSelfAdjoint_iff_isSymmetric.2 fun ψ χ => ?_)
    have h1 : ∀ φ : AtomSpace μ, (M.atomHamiltonianCLM lam φ).fst = 0 := fun _ => rfl
    have h2 : ∀ φ : AtomSpace μ, (M.atomHamiltonianCLM lam φ).snd
        = (M.hamiltonian lam : Space Unit μ →L[ℂ] Space Unit μ) φ.snd := fun _ => rfl
    change ⟪M.atomHamiltonianCLM lam ψ, χ⟫_ℂ = ⟪ψ, M.atomHamiltonianCLM lam χ⟫_ℂ
    rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    change ⟪(M.atomHamiltonianCLM lam ψ).fst, χ.fst⟫_ℂ
        + ⟪(M.atomHamiltonianCLM lam ψ).snd, χ.snd⟫_ℂ
      = ⟪ψ.fst, (M.atomHamiltonianCLM lam χ).fst⟫_ℂ
        + ⟪ψ.snd, (M.atomHamiltonianCLM lam χ).snd⟫_ℂ
    have h : IsSelfAdjoint (M.hamiltonian lam : Space Unit μ →L[ℂ] Space Unit μ) :=
      (M.hamiltonian lam).2
    rw [h1, h1, h2, h2, inner_zero_left, inner_zero_right]
    exact congrArg _ (h.isSymmetric ψ.snd χ.snd)⟩

/-- The amplitude of `|g, vac⟩` does not move, and the rest obeys the Schrödinger equation of one
level coupled to a continuum. -/
theorem atom_components {χ : ℝ → AtomSpace μ}
    (h : IsSchrodingerEvolution ħ (M.atomHamiltonian lam) χ) :
    (∀ t, (χ t).fst = (χ 0).fst)
      ∧ IsSchrodingerEvolution ħ (M.hamiltonian lam) (fun t => (χ t).snd) := by
  set e := WithLp.prodContinuousLinearEquiv 2 ℂ ℂ (Space Unit μ) with he
  have hfst : ∀ t, HasDerivAt (fun s => (χ s).fst) (deriv χ t).fst t := fun t =>
    (((ContinuousLinearMap.fst ℂ _ _).comp e.toContinuousLinearMap).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t (h.differentiable t).hasDerivAt
  have hsnd : ∀ t, HasDerivAt (fun s => (χ s).snd) (deriv χ t).snd t := fun t =>
    (((ContinuousLinearMap.snd ℂ _ _).comp e.toContinuousLinearMap).restrictScalars
      ℝ).hasFDerivAt.comp_hasDerivAt t (h.differentiable t).hasDerivAt
  have hħ : (I * ħ : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.2 h.hbar_pos.ne')
  constructor
  · intro t
    refine is_const_of_deriv_eq_zero (fun s => (hfst s).differentiableAt) (fun s => ?_) t 0
    have h1 : (I * ħ : ℂ) • (deriv χ s).fst = 0 :=
      congrArg (fun φ : AtomSpace μ => φ.fst) (h.schrodinger s)
    rw [(hfst s).deriv]
    exact (smul_eq_zero.1 h1).resolve_left hħ
  · refine ⟨h.hbar_pos, fun t => (hsnd t).differentiableAt, fun t => ?_⟩
    exact (congrArg (fun v => (I * ħ : ℂ) • v) (hsnd t).deriv).trans
      (congrArg (fun φ : AtomSpace μ => φ.snd) (h.schrodinger t))

/-- The decay rate is not negative: `0 ≤ Re G`. -/
theorem re_integral_kernelEntry_nonneg (hħ : 0 < ħ) (hK : IntegrableOn (M.kernel ħ) (Ioi 0)) :
    0 ≤ (∫ u in Ioi 0, M.kernelEntry ħ u () ()).re := by
  set G := ∫ u in Ioi 0, M.kernelEntry ħ u () () with hG
  set a : EuclideanSpace ℂ Unit := EuclideanSpace.single () 1 with ha
  have ha1 : ⟪a, a⟫_ℂ = 1 := by simp [ha]
  have h := (M.isPositive_widthOperator ħ hħ hK).re_inner_nonneg_left a
  have h1 : ⟪M.widthOperator ħ a, a⟫_ℂ = (((ħ⁻¹ * (2 * G.re)) : ℝ) : ℂ) := by
    rw [widthOperator, _root_.smul_apply, _root_.add_apply, inner_smul_left, inner_add_left,
      adjoint_inner_left, decayIntegral_apply hK, ← hG, inner_smul_left, inner_smul_right, ha1,
      mul_one, mul_one, add_comm, add_conj, map_inv₀, conj_ofReal]
    push_cast
    ring
  rw [h1] at h
  change 0 ≤ ħ⁻¹ * (2 * G.re) at h
  have := nonneg_of_mul_nonneg_right h (inv_pos.2 hħ)
  linarith

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [CompleteSpace H]

/-- **Spontaneous emission from a reversible evolution.** Let the atom start in `α g + β e` and the
field in the vacuum. In the limit of weak coupling the state of the atom in the rotating frame, at
the time `t = τ/λ²`, is the solution at the time `τ` of the Lindblad equation with the jump
`√Γ |g⟩⟨e|` and the excited level shifted by `Δ`, where `Γ = 2 Re G/ħ²` and
`Δ = δ/ħ + Im G/ħ²`. -/
theorem tendsto_rotatingAtom (hK : IntegrableOn (M.kernel ħ) (Ioi 0)) {α β : ℂ}
    {χ : ℝ → ℝ → AtomSpace μ}
    (hχ : ∀ lam, IsSchrodingerEvolution ħ (M.atomHamiltonian lam) (χ lam))
    (h0 : ∀ lam, χ lam 0
      = WithLp.toLp 2 (α, discreteState (EuclideanSpace.single () β)))
    (b : OrthonormalBasis (Fin 2) ℂ H) {Γ Δ : ℝ}
    (hΓ : Γ = 2 * (∫ u in Ioi 0, M.kernelEntry ħ u () ()).re / ħ ^ 2)
    (hΔ : Δ = M.shift () / ħ + (∫ u in Ioi 0, M.kernelEntry ħ u () ()).im / ħ ^ 2)
    {f : ℝ≥0 → DensityOperator H → DensityOperator H}
    (hf : IsGenerator f (levelGenerator b ![0, Δ]
      (fun i j => if i = 1 ∧ j = 0 then (√Γ : ℂ) else 0)))
    {ρ : DensityOperator H}
    (hρ : ρ.op = rankOne ℂ (α • b 0 + β • b 1) (α • b 0 + β • b 1))
    (τ : ℝ≥0) (i j : Fin 2) :
    Tendsto (fun lam => rotatingAtom (M.level / ħ) (τ / lam ^ 2) (χ lam (τ / lam ^ 2)) i j)
      (𝓝[≠] 0) (𝓝 ⟪b i, (f τ ρ).op (b j)⟫_ℂ) := by
  have hħ : 0 < ħ := (hχ 0).hbar_pos
  set G := ∫ u in Ioi 0, M.kernelEntry ħ u () () with hG
  have hΓ0 : 0 ≤ Γ := by
    have := M.re_integral_kernelEntry_nonneg hħ hK
    rw [← hG] at this
    rw [hΓ]
    positivity
  set c : Fin 2 → Fin 2 → ℂ := fun i j => if i = 1 ∧ j = 0 then (√Γ : ℂ) else 0 with hc
  -- the solution of the Lindblad equation
  have h01 : levelRates c 0 1 = 0 := by simp [levelRates, hc]
  have h10 : levelRates c 1 0 = Γ := by
    simp [levelRates, hc, Real.sq_sqrt hΓ0]
  have hρb : ∀ k l, ⟪b k, ρ.op (b l)⟫_ℂ = (![α, β] k) * conj (![α, β] l) := by
    have hb : ∀ k, ⟪b k, α • b 0 + β • b 1⟫_ℂ = ![α, β] k := by
      intro k
      rw [inner_add_right, inner_smul_right, inner_smul_right, b.inner_eq_ite, b.inner_eq_ite]
      fin_cases k <;> simp
    intro k l
    rw [hρ, rankOne_apply, inner_smul_right, hb, ← inner_conj_symm, hb, mul_comm]
  have hn : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 := by
    have h := population_zero_add_one b ρ
    rw [population, population, hρb, hρb] at h
    simpa [mul_conj', ← ofReal_pow] using h
  have hpop1 : population b (f τ ρ) 1 = ‖β‖ ^ 2 * Real.exp (-(Γ * τ)) := by
    have h1 : population b ρ 1 = ‖β‖ ^ 2 := by
      rw [population, hρb]
      simp [mul_conj']
      norm_cast
    rw [spontaneousEmission b _ c hf h01, h1, h10]
  have hreal : ∀ k, ⟪b k, (f τ ρ).op (b k)⟫_ℂ = (population b (f τ ρ) k : ℂ) := fun k =>
    Complex.eq_re_of_ofReal_le (r := 0)
      (by rw [Complex.ofReal_zero]; exact (f τ ρ).isPositive.inner_nonneg_right (b k))
  have h11 : ⟪b 1, (f τ ρ).op (b 1)⟫_ℂ = ((‖β‖ ^ 2 * Real.exp (-(Γ * τ)) : ℝ) : ℂ) := by
    rw [hreal, hpop1]
  have h00 : ⟪b 0, (f τ ρ).op (b 0)⟫_ℂ
      = ((‖α‖ ^ 2 + (‖β‖ ^ 2 - ‖β‖ ^ 2 * Real.exp (-(Γ * τ))) : ℝ) : ℂ) := by
    have := population_zero_add_one b (f τ ρ)
    rw [hreal, ofReal_inj]
    linarith
  have h10' : ⟪b 1, (f τ ρ).op (b 0)⟫_ℂ
      = cexp (τ * (-I * Δ - (Γ / 2 : ℝ))) * (β * conj α) := by
    rw [twoLevel_coherence b _ c hf, hρb]
    have hr : levelRates c 0 0 = 0 ∧ levelRates c 1 1 = 0 := by simp [levelRates, hc]
    rw [hr.1, hr.2, h01, h10]
    simp
  have h01' : ⟪b 0, (f τ ρ).op (b 1)⟫_ℂ = conj (⟪b 1, (f τ ρ).op (b 0)⟫_ℂ) := by
    rw [inner_conj_symm]
    exact ((f τ ρ).isPositive.isSymmetric _ _).symm
  -- the amplitude of the excited level
  set z : ℂ := cexp (τ * (-I * Δ - (Γ / 2 : ℝ))) with hz
  have hzn : ‖z‖ ^ 2 = Real.exp (-(Γ * τ)) := by
    rw [hz, norm_exp, ← Real.exp_natCast_mul]
    congr 1
    simp
    ring
  have hχF := fun lam => (M.atom_components (hχ lam)).2
  have hχ0 : ∀ lam, (χ lam 0).snd = discreteState (EuclideanSpace.single () β) := fun lam => by
    rw [h0]
    rfl
  have hfst : ∀ lam t, (χ lam t).fst = α := fun lam t => by
    rw [(M.atom_components (hχ lam)).1 t, h0]
    rfl
  set a : ℝ → ℂ := fun lam => (χ lam (τ / lam ^ 2)).snd.fst () with ha
  set θ : ℝ → ℂ := fun lam => cexp ((M.level / ħ * (τ / lam ^ 2) : ℝ) * I) with hθ
  have hlim : Tendsto (fun lam => θ lam * a lam) (𝓝[≠] 0) (𝓝 (z * β)) := by
    have h := (M.tendstoUniformlyOn_amplitude ħ hK hχF hχ0 τ).tendsto_at
      ⟨τ.coe_nonneg, le_rfl⟩
    have h' := ((EuclideanSpace.proj (𝕜 := ℂ) ()).continuous.tendsto _).comp h
    have hval : M.limitAmplitude ħ (EuclideanSpace.single () β) τ () = z * β := by
      rw [limitAmplitude_eq_exp hK, ← hG, PiLp.smul_apply, smul_eq_mul, hz]
      have h1 : (EuclideanSpace.single () β : EuclideanSpace ℂ Unit) () = β := by simp
      rw [h1]
      congr 2
      · have e : G = (G.re : ℂ) + (G.im : ℂ) * I := (re_add_im G).symm
        rw [hΓ, hΔ]
        conv_lhs => rw [e]
        push_cast
        ring
    change Tendsto _ _ (𝓝 (M.limitAmplitude ħ (EuclideanSpace.single () β) τ ())) at h'
    rw [hval] at h'
    refine h'.congr fun lam => ?_
    change cexp ((M.level * (τ / lam ^ 2) / ħ : ℝ) * I) * a lam
      = cexp ((M.level / ħ * (τ / lam ^ 2) : ℝ) * I) * a lam
    rw [div_mul_eq_mul_div]
  have hnorm : Tendsto (fun lam => ‖a lam‖ ^ 2) (𝓝[≠] 0)
      (𝓝 (‖β‖ ^ 2 * Real.exp (-(Γ * τ)))) := by
    have h := hlim.norm.pow 2
    rw [norm_mul, mul_pow, hzn, mul_comm] at h
    refine h.congr fun lam => ?_
    rw [norm_mul, hθ, norm_exp_ofReal_mul_I, one_mul]
  have hfield : ∀ lam, ‖(χ lam (τ / lam ^ 2)).snd.snd‖ ^ 2 = ‖β‖ ^ 2 - ‖a lam‖ ^ 2 := by
    intro lam
    have h1 := WithLp.prod_norm_sq_eq_of_L2 (χ lam (τ / lam ^ 2)).snd
    have h2 : ‖(χ lam (τ / lam ^ 2)).snd‖ = ‖β‖ := by
      rw [(hχF lam).norm_eq _ 0, hχ0, norm_discreteState, PiLp.norm_single]
    have h3 : ‖(χ lam (τ / lam ^ 2)).snd.fst‖ = ‖a lam‖ := by
      simp [EuclideanSpace.norm_eq, ha]
    rw [h2, h3] at h1
    linarith
  have h10lim : Tendsto (fun lam => a lam * conj α * θ lam) (𝓝[≠] 0)
      (𝓝 (z * (β * conj α))) := by
    have h := hlim.mul_const (conj α)
    rw [mul_assoc] at h
    exact h.congr fun lam => by ring
  fin_cases i <;> fin_cases j
  · change Tendsto (fun lam => (((‖(χ lam (τ / lam ^ 2)).fst‖ ^ 2
      + ‖(χ lam (τ / lam ^ 2)).snd.snd‖ ^ 2 : ℝ)) : ℂ)) _ (𝓝 ⟪b 0, (f τ ρ).op (b 0)⟫_ℂ)
    simp only [hfst, hfield, h00]
    exact (continuous_ofReal.tendsto _).comp
      (tendsto_const_nhds.add (tendsto_const_nhds.sub hnorm))
  · change Tendsto (fun lam => (χ lam (τ / lam ^ 2)).fst * conj (a lam) * conj (θ lam)) _
      (𝓝 ⟪b 0, (f τ ρ).op (b 1)⟫_ℂ)
    rw [h01', h10']
    refine ((continuous_conj.tendsto _).comp h10lim).congr fun lam => ?_
    simp only [Function.comp_apply, map_mul, conj_conj, hfst]
    ring
  · change Tendsto (fun lam => a lam * conj (χ lam (τ / lam ^ 2)).fst * θ lam) _
      (𝓝 ⟪b 1, (f τ ρ).op (b 0)⟫_ℂ)
    simp only [hfst, h10']
    exact h10lim
  · change Tendsto (fun lam => ((‖a lam‖ ^ 2 : ℝ) : ℂ)) _ (𝓝 ⟪b 1, (f τ ρ).op (b 1)⟫_ℂ)
    rw [h11]
    exact (continuous_ofReal.tendsto _).comp hnorm

end FriedrichsModel

end PhysicsMath.QuantumMechanics.DecayingStates
