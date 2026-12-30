module

public import PhysicsMath.QuantumMechanics.OneDimension.Tunnelling
public import PhysicsMath.QuantumMechanics.Semiclassics.WentzelKramersBrillouin

/-!
# The prefactor of tunnelling through a barrier with steep edges

Let the barrier `V` be twice continuously differentiable on `[a, b]`, `a < b`, with `V > E > 0`
there, and `V = 0` outside. It jumps at both ends. Then the transmission probability satisfies

`T(ħ) e^{2S/ħ} → 16 E √((V_a - E)(V_b - E)) / (V_a V_b)` for `ħ → 0⁺`,

`S = ∫_a^b √(2m(V - E))`, where `V_a`, `V_b` are the values of `V` inside the barrier at its ends.
`Tunnelling.lean` gives the exponential factor for barriers of any shape; here the prefactor is
determined, which depends only on the jumps.

## Physical assumptions
Those of `Scattering.lean`. The smoothness of the potential inside the barrier and the jumps at
its ends are inputs that describe the system.

## Main results
- `Scatterer.tendsto_transmission_mul_exp`
- `Scatterer.tendsto_normSq_mul_exp`: the same for the transmission amplitude of the scattering
  solutions

## Not covered
Barriers with soft turning points, where `V = E`: there the prefactor is different.

## References
- F. W. J. Olver, *Error bounds for the Liouville–Green (or WKB) approximation*, Proc. Camb. Phil.
  Soc. **57**, 790 (1961)
-/

@[expose] public section

open Set Filter Topology

namespace PhysicsMath.QuantumMechanics.OneDimension.Scatterer

open Mathematics Semiclassics Complex

variable (S : Scatterer) {E : ℝ}

/-- On the barrier the solution `χ` agrees with a solution of the equation with the continuous
coefficient `2m(V - E)/ħ²`. -/
private theorem exists_classical_solution (ħ E : ℝ) :
    ∃ η ξ : ℝ → ℂ, IsStationaryState S.mass ħ S.inner E η ξ ∧
      η S.right = 1 ∧ ξ S.right = I * S.wavenumber ħ E ∧
      η S.left = S.rightSolution ħ E S.left ∧ ξ S.left = S.rightDeriv ħ E S.left := by
  have hc := continuous_waveCoefficient S.continuous_inner S.mass ħ E
  obtain ⟨η, ξ, h, h0, h1⟩ := hasSecondOrderSolutions_of_continuous (E := ℂ) hc S.right 1
    (I * S.wavenumber ħ E)
  have e := IsSecondOrderSolution.eqOn_Icc (S.isState_rightSolution ħ E) h
    (S.isRegularCoefficient_coefficient ħ E) (a := S.left) (b := S.right)
    (fun x hx => by
      rw [waveCoefficient, waveCoefficient, potential,
        indicator_of_mem (Ioo_subset_Icc_self hx)])
    ((S.rightSolution_right ħ E).trans h0.symm) ((S.rightDeriv_right ħ E).trans h1.symm)
  exact ⟨η, ξ, h, h0, h1, (e.1 ⟨le_rfl, S.left_le_right⟩).symm,
    (e.2 ⟨le_rfl, S.left_le_right⟩).symm⟩

/-- **The prefactor of tunnelling**: `T e^{2S/ħ} → 16 E √((V_a - E)(V_b - E))/(V_a V_b)`. -/
theorem tendsto_transmission_mul_exp (hE : 0 < E) (hab : S.left < S.right) {dV ddV : ℝ → ℝ}
    (h1 : ∀ x ∈ Icc S.left S.right, HasDerivAt S.inner (dV x) x)
    (h2 : ∀ x ∈ Icc S.left S.right, HasDerivAt dV (ddV x) x)
    (h3 : ContinuousOn ddV (Icc S.left S.right))
    (hV : ∀ x ∈ Icc S.left S.right, E < S.inner x) :
    Tendsto (fun ħ => S.transmission ħ E
        * Real.exp (2 * (∫ x in S.left..S.right, S.momentum E x) / ħ)) (𝓝[>] 0)
      (𝓝 (16 * E * √((S.inner S.left - E) * (S.inner S.right - E))
        / (S.inner S.left * S.inner S.right))) := by
  have hm := S.mass_pos
  set a := S.left with ha
  set b := S.right with hb
  set P := decayMomentumOf (a := a) (b := b) (m := S.mass) (E := E) hm S.inner dV ddV
    S.continuous_inner h1 h2 h3 hV with hP
  have am : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
  have bm : b ∈ Icc a b := ⟨hab.le, le_rfl⟩
  have Pp : ∀ x, P.p x = S.momentum E x := fun _ => rfl
  have Psq : ∀ x ∈ Icc a b, P.p x ^ 2 = 2 * S.mass * (S.inner x - E) := fun x hx =>
    Real.sq_sqrt (mul_pos (mul_pos two_pos hm) (sub_pos.2 (hV x hx))).le
  set I₀ := ∫ x in a..b, S.momentum E x with hI
  have act : P.action b = I₀ := rfl
  have I0 : 0 < I₀ := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      ((S.continuous_momentum E).intervalIntegrable _ _) (fun x hx => ?_) hab
    exact P.pos x (Ioo_subset_Icc_self hx)
  set p₀ := √(2 * S.mass * E) with hp₀
  have p0 : 0 < p₀ := Real.sqrt_pos.2 (mul_pos (mul_pos two_pos hm) hE)
  set κa := P.p a with hκa
  set κb := P.p b with hκb
  have κa0 : 0 < κa := P.pos a am
  have κb0 : 0 < κb := P.pos b bm
  set Aa := P.amp a with hAa
  set Ab := P.amp b with hAb
  have Aa0 : 0 < Aa := P.amp_pos am
  have Ab0 : 0 < Ab := P.amp_pos bm
  -- the two constants of the exponential solutions, read off at the right end
  set α : ℝ → ℂ := fun ħ => ((√κb : ℝ) + ((ħ * P.damp b : ℝ) - I * (p₀ * Ab : ℝ))) / 2 with hα
  set β : ℝ → ℂ := fun ħ => ((√κb : ℝ) - ((ħ * P.damp b : ℝ) - I * (p₀ * Ab : ℝ))) / 2 with hβ
  set α₀ : ℂ := ((√κb : ℝ) - I * (p₀ * Ab : ℝ)) / 2 with hα₀
  have αlim : Tendsto α (𝓝[>] 0) (𝓝 α₀) := by
    have c : Continuous α := by
      simp only [hα]
      fun_prop
    refine (c.tendsto' 0 _ ?_).mono_left nhdsWithin_le_nhds
    simp only [hα, hα₀, zero_mul, ofReal_zero, zero_sub, ← sub_eq_add_neg]
  have βlim : Tendsto β (𝓝[>] 0) (𝓝 (β 0)) := by
    have c : Continuous β := by
      simp only [hβ]
      fun_prop
    exact (c.tendsto 0).mono_left nhdsWithin_le_nhds
  -- the solution and its values at the left end
  choose η ξ hs hr hr' hl hl' using fun ħ => S.exists_classical_solution ħ E
  set θ : ℝ → ℝ := fun ħ => I₀ / ħ with hθ
  have θlim : Tendsto θ (𝓝[>] 0) atTop := by
    simp only [hθ, div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop I0
  have decay : Tendsto (fun ħ => Real.exp (-(2 * θ ħ))) (𝓝[>] 0) (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (θlim.const_mul_atTop two_pos)
  set u : ℝ → ℂ := fun ħ => Real.exp (-θ ħ) • ((√κa : ℝ) * η ħ a) with hu
  set v : ℝ → ℂ := fun ħ => Real.exp (-θ ħ) • ((ħ * P.damp a : ℝ) * η ħ a
    - (ħ * Aa : ℝ) * ξ ħ a) with hv
  have bounds : ∀ ħ, 0 < ħ →
      ‖u ħ - (α ħ + Real.exp (-(2 * θ ħ)) • β ħ)‖
          ≤ (‖α ħ‖ + ‖β ħ‖) * (Real.exp (ħ / 2 * P.control b) - 1) ∧
        ‖v ħ - (α ħ - Real.exp (-(2 * θ ħ)) • β ħ)‖
          ≤ 2 * ((‖α ħ‖ + ‖β ħ‖) * (Real.exp (ħ / 2 * P.control b) - 1)) := by
    intro ħ hħ
    set Q := P.reflect with hQ
    set χ : ℝ → ℂ := fun t => η ħ (-t) with hχ
    set χ' : ℝ → ℂ := fun t => -ξ ħ (-t) with hχ'
    have nb : -b ∈ Icc (-b) (-a) := ⟨le_rfl, neg_le_neg hab.le⟩
    have na : -a ∈ Icc (-b) (-a) := ⟨neg_le_neg hab.le, le_rfl⟩
    have dχ : ∀ t ∈ Icc (-b) (-a), HasDerivAt χ (χ' t) t := fun t _ => by
      simpa [Function.comp_def, χ, χ'] using ((hs ħ).hasDerivAt (-t)).scomp t (hasDerivAt_neg t)
    have dχ' : ∀ t ∈ Icc (-b) (-a), HasDerivAt χ' ((Q.p t / ħ) ^ 2 • χ t) t := fun t ht => by
      have := (hasDerivAt_deriv_of_forbidden P (hs ħ) S.continuous_inner Psq (-t)
        ⟨le_neg.1 ht.2, neg_le.1 ht.1⟩).scomp t (hasDerivAt_neg t)
      simpa [Function.comp_def, χ, χ', Q, SmoothPositive.reflect] using this.fun_neg
    have qs : ∀ x ∈ Icc a b, Q.scaled χ (-x) = (√(P.p x) : ℝ) * η ħ x := fun x _ => by
      simp [SmoothPositive.scaled, Q, SmoothPositive.reflect, χ, real_smul]
    have qd : ∀ x, ħ • Q.scaledDeriv χ χ' (-x)
        = (ħ * P.damp x : ℝ) * η ħ x - (ħ * P.amp x : ℝ) * ξ ħ x := fun x => by
      rw [SmoothPositive.scaledDeriv, hQ, P.reflect_amp, P.reflect_damp]
      simp only [hχ, hχ', neg_neg, real_smul]
      push_cast
      ring
    have k : ħ * S.wavenumber ħ E = p₀ := by
      rw [wavenumber, mul_div_cancel₀ _ hħ.ne']
    have at_b : ħ • Q.scaledDeriv χ χ' (-b)
        = (ħ * P.damp b : ℝ) - I * (p₀ * Ab : ℝ) := by
      rw [qd, hr, hr', ← k, ← hAb]
      push_cast
      ring
    have d0 : Q.scaled χ (-b) = α ħ + β ħ := by
      rw [qs b bm, hr, mul_one, ← hκb]
      simp only [hα, hβ]
      ring
    have d1 : ħ • Q.scaledDeriv χ χ' (-b) = α ħ - β ħ := by
      rw [at_b]
      simp only [hα, hβ]
      ring
    have main := Q.norm_sub_exponential_le hħ dχ dχ' d0 d1 (-a) na
    have eact : Q.action (-a) = I₀ := by
      rw [hQ, P.reflect_action, act, P.action_left, sub_zero]
    have ectl : Q.control (-a) = P.control b := by
      have : P.control a = 0 := intervalIntegral.integral_same
      rw [hQ, P.reflect_control am, this, sub_zero]
    rw [eact, ectl, qs a am, qd a, ← hκa, ← hAa] at main
    exact main
  have err : Tendsto (fun ħ => (‖α ħ‖ + ‖β ħ‖) * (Real.exp (ħ / 2 * P.control b) - 1))
      (𝓝[>] 0) (𝓝 0) := by
    have c : Continuous fun ħ : ℝ => Real.exp (ħ / 2 * P.control b) - 1 := by fun_prop
    have e : Tendsto (fun ħ => Real.exp (ħ / 2 * P.control b) - 1) (𝓝[>] 0) (𝓝 0) :=
      (c.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    simpa using (αlim.norm.add βlim.norm).mul e
  have tail : Tendsto (fun ħ => Real.exp (-(2 * θ ħ)) • β ħ) (𝓝[>] 0) (𝓝 0) := by
    simpa using decay.smul βlim
  have ulim : Tendsto u (𝓝[>] 0) (𝓝 α₀) := by
    have h : Tendsto (fun ħ => u ħ - (α ħ + Real.exp (-(2 * θ ħ)) • β ħ)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ err
      filter_upwards [self_mem_nhdsWithin] with ħ hħ
      exact (bounds ħ hħ).1
    have := h.add (αlim.add tail)
    rw [add_zero, zero_add] at this
    exact this.congr fun ħ => sub_add_cancel _ _
  have vlim : Tendsto v (𝓝[>] 0) (𝓝 α₀) := by
    have h : Tendsto (fun ħ => v ħ - (α ħ - Real.exp (-(2 * θ ħ)) • β ħ)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun ħ => 2 * ((‖α ħ‖ + ‖β ħ‖)
        * (Real.exp (ħ / 2 * P.control b) - 1))) ?_ (by simpa using err.const_mul 2)
      filter_upwards [self_mem_nhdsWithin] with ħ hħ
      exact (bounds ħ hħ).2
    have := h.add (αlim.sub tail)
    rw [sub_zero, zero_add] at this
    exact this.congr fun ħ => sub_add_cancel _ _
  -- the values of `χ` and `ħ χ'`
  set c₁ : ℂ := α₀ / (√κa : ℝ) with hc₁
  set c₂ : ℂ := -((√κa : ℝ) * α₀) with hc₂
  have sκ : (√κa : ℂ) ≠ 0 := ofReal_ne_zero.2 (Real.sqrt_pos.2 κa0).ne'
  have Aa' : Aa = (√κa)⁻¹ := rfl
  have lim₁ : Tendsto (fun ħ => Real.exp (-θ ħ) • η ħ a) (𝓝[>] 0) (𝓝 c₁) := by
    refine (ulim.div_const (√κa : ℂ)).congr fun ħ => ?_
    simp only [hu, real_smul]
    field_simp
  have lim₂ : Tendsto (fun ħ => Real.exp (-θ ħ) • ((ħ : ℂ) * ξ ħ a)) (𝓝[>] 0) (𝓝 c₂) := by
    have hz : Tendsto (fun ħ : ℝ => ((ħ * P.damp a * √κa : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have c : Continuous fun ħ : ℝ => ((ħ * P.damp a * √κa : ℝ) : ℂ) := by fun_prop
      exact (c.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
    have := (hz.mul lim₁).sub (vlim.const_mul (√κa : ℂ))
    rw [zero_mul, zero_sub] at this
    refine this.congr fun ħ => ?_
    simp only [hv, real_smul, Aa']
    push_cast
    field_simp
    ring
  have total : Tendsto (fun ħ => 4 / (2 * Real.exp (-(2 * θ ħ))
      + normSq (Real.exp (-θ ħ) • η ħ a)
      + normSq (Real.exp (-θ ħ) • ((ħ : ℂ) * ξ ħ a)) / p₀ ^ 2)) (𝓝[>] 0)
      (𝓝 (4 / (2 * 0 + normSq c₁ + normSq c₂ / p₀ ^ 2))) := by
    have n1 := (continuous_normSq.tendsto _).comp lim₁
    have n2 := (continuous_normSq.tendsto _).comp lim₂
    refine tendsto_const_nhds.div (((decay.const_mul 2).add n1).add (n2.div_const _)) ?_
    have c10 : c₁ ≠ 0 := by
      refine div_ne_zero (fun h => ?_) sκ
      have := congrArg re h
      simp [hα₀] at this
      exact (Real.sqrt_pos.2 κb0).ne' this
    have h1 := normSq_pos.2 c10
    have h2 := normSq_nonneg c₂
    have : 0 ≤ normSq c₂ / p₀ ^ 2 := div_nonneg h2 (sq_nonneg _)
    linarith
  have value : 4 / (2 * 0 + normSq c₁ + normSq c₂ / p₀ ^ 2)
      = 16 * E * √((S.inner a - E) * (S.inner b - E)) / (S.inner a * S.inner b) := by
    have ka := Psq a am
    have kb := Psq b bm
    rw [← hκa] at ka
    rw [← hκb] at kb
    have p2 : p₀ ^ 2 = 2 * S.mass * E := Real.sq_sqrt (mul_pos (mul_pos two_pos hm) hE).le
    have Ab2 : Ab ^ 2 = κb⁻¹ := by
      have := P.amp_sq_mul bm
      rw [← hAb, ← hκb] at this
      exact eq_inv_of_mul_eq_one_left this
    have na : normSq α₀ = (κb + p₀ ^ 2 / κb) / 4 := by
      have e : α₀ = ((√κb / 2 : ℝ) : ℂ) + ((-(p₀ * Ab) / 2 : ℝ) : ℂ) * I := by
        rw [hα₀]
        push_cast
        ring
      rw [e, normSq_add_mul_I, div_pow, div_pow, neg_sq, mul_pow, Real.sq_sqrt κb0.le, Ab2]
      ring
    have n1 : normSq c₁ = normSq α₀ / κa := by
      rw [hc₁, normSq_div, normSq_ofReal, Real.mul_self_sqrt κa0.le]
    have n2 : normSq c₂ = κa * normSq α₀ := by
      rw [hc₂, normSq_neg, normSq_mul, normSq_ofReal, Real.mul_self_sqrt κa0.le]
    have Va : S.inner a = (p₀ ^ 2 + κa ^ 2) / (2 * S.mass) := by
      rw [p2, ka]
      field_simp
      ring
    have Vb : S.inner b = (p₀ ^ 2 + κb ^ 2) / (2 * S.mass) := by
      rw [p2, kb]
      field_simp
      ring
    have root : √((S.inner a - E) * (S.inner b - E)) = κa * κb / (2 * S.mass) := by
      have e : (S.inner a - E) * (S.inner b - E) = (κa * κb / (2 * S.mass)) ^ 2 := by
        rw [div_pow, mul_pow, ka, kb]
        field_simp
      rw [e, Real.sqrt_sq (div_nonneg (mul_nonneg κa0.le κb0.le) (mul_pos two_pos hm).le)]
    have Ee : E = p₀ ^ 2 / (2 * S.mass) := by
      rw [p2]
      field_simp
    have s1 : p₀ ^ 2 + κa ^ 2 ≠ 0 := (add_pos (pow_pos p0 2) (pow_pos κa0 2)).ne'
    have s2 : p₀ ^ 2 + κb ^ 2 ≠ 0 := (add_pos (pow_pos p0 2) (pow_pos κb0 2)).ne'
    have s3 : κb * κb + p₀ ^ 2 ≠ 0 := by
      rw [← pow_two, add_comm]
      exact s2
    rw [root, Va, Vb, n1, n2, na]
    conv_rhs => arg 1; arg 1; arg 2; rw [Ee]
    field_simp
    ring
  rw [value] at total
  refine total.congr fun ħ => ?_
  have e1 : ∀ z : ℂ, normSq (Real.exp (-θ ħ) • z) = Real.exp (-(2 * θ ħ)) * normSq z := fun z => by
    rw [real_smul, normSq_mul, normSq_ofReal, ← Real.exp_add]
    ring_nf
  have e2 : Real.exp (2 * I₀ / ħ) = (Real.exp (-(2 * θ ħ)))⁻¹ := by
    rw [← Real.exp_neg, neg_neg, hθ, mul_div_assoc]
  have k : normSq (S.rightDeriv ħ E a) / S.wavenumber ħ E ^ 2
      = normSq ((ħ : ℂ) * ξ ħ a) / p₀ ^ 2 := by
    rw [ha, ← hl', wavenumber, ← hp₀, div_pow, normSq_mul, normSq_ofReal, div_div_eq_mul_div]
    ring
  have hx := (Real.exp_pos (-(2 * θ ħ))).ne'
  rw [transmission, e2, k, e1, e1, ← ha, ← hl ħ, ← ha]
  field_simp

/-- The same for the transmission amplitudes `t(ħ)` of the scattering solutions. -/
theorem tendsto_normSq_mul_exp (hE : 0 < E) (hab : S.left < S.right) {dV ddV : ℝ → ℝ}
    (h1 : ∀ x ∈ Icc S.left S.right, HasDerivAt S.inner (dV x) x)
    (h2 : ∀ x ∈ Icc S.left S.right, HasDerivAt dV (ddV x) x)
    (h3 : ContinuousOn ddV (Icc S.left S.right))
    (hV : ∀ x ∈ Icc S.left S.right, E < S.inner x) {ψ φ : ℝ → ℝ → ℂ} {r t : ℝ → ℂ}
    (h : ∀ ħ, 0 < ħ → S.IsScattering ħ E (ψ ħ) (φ ħ) (r ħ) (t ħ)) :
    Tendsto (fun ħ => normSq (t ħ)
        * Real.exp (2 * (∫ x in S.left..S.right, S.momentum E x) / ħ)) (𝓝[>] 0)
      (𝓝 (16 * E * √((S.inner S.left - E) * (S.inner S.right - E))
        / (S.inner S.left * S.inner S.right))) := by
  refine (S.tendsto_transmission_mul_exp hE hab h1 h2 h3 hV).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ħ hħ
  rw [IsScattering.normSq_eq_transmission S hħ hE (h ħ hħ)]

end PhysicsMath.QuantumMechanics.OneDimension.Scatterer
