module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import PhysicsMath.Mathematics.Tanhc
public import PhysicsMath.QuantumMechanics.Entropy.GibbsMatrix

/-!
# Hydrogen bonds: order destroyed by tunnelling

A proton in a hydrogen bond has two positions (`σ_z = ±1`) and tunnels between them with the
amplitude `Γ`; its neighbours act on it by the mean field `J m`, `m = ⟨σ_z⟩`. The Hamiltonian is
`-Γ σ_x - J m σ_z`, and self-consistency reads `m = (J m/e) tanh (e/T)`, `e = √(Γ² + J² m²)`. An
ordered solution `m > 0` exists exactly if `J tanh (Γ/T) > Γ`, and it is unique. For `Γ ≥ J` there is
none at any temperature; for `0 < Γ < J` there is one exactly below `T_c = Γ/artanh (Γ/J)`, and
`T_c → J` as `Γ → 0`.

## Physical assumptions
- de Gennes' model of the protons as two-level systems (an **input** that describes the system).
- The **mean-field approximation**: the interaction with the neighbours is replaced by the field
  `J m` of their mean value.
- The thermal state is the Gibbs state at the temperature `T` (`k_B = 1`).

## Main definitions
- `protonHamiltonian Γ J m`, `levelSplitting Γ J m`, `IsOrdered Γ J T m`, `curieTemperature`

## Main results
- `thermalExpectation_protonHamiltonian`: the self-consistency equation from the Gibbs state
- `exists_isOrdered_iff`, `IsOrdered.unique`, `not_isOrdered_of_le`
- `exists_isOrdered_iff_lt`, `tendsto_curieTemperature`

## Not covered
Fluctuations beyond the mean field, the coupling to the lattice, and the isotope effect in a
quantitative way.

## References
- P. G. de Gennes, *Collective motions of hydrogen bonds*, Solid State Commun. **1**, 132 (1963),
  doi 10.1016/0038-1098(63)90212-6
-/

@[expose] public section

open Real Set Filter Matrix PhysicsMath.Mathematics PhysicsMath.QuantumMechanics.Entropy
open scoped Topology

namespace PhysicsMath.CondensedMatter.Ferroelectrics

variable {Γ J m T : ℝ}

/-- The Hamiltonian `-Γ σ_x - J m σ_z` of one proton in the mean field. -/
noncomputable def protonHamiltonian (Γ J m : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-((J * m : ℝ) : ℂ), -(Γ : ℂ); -(Γ : ℂ), ((J * m : ℝ) : ℂ)]

theorem isHermitian_protonHamiltonian (Γ J m : ℝ) : (protonHamiltonian Γ J m).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;> simp [protonHamiltonian]

/-- Half the distance `e = √(Γ² + (J m)²)` of the two levels. -/
noncomputable def levelSplitting (Γ J m : ℝ) : ℝ := √(Γ ^ 2 + (J * m) ^ 2)

/-- **The self-consistency equation from the thermal state**: in the Gibbs state at the temperature
`T` the mean value of `σ_z` is `(J m/e) tanh (e/T)`. -/
theorem thermalExpectation_protonHamiltonian (Γ J m T : ℝ) :
    thermalExpectation (protonHamiltonian Γ J m) (isHermitian_protonHamiltonian Γ J m) T⁻¹
        !![1, 0; 0, -1]
      = ((J * m / levelSplitting Γ J m * tanh (levelSplitting Γ J m / T) : ℝ) : ℂ) := by
  -- the mixing angle
  set z : ℂ := ⟨J * m, Γ⟩ with hz
  have hnorm : ‖z‖ = levelSplitting Γ J m := by
    rw [Complex.norm_def, Complex.normSq_apply, levelSplitting, hz]
    exact congrArg _ (by ring)
  set e := levelSplitting Γ J m with he
  set θ := z.arg with hθ
  have hcos : e * cos θ = J * m := hnorm ▸ Complex.norm_mul_cos_arg z
  have hsin : e * sin θ = Γ := hnorm ▸ Complex.norm_mul_sin_arg z
  have hquot : J * m / e * tanh (e / T) = cos θ * tanh (e / T) := by
    rcases eq_or_ne e 0 with h0 | h0
    · rw [h0, zero_div, tanh_zero, mul_zero, mul_zero]
    · rw [← hcos, mul_div_cancel_left₀ _ h0]
  -- the eigenvectors
  set c := cos (θ / 2) with hc
  set d := sin (θ / 2) with hd
  have h1 : c ^ 2 + d ^ 2 = 1 := cos_sq_add_sin_sq _
  have h2 : c ^ 2 - d ^ 2 = cos θ := by
    have h := cos_two_mul' (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h
    rw [h]
  have h3 : 2 * d * c = sin θ := by
    have h := sin_two_mul (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at h
    rw [h]
  have h1' : (c : ℂ) ^ 2 + (d : ℂ) ^ 2 = 1 := by exact_mod_cast h1
  have h2' : (c : ℂ) ^ 2 - (d : ℂ) ^ 2 = (cos θ : ℂ) := by exact_mod_cast h2
  have hJ : ((J * m : ℝ) : ℂ) = e * ((c : ℂ) ^ 2 - (d : ℂ) ^ 2) := by
    rw [h2', ← hcos]
    push_cast
    ring
  have hG : (Γ : ℂ) = e * (2 * d * c) := by
    have h : Γ = e * (2 * d * c) := by rw [h3, hsin]
    exact_mod_cast h
  set U : Matrix (Fin 2) (Fin 2) ℂ := !![(c : ℂ), -(d : ℂ); (d : ℂ), (c : ℂ)] with hU
  have hstar : star U = !![(c : ℂ), (d : ℂ); -(d : ℂ), (c : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hU, -Complex.ofReal_cos, -Complex.ofReal_sin]
  have hUu : U ∈ unitaryGroup (Fin 2) ℂ := by
    rw [mem_unitaryGroup_iff, hstar, hU, mul_fin_two, one_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    · linear_combination h1'
    · ring
    · ring
    · linear_combination h1'
  have hD : diagonal (fun i => ((![-e, e] i : ℝ) : ℂ)) = !![-(e : ℂ), 0; 0, (e : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hMd : protonHamiltonian Γ J m
      = U * diagonal (fun i => ((![-e, e] i : ℝ) : ℂ)) * star U := by
    rw [hstar, hD, hU, mul_fin_two, mul_fin_two, protonHamiltonian, hJ, hG]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
  rw [thermalExpectation_conj_diagonal hUu (isHermitian_protonHamiltonian Γ J m) hMd]
  have hz' : star U * !![(1 : ℂ), 0; 0, -1] * U
      = !![(c : ℂ) ^ 2 - (d : ℂ) ^ 2, -(2 * c * d);
        -(2 * c * d), -((c : ℂ) ^ 2 - (d : ℂ) ^ 2)] := by
    rw [hstar, hU, mul_fin_two, mul_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;> ring
  have d00 : (star U * !![(1 : ℂ), 0; 0, -1] * U) 0 0 = (cos θ : ℂ) := by
    rw [hz', ← h2']
    rfl
  have d11 : (star U * !![(1 : ℂ), 0; 0, -1] * U) 1 1 = -(cos θ : ℂ) := by
    rw [hz', ← h2']
    rfl
  have key : J * m / e * tanh (e / T)
      = (Real.exp (-T⁻¹ * -e) * cos θ + Real.exp (-T⁻¹ * e) * -cos θ)
        / (Real.exp (-T⁻¹ * -e) + Real.exp (-T⁻¹ * e)) := by
    have e1 : -T⁻¹ * -e = e / T := by ring
    have e2 : -T⁻¹ * e = -(e / T) := by ring
    rw [hquot, e1, e2, tanh_eq]
    ring
  rw [key, Fin.sum_univ_two, Fin.sum_univ_two, d00, d11]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  push_cast
  ring

/-- An **ordered state**: a solution `m > 0` of the self-consistency equation. -/
structure IsOrdered (Γ J T m : ℝ) : Prop where
  pos : 0 < m
  selfConsistent :
    m = J * m / levelSplitting Γ J m * tanh (levelSplitting Γ J m / T)

private theorem lt_levelSplitting (hJ : 0 < J) (hm : 0 < m) :
    Γ < levelSplitting Γ J m := by
  refine Real.lt_sqrt_of_sq_lt ?_
  have := pow_pos (mul_pos hJ hm) 2
  linarith

/-- For `m > 0` the equation says that the splitting satisfies `e = J tanh (e/T)`. -/
private theorem isOrdered_iff (hΓ : 0 ≤ Γ) (hJ : 0 < J) :
    IsOrdered Γ J T m ↔
      0 < m ∧ J * tanh (levelSplitting Γ J m / T) = levelSplitting Γ J m := by
  refine ⟨fun h => ⟨h.pos, ?_⟩, fun ⟨hm, h⟩ => ⟨hm, ?_⟩⟩
  · have he : 0 < levelSplitting Γ J m := hΓ.trans_lt (lt_levelSplitting hJ h.pos)
    have h1 := h.selfConsistent
    set e := levelSplitting Γ J m
    refine mul_left_cancel₀ h.pos.ne' ?_
    have h2 : m * e = J * m * tanh (e / T) := by
      nth_rw 1 [h1]
      field_simp
    linear_combination -h2
  · have he : 0 < levelSplitting Γ J m := hΓ.trans_lt (lt_levelSplitting hJ hm)
    set e := levelSplitting Γ J m
    rw [div_mul_eq_mul_div, eq_div_iff he.ne']
    linear_combination (-m) * h

/-- The splitting of an ordered state lies above `Γ`, and then `J tanh (Γ/T) > Γ`. -/
private theorem lt_mul_tanh_of_solution (hΓ : 0 < Γ) (hJ : 0 < J) (hT : 0 < T) {e : ℝ}
    (he : Γ < e) (h : J * tanh (e / T) = e) : Γ < J * tanh (Γ / T) := by
  have he0 : 0 < e := hΓ.trans he
  have h1 : J / T * tanhc (e / T) = 1 := by
    rw [← mul_tanhc] at h
    refine mul_left_cancel₀ he0.ne' ?_
    linear_combination h
  have h2 : tanhc (e / T) < tanhc (Γ / T) :=
    strictAntiOn_tanhc (div_pos hΓ hT).le (div_pos he0 hT).le (div_lt_div_of_pos_right he hT)
  have h3 := mul_lt_mul_of_pos_left h2 (div_pos hJ hT)
  rw [h1] at h3
  have h4 := mul_lt_mul_of_pos_left h3 hΓ
  rw [← mul_tanhc (Γ / T)]
  linear_combination h4

/-- **The condition for order**: there is a solution `m > 0` exactly if `J tanh (Γ/T) > Γ`. -/
theorem exists_isOrdered_iff (hΓ : 0 < Γ) (hJ : 0 < J) (hT : 0 < T) :
    (∃ m, IsOrdered Γ J T m) ↔ Γ < J * tanh (Γ / T) := by
  constructor
  · rintro ⟨m, h⟩
    obtain ⟨hm, h1⟩ := (isOrdered_iff hΓ.le hJ).mp h
    exact lt_mul_tanh_of_solution hΓ hJ hT (lt_levelSplitting hJ hm) h1
  · intro h
    have hΓJ : Γ < J := by
      have h1 := mul_le_mul_of_nonneg_left (tanh_lt_one (Γ / T)).le hJ.le
      linarith
    have hc : Continuous fun e => J * tanh (e / T) - e :=
      (continuous_const.mul
        (Mathematics.continuous_tanh.comp (continuous_id.div_const T))).sub continuous_id
    have h2 : J * tanh (J / T) - J ≤ 0 := by
      have h1 := mul_le_mul_of_nonneg_left (tanh_lt_one (J / T)).le hJ.le
      linarith
    obtain ⟨e, ⟨he1, -⟩, he⟩ := intermediate_value_Icc' hΓJ.le hc.continuousOn
      ⟨h2, (sub_pos.mpr h).le⟩
    have he' : Γ < e := lt_of_le_of_ne he1 fun hh => (sub_pos.mpr h).ne' (hh ▸ he)
    have hm : 0 < √(e ^ 2 - Γ ^ 2) / J :=
      div_pos (Real.sqrt_pos.mpr (sub_pos.mpr (pow_lt_pow_left₀ he' hΓ.le two_ne_zero))) hJ
    have hs : levelSplitting Γ J (√(e ^ 2 - Γ ^ 2) / J) = e := by
      rw [levelSplitting, mul_div_cancel₀ _ hJ.ne',
        Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ hΓ.le he'.le 2)), add_sub_cancel,
        Real.sqrt_sq (hΓ.le.trans he'.le)]
    refine ⟨_, (isOrdered_iff hΓ.le hJ).mpr ⟨hm, ?_⟩⟩
    rw [hs]
    exact sub_eq_zero.mp he

/-- **The ordered state is unique.** -/
theorem IsOrdered.unique {m' : ℝ} (hΓ : 0 ≤ Γ) (hJ : 0 < J) (hT : 0 < T)
    (h : IsOrdered Γ J T m) (h' : IsOrdered Γ J T m') : m = m' := by
  obtain ⟨hm, h1⟩ := (isOrdered_iff hΓ hJ).mp h
  obtain ⟨hm', h1'⟩ := (isOrdered_iff hΓ hJ).mp h'
  have key : ∀ k, 0 < k → J * tanh (levelSplitting Γ J k / T) = levelSplitting Γ J k →
      tanhc (levelSplitting Γ J k / T) = T / J := fun k hk hk' => by
    have he : 0 < levelSplitting Γ J k := hΓ.trans_lt (lt_levelSplitting hJ hk)
    set e := levelSplitting Γ J k
    rw [← mul_tanhc] at hk'
    rw [eq_div_iff hJ.ne']
    have h2 : e * (tanhc (e / T) * J) = e * T := by
      have h3 : J * (e / T * tanhc (e / T)) * T = e * T := by rw [hk']
      rw [← h3]
      field_simp
    exact mul_left_cancel₀ he.ne' h2
  have he : levelSplitting Γ J m / T = levelSplitting Γ J m' / T :=
    strictAntiOn_tanhc.injOn (div_nonneg (sqrt_nonneg _) hT.le)
      (div_nonneg (sqrt_nonneg _) hT.le) ((key m hm h1).trans (key m' hm' h1').symm)
  rw [div_left_inj₀ hT.ne', levelSplitting, levelSplitting,
    Real.sqrt_inj (by positivity) (by positivity), add_right_inj,
    pow_left_inj₀ (mul_pos hJ hm).le (mul_pos hJ hm').le two_ne_zero] at he
  exact mul_left_cancel₀ hJ.ne' he

/-- **Tunnelling destroys the order**: for `Γ ≥ J` there is no ordered state at any
temperature. -/
theorem not_isOrdered_of_le (hJ : 0 < J) (hT : 0 < T) (h : J ≤ Γ) (m : ℝ) :
    ¬IsOrdered Γ J T m := fun hm => by
  have h1 := (exists_isOrdered_iff (hJ.trans_le h) hJ hT).mp ⟨m, hm⟩
  have h2 := mul_lt_mul_of_pos_left (tanh_lt_one (Γ / T)) hJ
  linarith

/-- The temperature `Γ/artanh (Γ/J)` below which the protons order. -/
noncomputable def curieTemperature (Γ J : ℝ) : ℝ := Γ / artanh (Γ / J)

private theorem artanh_pos' {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : 0 < artanh x := by
  have h := strictMonoOn_artanh (a := 0) (by constructor <;> norm_num)
    (b := x) ⟨by linarith, h1⟩ h0
  rwa [artanh_zero] at h

/-- **The transition temperature**: for `0 < Γ < J` there is an ordered state exactly for
`T < Γ/artanh (Γ/J)`. -/
theorem exists_isOrdered_iff_lt (hΓ : 0 < Γ) (hΓJ : Γ < J) (hT : 0 < T) :
    (∃ m, IsOrdered Γ J T m) ↔ T < curieTemperature Γ J := by
  have hJ : 0 < J := hΓ.trans hΓJ
  have hx : Γ / J ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [div_pos hΓ hJ], (div_lt_one hJ).mpr hΓJ⟩
  have ha := artanh_pos' (div_pos hΓ hJ) hx.2
  rw [exists_isOrdered_iff hΓ hJ hT, curieTemperature, lt_div_iff₀ ha, ← lt_div_iff₀' hT,
    ← div_lt_iff₀' hJ]
  conv_lhs => rw [← tanh_artanh hx]
  exact strictMono_tanh.lt_iff_lt

example : ∃ m, IsOrdered 1 2 (curieTemperature 1 2 / 2) m := by
  have h : 0 < curieTemperature 1 2 :=
    div_pos one_pos (artanh_pos' (by norm_num) (by norm_num))
  exact (exists_isOrdered_iff_lt one_pos one_lt_two (half_pos h)).mpr (half_lt_self h)

/-- Without tunnelling the transition temperature is that of the Ising mean field:
`T_c → J` as `Γ → 0`. -/
theorem tendsto_curieTemperature (hJ : 0 < J) :
    Tendsto (fun Γ => curieTemperature Γ J) (𝓝[>] 0) (𝓝 J) := by
  have hat : ContinuousAt artanh 0 := by
    have h : ContinuousAt (fun x : ℝ => 1 / 2 * log ((1 + x) / (1 - x))) 0 := by
      refine continuousAt_const.mul (ContinuousAt.log ?_ (by norm_num))
      exact (continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) (by norm_num)
    refine h.congr ?_
    filter_upwards [Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos] with x hx
    exact (artanh_eq_half_log hx).symm
  have h1 : Tendsto (fun Γ => J * tanhc (artanh (Γ / J))) (𝓝[>] 0) (𝓝 J) := by
    have h2 : Tendsto (fun Γ : ℝ => Γ / J) (𝓝[>] 0) (𝓝 0) := by
      have h := ((continuous_id.div_const J).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using h
    have h3 := hat.tendsto.comp h2
    rw [artanh_zero] at h3
    have h4 := ((continuous_tanhc.tendsto 0).comp h3).const_mul J
    rwa [tanhc_zero, mul_one] at h4
  refine h1.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hJ] with Γ hΓ
  have hx : Γ / J ∈ Ioo (-1 : ℝ) 1 :=
    ⟨by linarith [div_pos hΓ.1 hJ], (div_lt_one hJ).mpr hΓ.2⟩
  have ha := artanh_pos' (div_pos hΓ.1 hJ) hx.2
  rw [curieTemperature, tanhc_of_ne_zero ha.ne', tanh_artanh hx]
  field_simp

end PhysicsMath.CondensedMatter.Ferroelectrics
