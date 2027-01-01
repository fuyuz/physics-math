module

public import PhysicsMath.CondensedMatter.LatticeVibrations.SoundWaves

/-!
# Sound waves for general couplings of finite range

Equal masses `m` on the periodic lattice, coupled by a translation invariant potential energy of
finite range,

`V = ½ ∑ₓ ∑_{r ∈ R} K r (q (x + r) - q x)²`,

with a finite set `R` of integer vectors and constants `K r` of either sign. The waves of
`Crystal.lean` are still the normal modes, with

`ω(θ)² = (4/m) ∑_{r ∈ R} K r sin² (π θ·r)`.

If the quadratic form `Q(θ) = ∑ K r (θ·r)²` is positive definite, then `ω(θ)² ≈ 4π² Q(θ)/m` as
`θ → 0`: sound waves with a speed that may depend on the direction.

## Physical assumptions
- The principle of stationary action (through `OscillatingSystem`).

## Not covered
Counting the modes and the heat capacity for these couplings.

## Main results
- `couplingModes`: the normal modes
- `tendsto_couplingDispersionSq_div`: `ω(θ)² / (4π² Q(θ)/m) → 1`

## References
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 22
-/

@[expose] public section

open Real Filter PhysicsMath.Mathematics PhysicsMath.ClassicalMechanics.Oscillations
open scoped Topology

namespace PhysicsMath.CondensedMatter.LatticeVibrations

variable {d N : ℕ}

/-- `θ·r` for an integer vector `r`. -/
def pairing (θ : Fin d → ℝ) (r : Fin d → ℤ) : ℝ := ∑ i, θ i * r i

/-- The squared frequency `ω(θ)² = (4/m) ∑ K r sin² (π θ·r)`. -/
noncomputable def couplingDispersionSq (m : ℝ) (R : Finset (Fin d → ℤ)) (K : (Fin d → ℤ) → ℝ)
    (θ : Fin d → ℝ) : ℝ :=
  4 / m * ∑ r ∈ R, K r * sin (π * pairing θ r) ^ 2

/-- The quadratic form `Q(θ) = ∑ K r (θ·r)²` of the couplings at long wavelength. -/
def couplingForm (R : Finset (Fin d → ℤ)) (K : (Fin d → ℤ) → ℝ) (θ : Fin d → ℝ) : ℝ :=
  ∑ r ∈ R, K r * pairing θ r ^ 2

/-- The lattice vector `r` on the periodic lattice. -/
def latticeVector (r : Fin d → ℤ) : Site d N := fun i => (r i : ZMod N)

variable [NeZero N]

/-- The system with couplings `K r` between the sites `x` and `x + r`. -/
noncomputable def couplingSystem (m : ℝ) (hm : 0 < m) (R : Finset (Fin d → ℤ))
    (K : (Fin d → ℤ) → ℝ) : OscillatingSystem (Site d N → ℝ) where
  mass := (crystal d hm 0).mass
  mass_symm := (crystal d hm 0).mass_symm
  mass_pos := (crystal d hm 0).mass_pos
  stiffness := (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    LinearMap.mk₂ ℝ (fun v w : Site d N → ℝ => ∑ r ∈ R, K r
        * ∑ x, (v (x + latticeVector r) - v x) * (w (x + latticeVector r) - w x))
      (fun a b c => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun x _ => by simp only [Pi.add_apply]; ring))
      (fun s a b => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_eq_mul, mul_left_comm, Finset.mul_sum (a := s)]
        exact congrArg _ (Finset.sum_congr rfl fun x _ => by
          simp only [Pi.smul_apply, smul_eq_mul]; ring))
      (fun a b c => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        exact congrArg _ (Finset.sum_congr rfl fun x _ => by simp only [Pi.add_apply]; ring))
      (fun s a b => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_eq_mul, mul_left_comm, Finset.mul_sum (a := s)]
        exact congrArg _ (Finset.sum_congr rfl fun x _ => by
          simp only [Pi.smul_apply, smul_eq_mul]; ring))).toContinuousLinearMap
  stiffness_symm v w := Finset.sum_congr rfl fun r _ =>
    congrArg _ (Finset.sum_congr rfl fun x _ => mul_comm _ _)

theorem planeWave_latticeVector (k : Site d N) (r : Fin d → ℤ) :
    planeWave k (latticeVector r) + planeWave k (-latticeVector r)
      = ((2 * cos (2 * (π * pairing (latticePoint k) r)) : ℝ) : ℂ) := by
  set j : ℤ := ∑ i, ((k i).val : ℤ) * r i with hj
  have h1 : (∑ i, k i * latticeVector (N := N) r i) = (j : ZMod N) := by
    rw [hj]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [latticeVector, ZMod.natCast_zmod_val]
  have h2 : planeWave k (-latticeVector r) = (starRingEnd ℂ) (planeWave k (latticeVector r)) := by
    rw [planeWave, planeWave, ← AddChar.map_neg_eq_conj, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply, mul_neg])
  have h3 : (2 * π * Complex.I * j / N : ℂ)
      = ((2 * (π * pairing (latticePoint k) r) : ℝ) : ℂ) * Complex.I := by
    have : pairing (latticePoint k) r = (j : ℝ) / N := by
      rw [pairing, hj, Int.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by
        rw [latticePoint, Int.cast_mul, Int.cast_natCast, div_mul_eq_mul_div]
    rw [this]
    push_cast
    ring
  rw [h2, Complex.add_conj, planeWave, h1, ZMod.stdAddChar_coe, h3, Complex.exp_ofReal_mul_I_re]

/-- The real waves are eigenvectors of the stiffness matrix. -/
theorem couplingSystem_stiffness_casWave {m : ℝ} (hm : 0 < m) (R : Finset (Fin d → ℤ))
    (K : (Fin d → ℤ) → ℝ) (k : Site d N) (w : Site d N → ℝ) :
    (couplingSystem m hm R K).stiffness (casWave k) w
      = (∑ r ∈ R, K r * (4 * sin (π * pairing (latticePoint k) r) ^ 2))
        * ∑ x, casWave k x * w x := by
  change ∑ r ∈ R, K r
    * ∑ x, (casWave k (x + latticeVector r) - casWave k x) * (w (x + latticeVector r) - w x) = _
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  set a : Site d N := latticeVector r with ha
  -- summation by parts
  have hparts : ∑ x, (casWave k (x + a) - casWave k x) * (w (x + a) - w x)
      = ∑ x, (2 * casWave k x - casWave k (x + a) - casWave k (x - a)) * w x := by
    have h1 : ∑ x, (casWave k (x + a) - casWave k x) * w (x + a)
        = ∑ x, (casWave k x - casWave k (x - a)) * w x := by
      rw [← Equiv.sum_comp (Equiv.addRight a) fun x => (casWave k x - casWave k (x - a)) * w x]
      simp [add_sub_cancel_right]
    simp only [mul_sub]
    rw [Finset.sum_sub_distrib, h1, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  -- the wave is an eigenfunction of the difference operator
  have heig : ∀ x, 2 * casWave k x - casWave k (x + a) - casWave k (x - a)
      = 4 * sin (π * pairing (latticePoint k) r) ^ 2 * casWave k x := by
    intro x
    have h4 : 4 * sin (π * pairing (latticePoint k) r) ^ 2
        = 2 - 2 * cos (2 * (π * pairing (latticePoint k) r)) := by
      rw [cos_two_mul']
      linear_combination (2 : ℝ) * sin_sq_add_cos_sq (π * pairing (latticePoint k) r)
    have h := planeWave_latticeVector k r
    rw [← ha] at h
    have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    rw [Complex.add_re, Complex.ofReal_re] at hre
    rw [Complex.add_im, Complex.ofReal_im] at him
    rw [h4, casWave, casWave, casWave, sub_eq_add_neg x, planeWave_add, planeWave_add,
      Complex.mul_re, Complex.mul_im, Complex.mul_re, Complex.mul_im]
    linear_combination (-((planeWave k x).re + (planeWave k x).im)) * hre
      + ((planeWave k x).im - (planeWave k x).re) * him
  rw [hparts, mul_assoc, Finset.mul_sum (a := 4 * sin (π * pairing (latticePoint k) r) ^ 2)]
  exact congrArg _ (Finset.sum_congr rfl fun x _ => by rw [heig, mul_assoc])

/-- **The normal modes for general couplings** are the same waves, with `μ_k = ω(k/N)²`. -/
noncomputable def couplingModes {m : ℝ} (hm : 0 < m) (R : Finset (Fin d → ℤ))
    (K : (Fin d → ℤ) → ℝ) : NormalModes (couplingSystem (N := N) m hm R K) (Site d N) where
  basis := modeBasis d N hm
  eigenvalue k := couplingDispersionSq m R K (latticePoint k)
  mass_eq i j := (crystalModes d N hm 0).mass_eq i j
  stiffness_eq k l := by
    have h : (couplingSystem m hm R K).stiffness (modeBasis d N hm k)
        = couplingDispersionSq m R K (latticePoint k)
          • (couplingSystem m hm R K).mass (modeBasis d N hm k) := by
      refine ContinuousLinearMap.ext fun w => ?_
      rw [_root_.smul_apply, coe_modeBasis, modeVector, map_smul, map_smul, _root_.smul_apply,
        _root_.smul_apply, couplingSystem_stiffness_casWave]
      have hM : (couplingSystem m hm R K).mass (casWave k) w = m * ∑ x, casWave k x * w x := by
        change (crystal d hm 0).mass (casWave k) w = _
        rw [crystal, latticeSystem_mass_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => mul_assoc _ _ _
      have e : ∑ r ∈ R, K r * (4 * sin (π * pairing (latticePoint k) r) ^ 2)
          = couplingDispersionSq m R K (latticePoint k) * m := by
        rw [couplingDispersionSq, mul_right_comm, div_mul_cancel₀ _ hm.ne', Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hM, e]
      simp only [smul_eq_mul]
      ring
    rw [h, _root_.smul_apply]
    have hm' : (couplingSystem m hm R K).mass (modeBasis d N hm k) (modeBasis d N hm l)
        = if k = l then 1 else 0 := (crystalModes d N hm 0).mass_eq k l
    rw [hm', smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- **Sound waves**: if `Q` is positive definite, `ω(θ)²/(4π² Q(θ)/m) → 1` as `θ → 0`. -/
theorem tendsto_couplingDispersionSq_div {m : ℝ} (hm : m ≠ 0)
    (R : Finset (Fin d → ℤ)) (K : (Fin d → ℤ) → ℝ)
    (hQ : ∀ θ : Fin d → ℝ, θ ≠ 0 → 0 < couplingForm R K θ) :
    Tendsto (fun θ => couplingDispersionSq m R K θ / (4 * π ^ 2 * couplingForm R K θ / m))
      (𝓝[≠] 0) (𝓝 1) := by
  rcases eq_zero_or_neZero d with rfl | _
  · have : ({0}ᶜ : Set (Fin 0 → ℝ)) = ∅ :=
      Set.eq_empty_of_forall_notMem fun θ h => h (Subsingleton.elim _ _)
    rw [this, nhdsWithin_empty]
    exact tendsto_bot
  have hpair : ∀ r : Fin d → ℤ, Continuous fun θ : Fin d → ℝ => pairing θ r := fun r => by
    unfold pairing
    fun_prop
  have hQc : Continuous (couplingForm R K) := by
    unfold couplingForm
    exact continuous_finsetSum _ fun r _ => continuous_const.mul ((hpair r).pow 2)
  have hhom : ∀ (t : ℝ) (θ : Fin d → ℝ), couplingForm R K (t • θ) = t ^ 2 * couplingForm R K θ := by
    intro t θ
    rw [couplingForm, couplingForm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have : pairing (t • θ) r = t * pairing θ r := by
      rw [pairing, pairing, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
    rw [this]
    ring
  -- `Q(θ) ≥ κ |θ|²`
  obtain ⟨κ, hκ, hlow⟩ : ∃ κ > 0, ∀ θ : Fin d → ℝ, κ * ‖θ‖ ^ 2 ≤ couplingForm R K θ := by
    have hne : (Metric.sphere (0 : Fin d → ℝ) 1).Nonempty :=
      NormedSpace.sphere_nonempty.2 zero_le_one
    obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : Fin d → ℝ) 1).exists_isMinOn hne hQc.continuousOn
    have hu1 : ‖u‖ = 1 := by simpa using hu
    have hu0 : u ≠ 0 := fun h => by simp [h] at hu1
    refine ⟨couplingForm R K u, hQ u hu0, fun θ => ?_⟩
    rcases eq_or_ne θ 0 with rfl | h
    · simp [couplingForm, pairing]
    have hn : ‖θ‖ ≠ 0 := norm_ne_zero_iff.2 h
    have hs : ‖θ‖⁻¹ • θ ∈ Metric.sphere (0 : Fin d → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]
    have h' := isMinOn_iff.1 hmin _ hs
    rw [hhom, inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity)] at h'
    exact h'
  -- `|pairing θ r| ≤ B |θ|`
  set S : ℝ := ∑ r ∈ R, |K r| * (∑ i, |(r i : ℝ)|) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have hpb : ∀ (θ : Fin d → ℝ) r, |pairing θ r| ≤ (∑ i, |(r i : ℝ)|) * ‖θ‖ := fun θ r => by
    rw [pairing, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm θ i) (abs_nonneg _)
  -- the frequencies in terms of `sinc`
  set F : (Fin d → ℝ) → ℝ := fun θ =>
    ∑ r ∈ R, K r * (sinc (π * pairing θ r) * pairing θ r) ^ 2 with hF
  have hsin : ∀ θ, couplingDispersionSq m R K θ = 4 * π ^ 2 * F θ / m := by
    intro θ
    have h : ∀ x : ℝ, sin (π * x) ^ 2 = π ^ 2 * (sinc (π * x) * x) ^ 2 := by
      intro x
      rcases eq_or_ne (π * x) 0 with h | h
      · have h0 : x = 0 := (mul_eq_zero.1 h).resolve_left pi_ne_zero
        simp [h0]
      · have h0 : x ≠ 0 := right_ne_zero_of_mul h
        rw [sinc_of_ne_zero h]
        field_simp
    have e : ∑ r ∈ R, K r * sin (π * pairing θ r) ^ 2 = π ^ 2 * F θ := by
      rw [hF, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by rw [h]; ring
    rw [couplingDispersionSq, e]
    ring
  have key : Tendsto (fun θ => F θ / couplingForm R K θ) (𝓝[≠] 0) (𝓝 1) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    set η := ε * κ / (2 * (S + 1)) with hη
    have hη0 : 0 < η := by positivity
    have hs : ∀ᶠ θ : Fin d → ℝ in 𝓝 0, ∀ r ∈ R, |sinc (π * pairing θ r) ^ 2 - 1| < η := by
      refine (eventually_all_finset R).2 fun r _ => ?_
      have hc : Continuous fun θ : Fin d → ℝ => sinc (π * pairing θ r) ^ 2 :=
        (continuous_sinc.comp (continuous_const.mul (hpair r))).pow 2
      have h := Metric.tendsto_nhds.1 (hc.tendsto 0) η hη0
      have h0 : pairing (0 : Fin d → ℝ) r = 0 := by simp [pairing]
      simpa [h0, Real.dist_eq] using h
    filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with θ h hθ
    have hθ0 : θ ≠ 0 := hθ
    have hQθ := hQ θ hθ0
    have hdiff : |F θ - couplingForm R K θ| ≤ η * S * ‖θ‖ ^ 2 := by
      rw [hF, couplingForm, ← Finset.sum_sub_distrib, hS, Finset.mul_sum, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r hr => ?_)
      have e : K r * (sinc (π * pairing θ r) * pairing θ r) ^ 2 - K r * pairing θ r ^ 2
          = K r * pairing θ r ^ 2 * (sinc (π * pairing θ r) ^ 2 - 1) := by ring
      rw [e, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (pairing θ r))]
      have h1 : pairing θ r ^ 2 ≤ ((∑ i, |(r i : ℝ)|) * ‖θ‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hpb θ r) 2
      refine (mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (h r hr).le
        (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    rw [Real.dist_eq, div_sub_one hQθ.ne', abs_div, abs_of_pos hQθ, div_lt_iff₀ hQθ]
    refine hdiff.trans_lt ?_
    have h2 : η * S ≤ ε * κ / 2 := by
      have h3 : η * (S + 1) = ε * κ / 2 := by
        rw [hη]
        field_simp
      nlinarith
    have h4 : 0 < ‖θ‖ ^ 2 := pow_pos (norm_pos_iff.2 hθ0) 2
    have h5 := mul_le_mul_of_nonneg_right h2 h4.le
    have h6 := mul_le_mul_of_nonneg_left (hlow θ) hε.le
    have h7 : 0 < ε * κ * ‖θ‖ ^ 2 := mul_pos (mul_pos hε hκ) h4
    nlinarith
  refine key.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with θ hθ
  have h1 := (hQ θ hθ).ne'
  have h3 := pi_ne_zero
  rw [hsin]
  field_simp

end PhysicsMath.CondensedMatter.LatticeVibrations
