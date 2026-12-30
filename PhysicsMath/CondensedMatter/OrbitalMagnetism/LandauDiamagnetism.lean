module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import PhysicsMath.CondensedMatter.OrbitalMagnetism.LevelPotential

/-!
# Landau's diamagnetism

For electrons with the band `ħ²k²/2m*` and spins of the moment `eħ/2m` the susceptibilities
`χ = -∂²Ω/∂B²` at `B = 0` of the orbital motion and of the spins are related by

`χ_Landau = -(m/m*)²/3 χ_Pauli`,

in particular `χ_Landau = -χ_Pauli/3` for free electrons, at every temperature, in two dimensions
and, after integration over the motion along the field, in three.

## Physical assumptions
Those of `LevelPotential.lean`, with `g = m*/2πħ²`. The spins have the moment of an electron of
mass `m` (`g`-factor two). The orbital and the spin parts are computed separately; the
susceptibility is taken at fixed `μ`. Along the field the electron moves freely with the mass `m*`.

## Main definitions
- `alongField`, `HasSusceptibility`

## Main results
- `landau_pauli_plane`, `landau_pauli_space`

## Not covered
The joint spectrum `ħω(n + ½) ± ħeB/2m` and the terms of higher order in `B`, in particular the
de Haas–van Alphen oscillations in three dimensions.

## References
- L. Landau, *Diamagnetismus der Metalle*, Z. Phys. **64**, 629 (1930)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*
-/

@[expose] public section

open MeasureTheory Set Filter Real
open PhysicsMath.Mathematics
open scoped Topology

namespace PhysicsMath.CondensedMatter.OrbitalMagnetism

variable {g T μ : ℝ}

/-! ### Three dimensions -/

/-- The grand potential per volume: every momentum `ħk` along the field, with the energy
`ħ²k²/2m`, lowers the chemical potential of the motion across it. -/
noncomputable def alongField (Ω : ℝ → ℝ) (ħ m μ : ℝ) : ℝ :=
  ∫ k : ℝ, Ω (μ - ħ ^ 2 * k ^ 2 / (2 * m)) / (2 * π)

variable {ħ m : ℝ}

private theorem along_le (hm : 0 < m) (μ k : ℝ) : μ - ħ ^ 2 * k ^ 2 / (2 * m) ≤ μ :=
  sub_le_self _ (div_nonneg (by positivity) (by positivity))

private theorem integrable_exp_along (hħ : ħ ≠ 0) (hm : 0 < m) (hT : 0 < T) (μ : ℝ) :
    Integrable fun k : ℝ => exp ((μ - ħ ^ 2 * k ^ 2 / (2 * m)) / T) := by
  have b : 0 < ħ ^ 2 / (2 * m * T) := by
    have := sq_pos_of_ne_zero hħ
    positivity
  refine ((integrable_exp_neg_mul_sq b).const_mul (exp (μ / T))).congr (ae_of_all _ fun k => ?_)
  dsimp only
  rw [← exp_add]
  congr 1
  ring

/-- A potential that is continuous and bounded by `C e^{μ/T}` is integrable along the field. -/
private theorem integrable_along (hħ : ħ ≠ 0) (hm : 0 < m) (hT : 0 < T) (μ : ℝ) {Ω : ℝ → ℝ}
    {C : ℝ} (c : Continuous fun k : ℝ => Ω (μ - ħ ^ 2 * k ^ 2 / (2 * m)))
    (le : ∀ ν ≤ μ, |Ω ν| ≤ C * exp (ν / T)) :
    Integrable fun k : ℝ => Ω (μ - ħ ^ 2 * k ^ 2 / (2 * m)) / (2 * π) := by
  refine (Integrable.mono' ((integrable_exp_along hħ hm hT μ).const_mul C)
    c.aestronglyMeasurable (ae_of_all _ fun k => ?_)).div_const _
  exact le _ (along_le hm μ k)

private theorem continuous_integral_levelLog (hT : 0 < T) {u : ℝ → ℝ} (hu : Continuous u) {μ : ℝ}
    (le : ∀ k, u k ≤ μ) (a : ℝ) :
    Continuous fun k => ∫ ε in Ioi 0, levelLog (u k) T (ε + a) := by
  refine continuous_of_dominated (bound := fun ε => exp ((μ - a - ε) / T))
    (fun k => ((continuous_levelLog (u k) T).comp
      (continuous_add_const a)).aestronglyMeasurable)
    (fun k => ae_of_all _ fun ε => ?_) (integrableOn_exp_level hT _ 0) (ae_of_all _ fun ε => ?_)
  · rw [Real.norm_of_nonneg (levelLog_nonneg _ _ _)]
    refine (levelLog_le _ _ _).trans (exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hT.le))
    linarith [le k]
  · unfold levelLog
    refine Continuous.log (by fun_prop) fun k => ?_
    positivity

private theorem integral_levelLog_shift_le (hT : 0 < T) (ν a : ℝ) :
    |∫ ε in Ioi 0, levelLog ν T (ε + a)| ≤ T * exp (-a / T) * exp (ν / T) := by
  have e : T * exp (-a / T) * exp (ν / T) = ∫ ε in Ioi 0, exp ((ν - a - ε) / T) := by
    rw [integral_exp_level hT, mul_assoc, ← exp_add]
    congr 2
    ring
  rw [e, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (integrableOn_exp_level hT _ 0) (ae_of_all _ fun ε => ?_)
  rw [Real.norm_of_nonneg (levelLog_nonneg _ _ _)]
  refine (levelLog_le _ _ _).trans_eq ?_
  congr 1
  ring

private theorem integrable_zeroField_along (hg : 0 ≤ g) (hħ : ħ ≠ 0) (hm : 0 < m) (hT : 0 < T)
    (μ : ℝ) :
    Integrable fun k : ℝ => zeroFieldPotential g T (μ - ħ ^ 2 * k ^ 2 / (2 * m)) / (2 * π) := by
  refine integrable_along hħ hm hT μ (Ω := zeroFieldPotential g T) (C := T * (2 * g) * T)
    ?_ fun ν _ => ?_
  · have c := continuous_integral_levelLog hT
      (u := fun k => μ - ħ ^ 2 * k ^ 2 / (2 * m)) (by fun_prop) (along_le hm μ) 0
    simp only [add_zero] at c
    exact continuous_const.mul c
  · have le := integral_levelLog_shift_le hT ν 0
    simp only [add_zero, neg_zero, zero_div, exp_zero, mul_one] at le
    rw [zeroFieldPotential, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ T * (2 * g)),
      mul_assoc (T * (2 * g))]
    exact mul_le_mul_of_nonneg_left le (by positivity)

private theorem integrable_spin_along (hg : 0 ≤ g) (hħ : ħ ≠ 0) (hm : 0 < m) (hT : 0 < T)
    (μ h : ℝ) :
    Integrable fun k : ℝ => spinPotential g T (μ - ħ ^ 2 * k ^ 2 / (2 * m)) h / (2 * π) := by
  refine integrable_along hħ hm hT μ (Ω := fun ν => spinPotential g T ν h)
    (C := T * g * (T * exp (-(h / 2) / T) + T * exp (h / 2 / T))) ?_ fun ν _ => ?_
  · have c := fun a => continuous_integral_levelLog hT
      (u := fun k => μ - ħ ^ 2 * k ^ 2 / (2 * m)) (by fun_prop) (along_le hm μ) a
    simp only [spinPotential, sub_eq_add_neg _ (h / 2)]
    exact continuous_const.mul ((c _).add (c _))
  · have p := integral_levelLog_shift_le hT ν (h / 2)
    have q := integral_levelLog_shift_le hT ν (-(h / 2))
    rw [neg_neg] at q
    simp only [spinPotential, sub_eq_add_neg _ (h / 2)]
    rw [abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hT.le hg), mul_assoc (T * g), add_mul]
    exact mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add p q))
      (mul_nonneg hT.le hg)

private theorem integrable_orbital_along (hg : 0 ≤ g) (hħ : ħ ≠ 0) (hm : 0 < m) (hT : 0 < T)
    (μ : ℝ) {h : ℝ} (hh : 0 < h) :
    Integrable fun k : ℝ => orbitalPotential g T (μ - ħ ^ 2 * k ^ 2 / (2 * m)) h / (2 * π) := by
  set w := fun n : ℕ => h * exp (-(h * (n + 1 / 2)) / T) with hw
  have summ : Summable w := by
    have r : Summable fun n : ℕ => exp (-(h / T)) ^ n :=
      summable_geometric_of_lt_one (exp_pos _).le
        (exp_lt_one_iff.2 (neg_lt_zero.2 (div_pos hh hT)))
    refine (r.mul_left (h * exp (-(h / 2) / T))).congr fun n => ?_
    rw [hw]
    dsimp only
    rw [← exp_natCast_mul, mul_assoc, ← exp_add]
    congr 2
    ring
  have le : ∀ (ν : ℝ) (n : ℕ),
      ‖h * levelLog ν T (h * (n + 1 / 2))‖ ≤ exp (ν / T) * w n := by
    intro ν n
    rw [Real.norm_of_nonneg (mul_nonneg hh.le (levelLog_nonneg _ _ _)), hw]
    refine (mul_le_mul_of_nonneg_left (levelLog_le _ _ _) hh.le).trans_eq ?_
    rw [mul_left_comm, ← exp_add]
    congr 2
    ring
  refine integrable_along hħ hm hT μ (Ω := fun ν => orbitalPotential g T ν h)
    (C := T * (2 * g) * ∑' n, w n) ?_ fun ν _ => ?_
  · refine continuous_const.mul (continuous_tsum (u := fun n => exp (μ / T) * w n)
      (fun n => ?_) (summ.mul_left _) fun n k => ?_)
    · unfold levelLog
      refine continuous_const.mul (Continuous.log (by fun_prop) fun k => ?_)
      positivity
    · refine (le _ n).trans (mul_le_mul_of_nonneg_right (exp_le_exp.2
        (div_le_div_of_nonneg_right (along_le hm μ k) hT.le)) ?_)
      exact mul_nonneg hh.le (exp_pos _).le
  · rw [orbitalPotential, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ T * (2 * g)),
      mul_assoc (T * (2 * g))]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← Real.norm_eq_abs, mul_comm, ← tsum_mul_left]
    exact tsum_of_norm_bounded (summ.mul_left _).hasSum (le ν)

/-- The expansion in the field may be carried out under the integral over `k`. -/
private theorem tendsto_along (hħ : ħ ≠ 0) (hm : 0 < m) (hT : 0 < T) (μ : ℝ)
    {Ω : ℝ → ℝ → ℝ} {Ω₀ a : ℝ → ℝ} {C : ℝ}
    (int : ∀ h, 0 < h → Integrable fun k : ℝ => Ω (μ - ħ ^ 2 * k ^ 2 / (2 * m)) h / (2 * π))
    (int0 : Integrable fun k : ℝ => Ω₀ (μ - ħ ^ 2 * k ^ 2 / (2 * m)) / (2 * π))
    (bound : ∀ ν h, 0 < h → h ≤ 1 → |(Ω ν h - Ω₀ ν) / h ^ 2| ≤ C * exp (ν / T))
    (lim : ∀ ν, Tendsto (fun h => (Ω ν h - Ω₀ ν) / h ^ 2) (𝓝[>] 0) (𝓝 (a ν))) :
    Tendsto (fun h => (alongField (fun ν => Ω ν h) ħ m μ - alongField Ω₀ ħ m μ) / h ^ 2)
      (𝓝[>] 0) (𝓝 (alongField a ħ m μ)) := by
  have dom := tendsto_integral_filter_of_dominated_convergence (μ := volume) (l := 𝓝[>] (0 : ℝ))
    (F := fun h k => (Ω (μ - ħ ^ 2 * k ^ 2 / (2 * m)) h / (2 * π)
      - Ω₀ (μ - ħ ^ 2 * k ^ 2 / (2 * m)) / (2 * π)) / h ^ 2)
    (f := fun k => a (μ - ħ ^ 2 * k ^ 2 / (2 * m)) / (2 * π))
    (fun k => C * exp ((μ - ħ ^ 2 * k ^ 2 / (2 * m)) / T) / (2 * π))
    (eventually_mem_nhdsWithin.mono fun h hh =>
      (((int h hh).sub int0).div_const _).aestronglyMeasurable)
    (by
      filter_upwards [eventually_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds one_pos)] with h hh h1
      refine ae_of_all _ fun k => ?_
      rw [← sub_div, div_right_comm, norm_div,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π), Real.norm_eq_abs]
      exact div_le_div_of_nonneg_right (bound _ h hh h1) (by positivity))
    (((integrable_exp_along hħ hm hT μ).const_mul C).div_const _)
    (ae_of_all _ fun k => by
      refine ((lim (μ - ħ ^ 2 * k ^ 2 / (2 * m))).div_const (2 * π)).congr fun h => ?_
      rw [← sub_div, div_right_comm])
  refine dom.congr' (eventually_mem_nhdsWithin.mono fun h hh => ?_)
  simp only [alongField]
  rw [integral_div, integral_sub (int h hh) int0]

/-! ### The susceptibilities -/

/-- `Ω(B)` has the susceptibility `χ = -∂²Ω/∂B²` at zero field: `Ω(B) = Ω₀ - χB²/2 + o(B²)`. -/
def HasSusceptibility (Ω : ℝ → ℝ) (Ω₀ χ : ℝ) : Prop :=
  Tendsto (fun B => -2 * (Ω B - Ω₀) / B ^ 2) (𝓝[>] 0) (𝓝 χ)

private theorem hasSusceptibility_of_tendsto {Ω : ℝ → ℝ} {Ω₀ a c : ℝ} (hc : 0 < c)
    (lim : Tendsto (fun h => (Ω h - Ω₀) / h ^ 2) (𝓝[>] 0) (𝓝 a)) :
    HasSusceptibility (fun B => Ω (c * B)) Ω₀ (-2 * a * c ^ 2) := by
  have scale : Tendsto (fun B => c * B) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun B hB =>
      mem_Ioi.2 (mul_pos hc hB)⟩
    have h : Continuous fun B => c * B := by fun_prop
    have := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    rwa [mul_zero] at this
  refine (((lim.comp scale).const_mul (-2)).mul_const (c ^ 2)).congr'
    (eventually_mem_nhdsWithin.mono fun B (hB : 0 < B) => ?_)
  have := hc.ne'
  have := hB.ne'
  simp only [Function.comp_apply]
  field_simp

private theorem susceptibilities {e mstar : ℝ} (he : 0 < e) (hħ : 0 < ħ) (hm : 0 < m)
    (hs : 0 < mstar) {orbital spin : ℝ → ℝ} {Ω₀ C : ℝ}
    (lo : Tendsto (fun h => (orbital h - Ω₀) / h ^ 2) (𝓝[>] 0) (𝓝 (C / 12)))
    (ls : Tendsto (fun h => (spin h - Ω₀) / h ^ 2) (𝓝[>] 0) (𝓝 (-(C / 4)))) :
    HasSusceptibility (fun B => spin (ħ * e / m * B)) Ω₀ (C / 2 * (ħ * e / m) ^ 2) ∧
      HasSusceptibility (fun B => orbital (ħ * e / mstar * B)) Ω₀
        (-((m / mstar) ^ 2 / 3) * (C / 2 * (ħ * e / m) ^ 2)) := by
  constructor
  · have s := hasSusceptibility_of_tendsto (c := ħ * e / m) (by positivity) ls
    have v : -2 * -(C / 4) * (ħ * e / m) ^ 2 = C / 2 * (ħ * e / m) ^ 2 := by ring
    rwa [v] at s
  · have s := hasSusceptibility_of_tendsto (c := ħ * e / mstar) (by positivity) lo
    have v : -2 * (C / 12) * (ħ * e / mstar) ^ 2
        = -((m / mstar) ^ 2 / 3) * (C / 2 * (ħ * e / m) ^ 2) := by
      have := hm.ne'
      have := hs.ne'
      field_simp
      ring
    rwa [v] at s

/-- **Landau and Pauli in the plane**: for a band of mass `m*` and spins of mass `m`, with
`g = m*/2πħ²`, Pauli's susceptibility is `χ_P = g f(0) (ħe/m)²/2 > 0` and Landau's is
`-(m/m*)²/3 χ_P`. -/
theorem landau_pauli_plane {e mstar : ℝ} (he : 0 < e) (hħ : 0 < ħ) (hm : 0 < m)
    (hs : 0 < mstar) (hT : 0 < T) (μ : ℝ) :
    let g := mstar / (2 * π * ħ ^ 2)
    let χP := g * fermi (-μ / T) / 2 * (ħ * e / m) ^ 2
    0 < χP ∧
      HasSusceptibility (fun B => spinPotential g T μ (ħ * e / m * B))
        (zeroFieldPotential g T μ) χP ∧
      HasSusceptibility (fun B => orbitalPotential g T μ (ħ * e / mstar * B))
        (zeroFieldPotential g T μ) (-((m / mstar) ^ 2 / 3) * χP) := by
  intro g χP
  have g0 : 0 < g := by
    have := pi_pos
    positivity
  have f0 := fermi_pos (-μ / T)
  exact ⟨by positivity, susceptibilities he hħ hm hs (tendsto_orbitalPotential hT g μ)
    (tendsto_spinPotential hT g μ)⟩

/-- **Landau and Pauli in space**: after integration over the motion along the field, Pauli's
susceptibility is positive and Landau's is `-(m/m*)²/3` times it. -/
theorem landau_pauli_space {e mstar : ℝ} (he : 0 < e) (hħ : 0 < ħ) (hm : 0 < m)
    (hs : 0 < mstar) (hT : 0 < T) (μ : ℝ) :
    let g := mstar / (2 * π * ħ ^ 2)
    let χP := alongField (fun ν => g * fermi (-ν / T) / 2) ħ mstar μ * (ħ * e / m) ^ 2
    let Ω₀ := alongField (zeroFieldPotential g T) ħ mstar μ
    0 < χP ∧
      HasSusceptibility
        (fun B => alongField (fun ν => spinPotential g T ν (ħ * e / m * B)) ħ mstar μ) Ω₀ χP ∧
      HasSusceptibility
        (fun B => alongField (fun ν => orbitalPotential g T ν (ħ * e / mstar * B)) ħ mstar μ) Ω₀
        (-((m / mstar) ^ 2 / 3) * χP) := by
  intro g χP Ω₀
  have g0 : 0 < g := by
    have := pi_pos
    positivity
  set J := alongField (fun ν => g * fermi (-ν / T)) ħ mstar μ with hJ
  have half : alongField (fun ν => g * fermi (-ν / T) / 2) ħ mstar μ = J / 2 := by
    simp only [hJ, alongField, div_right_comm _ (2 : ℝ), integral_div]
  have J0 : 0 < J := by
    have c : Continuous fun k : ℝ => g * fermi (-(μ - ħ ^ 2 * k ^ 2 / (2 * mstar)) / T) :=
      continuous_const.mul (continuous_fermi.comp (by fun_prop))
    have int := integrable_along hħ.ne' hs hT μ (Ω := fun ν => g * fermi (-ν / T)) (C := g) c
      fun ν _ => by
        rw [abs_of_pos (mul_pos g0 (fermi_pos _))]
        refine mul_le_mul_of_nonneg_left ((fermi_le_exp_neg _).trans_eq ?_) g0.le
        congr 1
        ring
    have pos : ∀ k : ℝ, 0 < g * fermi (-(μ - ħ ^ 2 * k ^ 2 / (2 * mstar)) / T) / (2 * π) :=
      fun k => div_pos (mul_pos g0 (fermi_pos _)) (by positivity)
    exact integral_pos_of_integrable_nonneg_ne_zero (x := 0) (c.div_const _) int
      (fun k => (pos k).le) (pos 0).ne'
  have scale : ∀ d : ℝ, alongField (fun ν => g * fermi (-ν / T) / d) ħ mstar μ = J / d := by
    intro d
    simp only [hJ, alongField, div_right_comm _ d, integral_div]
  have lo := tendsto_along hħ.ne' hs hT μ (Ω := orbitalPotential g T)
    (Ω₀ := zeroFieldPotential g T) (a := fun ν => g * fermi (-ν / T) / 12) (C := g / 4)
    (fun h hh => integrable_orbital_along g0.le hħ.ne' hs hT μ hh)
    (integrable_zeroField_along g0.le hħ.ne' hs hT μ)
    (fun ν h hh _ => abs_orbitalPotential_le g0.le hT ν hh)
    fun ν => tendsto_orbitalPotential hT g ν
  have ls := tendsto_along hħ.ne' hs hT μ (Ω := spinPotential g T)
    (Ω₀ := zeroFieldPotential g T) (a := fun ν => g * fermi (-ν / T) / (-4))
    (C := g / 4 * exp (1 / (2 * T)))
    (fun h _ => integrable_spin_along g0.le hħ.ne' hs hT μ h)
    (integrable_zeroField_along g0.le hħ.ne' hs hT μ)
    (fun ν h hh h1 => abs_spinPotential_le g0.le hT ν hh h1)
    fun ν => by
      rw [div_neg]
      exact tendsto_spinPotential hT g ν
  rw [scale] at lo ls
  rw [div_neg] at ls
  have χ : χP = J / 2 * (ħ * e / m) ^ 2 := by
    simp only [χP, half]
  rw [χ]
  exact ⟨by positivity, susceptibilities he hħ hm hs lo ls⟩

end PhysicsMath.CondensedMatter.OrbitalMagnetism
