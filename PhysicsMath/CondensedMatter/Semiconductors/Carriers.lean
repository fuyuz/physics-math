module

public import PhysicsMath.CondensedMatter.Electrons.ElectronGas
public import PhysicsMath.Mathematics.FermiMonotone

/-!
# Electrons and holes in equilibrium: the law of mass action

A semiconductor has two bands of states, separated by a gap: the conduction band above `E_c`,
with the density of states `g_c`, and the valence band below `E_v < E_c`, with `g_v` (states per
volume and energy, both spins counted). At the temperature `T` (`k_B = 1`) and the chemical
potential `μ` the densities of the electrons in the conduction band and of the holes, the empty
states of the valence band, are

`n = ∫ g_c(ε) f((ε - μ)/T) dε`, `p = ∫ g_v(ε) (1 - f((ε - μ)/T)) dε`,

with the Fermi function `f`. If `μ` lies in the gap and far from both edges compared with `T`,
they are close to **Boltzmann's values** `n_B`, `p_B`, whose product does not depend on `μ`:
`n_B p_B = n_i(T)²`, the **law of mass action**. Exactly, `n p ≤ n_i²` for every `μ`.

## Physical assumptions
- The principle of maximum entropy, through the Fermi–Dirac occupation of each one-particle state.
- Independent electrons whose states form two bands with given densities of states: an input that
  describes the model, not derived from the bands of a crystal here.

## Main definitions
- `TwoBands`: the densities of states and the band edges
- `electronDensity`, `holeDensity`
- `boltzmannElectronDensity`, `boltzmannHoleDensity`, `intrinsicDensity`

## Main results
- `strictMono_electronDensity`, `strictAnti_holeDensity`, `continuous_electronDensity`,
  `continuous_holeDensity` and their limits for `μ → ±∞`
- `boltzmannElectronDensity_sub_le`, `boltzmannHoleDensity_sub_le`: the error of Boltzmann's values
- `boltzmann_massAction`: `n_B p_B = n_i²`
- `electronDensity_mul_holeDensity_le`, `intrinsic_sq_sub_le`: **the law of mass action** and
  its error

## Not covered
Interactions between the carriers (which shrink the gap), heavily doped crystals, magnetic fields.

## References
- A. H. Wilson, *The theory of electronic semi-conductors*, Proc. R. Soc. Lond. A **133**, 458
  (1931)
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Semiconductors

open Real MeasureTheory Set Filter PhysicsMath.Mathematics PhysicsMath.CondensedMatter.Electrons
open scoped Topology

/-- The two bands of a semiconductor. -/
structure TwoBands where
  /-- The density of states of the conduction band. -/
  gc : ℝ → ℝ
  /-- The density of states of the valence band. -/
  gv : ℝ → ℝ
  /-- The lower edge of the conduction band. -/
  Ec : ℝ
  /-- The upper edge of the valence band. -/
  Ev : ℝ
  /-- `g_c` is a density of states. -/
  conduction : IsDensityOfStates gc
  /-- `g_v`, seen from above, is a density of states. -/
  valence : IsDensityOfStates fun x => gv (-x)
  /-- There are no states of the conduction band below `E_c`. -/
  gc_eq_zero : ∀ ε < Ec, gc ε = 0
  /-- There are no states of the valence band above `E_v`. -/
  gv_eq_zero : ∀ ε, Ev < ε → gv ε = 0
  /-- There is a gap. -/
  gap : Ev < Ec
  /-- The conduction band has states. -/
  gc_ne : ¬gc =ᵐ[volume] 0
  /-- The valence band has states. -/
  gv_ne : ¬(fun x => gv (-x)) =ᵐ[volume] 0

/-- The density of electrons in the conduction band. -/
noncomputable def electronDensity (B : TwoBands) (μ T : ℝ) : ℝ := fermiIntegral B.gc μ T

/-- The density of holes, the empty states of the valence band. -/
noncomputable def holeDensity (B : TwoBands) (μ T : ℝ) : ℝ :=
  ∫ ε, B.gv ε * (1 - fermi ((ε - μ) / T))

/-- Boltzmann's approximation to the density of electrons. -/
noncomputable def boltzmannElectronDensity (B : TwoBands) (μ T : ℝ) : ℝ :=
  boltzmannIntegral B.gc μ T

/-- Boltzmann's approximation to the density of holes, `∫ g_v e^{-(μ - ε)/T}`. -/
noncomputable def boltzmannHoleDensity (B : TwoBands) (μ T : ℝ) : ℝ :=
  boltzmannIntegral (fun x => B.gv (-x)) (-μ) T

/-- The **intrinsic density** `n_i(T)`, the geometric mean of Boltzmann's values. -/
noncomputable def intrinsicDensity (B : TwoBands) (T : ℝ) : ℝ :=
  √(boltzmannElectronDensity B 0 T * boltzmannHoleDensity B 0 T)

variable (B : TwoBands) {μ T : ℝ}

/-- The holes are the electrons of the band turned upside down. -/
theorem holeDensity_eq_fermiIntegral (μ T : ℝ) :
    holeDensity B μ T = fermiIntegral (fun x => B.gv (-x)) (-μ) T := by
  rw [holeDensity, fermiIntegral,
    ← integral_neg_eq_self (fun ε => B.gv (-ε) * fermi ((ε - -μ) / T))]
  refine integral_congr_ae (ae_of_all _ fun ε => ?_)
  dsimp only
  rw [neg_neg, ← fermi_neg, ← neg_div]
  ring_nf

theorem integrable_holeDensity (μ : ℝ) (hT : 0 < T) :
    Integrable fun ε => B.gv ε * (1 - fermi ((ε - μ) / T)) := by
  refine ((integrable_fermiIntegral B.valence.toIsCutoffGrowth (-μ) hT).comp_neg).congr
    (ae_of_all _ fun ε => ?_)
  dsimp only
  rw [neg_neg, ← fermi_neg, ← neg_div]
  ring_nf

theorem electronDensity_pos (μ : ℝ) (hT : 0 < T) : 0 < electronDensity B μ T :=
  fermiIntegral_pos B.conduction.toIsCutoffGrowth B.conduction.nonneg B.gc_ne μ hT

theorem holeDensity_pos (μ : ℝ) (hT : 0 < T) : 0 < holeDensity B μ T := by
  rw [holeDensity_eq_fermiIntegral]
  exact fermiIntegral_pos B.valence.toIsCutoffGrowth B.valence.nonneg B.gv_ne _ hT

/-- **The number of electrons grows with the chemical potential.** -/
theorem strictMono_electronDensity (hT : 0 < T) : StrictMono fun μ => electronDensity B μ T :=
  strictMono_fermiIntegral B.conduction.toIsCutoffGrowth B.conduction.nonneg B.gc_ne hT

/-- **The number of holes falls with the chemical potential.** -/
theorem strictAnti_holeDensity (hT : 0 < T) : StrictAnti fun μ => holeDensity B μ T := by
  intro μ ν h
  simp only [holeDensity_eq_fermiIntegral]
  exact strictMono_fermiIntegral B.valence.toIsCutoffGrowth B.valence.nonneg B.gv_ne hT
    (neg_lt_neg h)

theorem continuous_electronDensity (hT : 0 < T) : Continuous fun μ => electronDensity B μ T :=
  continuous_fermiIntegral B.conduction.toIsCutoffGrowth hT

theorem continuous_holeDensity (hT : 0 < T) : Continuous fun μ => holeDensity B μ T := by
  simp only [holeDensity_eq_fermiIntegral]
  exact (continuous_fermiIntegral B.valence.toIsCutoffGrowth hT).comp continuous_neg

theorem tendsto_electronDensity_atBot (hT : 0 < T) :
    Tendsto (fun μ => electronDensity B μ T) atBot (𝓝 0) :=
  tendsto_fermiIntegral_atBot B.conduction.toIsCutoffGrowth B.conduction.nonneg hT

theorem tendsto_holeDensity_atTop (hT : 0 < T) :
    Tendsto (fun μ => holeDensity B μ T) atTop (𝓝 0) := by
  simp only [holeDensity_eq_fermiIntegral]
  exact (tendsto_fermiIntegral_atBot B.valence.toIsCutoffGrowth B.valence.nonneg hT).comp
    tendsto_neg_atTop_atBot

/-- A conduction band with finitely many states is filled for `μ → ∞`. -/
theorem tendsto_electronDensity_atTop_of_integrable (hint : Integrable B.gc) (hT : 0 < T) :
    Tendsto (fun μ => electronDensity B μ T) atTop (𝓝 (∫ ε, B.gc ε)) :=
  tendsto_fermiIntegral_atTop_of_integrable B.conduction.toIsCutoffGrowth hint hT

theorem tendsto_electronDensity_atTop_of_not_integrable (hint : ¬Integrable B.gc) (hT : 0 < T) :
    Tendsto (fun μ => electronDensity B μ T) atTop atTop :=
  tendsto_fermiIntegral_atTop_of_not_integrable B.conduction.toIsCutoffGrowth
    B.conduction.nonneg hint hT

/-- A valence band with finitely many states is emptied for `μ → -∞`. -/
theorem tendsto_holeDensity_atBot_of_integrable (hint : Integrable B.gv) (hT : 0 < T) :
    Tendsto (fun μ => holeDensity B μ T) atBot (𝓝 (∫ ε, B.gv ε)) := by
  simp only [holeDensity_eq_fermiIntegral]
  have h := (tendsto_fermiIntegral_atTop_of_integrable B.valence.toIsCutoffGrowth
    hint.comp_neg hT).comp (tendsto_neg_atBot_atTop (G := ℝ))
  rwa [integral_neg_eq_self B.gv] at h

theorem tendsto_holeDensity_atBot_of_not_integrable (hint : ¬Integrable B.gv) (hT : 0 < T) :
    Tendsto (fun μ => holeDensity B μ T) atBot atTop := by
  simp only [holeDensity_eq_fermiIntegral]
  refine (tendsto_fermiIntegral_atTop_of_not_integrable B.valence.toIsCutoffGrowth
    B.valence.nonneg (fun h => hint ?_) hT).comp (tendsto_neg_atBot_atTop (G := ℝ))
  simpa using h.comp_neg

/-! ### Boltzmann's values and the law of mass action -/

theorem boltzmannElectronDensity_pos (μ : ℝ) (hT : 0 < T) :
    0 < boltzmannElectronDensity B μ T :=
  boltzmannIntegral_pos B.conduction.toIsCutoffGrowth B.conduction.nonneg B.gc_ne μ hT

theorem boltzmannHoleDensity_pos (μ : ℝ) (hT : 0 < T) : 0 < boltzmannHoleDensity B μ T :=
  boltzmannIntegral_pos B.valence.toIsCutoffGrowth B.valence.nonneg B.gv_ne _ hT

theorem electronDensity_le_boltzmann (μ : ℝ) (hT : 0 < T) :
    electronDensity B μ T ≤ boltzmannElectronDensity B μ T :=
  fermiIntegral_le_boltzmannIntegral B.conduction.toIsCutoffGrowth B.conduction.nonneg μ hT

theorem holeDensity_le_boltzmann (μ : ℝ) (hT : 0 < T) :
    holeDensity B μ T ≤ boltzmannHoleDensity B μ T := by
  rw [holeDensity_eq_fermiIntegral]
  exact fermiIntegral_le_boltzmannIntegral B.valence.toIsCutoffGrowth B.valence.nonneg _ hT

/-- **The error of Boltzmann's density of electrons** is relatively at most
`e^{-(E_c - μ)/T}`. -/
theorem boltzmannElectronDensity_sub_le (μ : ℝ) (hT : 0 < T) :
    boltzmannElectronDensity B μ T - electronDensity B μ T
      ≤ exp (-((B.Ec - μ) / T)) * boltzmannElectronDensity B μ T :=
  boltzmannIntegral_sub_fermiIntegral_le B.conduction.toIsCutoffGrowth B.conduction.nonneg
    B.gc_eq_zero μ hT

/-- **The error of Boltzmann's density of holes** is relatively at most `e^{-(μ - E_v)/T}`. -/
theorem boltzmannHoleDensity_sub_le (μ : ℝ) (hT : 0 < T) :
    boltzmannHoleDensity B μ T - holeDensity B μ T
      ≤ exp (-((μ - B.Ev) / T)) * boltzmannHoleDensity B μ T := by
  have h := boltzmannIntegral_sub_fermiIntegral_le B.valence.toIsCutoffGrowth B.valence.nonneg
    (E := -B.Ev) (fun x hx => B.gv_eq_zero _ (by linarith)) (-μ) hT
  rw [holeDensity_eq_fermiIntegral]
  rwa [show -B.Ev - -μ = μ - B.Ev by ring] at h

theorem intrinsicDensity_pos (hT : 0 < T) : 0 < intrinsicDensity B T :=
  sqrt_pos.2 (mul_pos (boltzmannElectronDensity_pos B 0 hT) (boltzmannHoleDensity_pos B 0 hT))

theorem boltzmannElectronDensity_eq_exp_mul (μ T : ℝ) :
    boltzmannElectronDensity B μ T = exp (μ / T) * boltzmannElectronDensity B 0 T :=
  boltzmannIntegral_eq_exp_mul _ μ T

theorem boltzmannHoleDensity_eq_exp_mul (μ T : ℝ) :
    boltzmannHoleDensity B μ T = exp (-(μ / T)) * boltzmannHoleDensity B 0 T := by
  rw [boltzmannHoleDensity, boltzmannHoleDensity, boltzmannIntegral_eq_exp_mul, neg_zero,
    neg_div]

/-- **The law of mass action** for Boltzmann's values: their product does not depend on the
chemical potential. -/
theorem boltzmann_massAction (μ : ℝ) (hT : 0 < T) :
    boltzmannElectronDensity B μ T * boltzmannHoleDensity B μ T = intrinsicDensity B T ^ 2 := by
  rw [intrinsicDensity, sq_sqrt (mul_nonneg (boltzmannElectronDensity_pos B 0 hT).le
      (boltzmannHoleDensity_pos B 0 hT).le), boltzmannElectronDensity_eq_exp_mul,
    boltzmannHoleDensity_eq_exp_mul, mul_mul_mul_comm, ← exp_add, add_neg_cancel, exp_zero,
    one_mul]

/-- **`n p ≤ n_i²`** for every chemical potential. -/
theorem electronDensity_mul_holeDensity_le (μ : ℝ) (hT : 0 < T) :
    electronDensity B μ T * holeDensity B μ T ≤ intrinsicDensity B T ^ 2 := by
  rw [← boltzmann_massAction B μ hT]
  exact mul_le_mul (electronDensity_le_boltzmann B μ hT) (holeDensity_le_boltzmann B μ hT)
    (holeDensity_pos B μ hT).le (boltzmannElectronDensity_pos B μ hT).le

/-- **The error of the law of mass action**: `1 - np/n_i² ≤ e^{-(E_c - μ)/T} + e^{-(μ - E_v)/T}`,
written without the division. -/
theorem intrinsic_sq_sub_le (μ : ℝ) (hT : 0 < T) :
    intrinsicDensity B T ^ 2 - electronDensity B μ T * holeDensity B μ T
      ≤ (exp (-((B.Ec - μ) / T)) + exp (-((μ - B.Ev) / T))) * intrinsicDensity B T ^ 2 := by
  have h1 := boltzmannElectronDensity_sub_le B μ hT
  have h2 := boltzmannHoleDensity_sub_le B μ hT
  have hn := boltzmannElectronDensity_pos B μ hT
  have hp := boltzmannHoleDensity_pos B μ hT
  have n0 := (electronDensity_pos B μ hT).le
  have p0 := (holeDensity_pos B μ hT).le
  rw [← boltzmann_massAction B μ hT]
  set a := exp (-((B.Ec - μ) / T))
  set b := exp (-((μ - B.Ev) / T))
  set nB := boltzmannElectronDensity B μ T
  set pB := boltzmannHoleDensity B μ T
  have a0 : 0 ≤ a := (exp_pos _).le
  have b0 : 0 ≤ b := (exp_pos _).le
  have n1 : (1 - a) * nB ≤ electronDensity B μ T := by linarith
  have p1 : (1 - b) * pB ≤ holeDensity B μ T := by linarith
  have key : (1 - a - b) * (nB * pB) ≤ electronDensity B μ T * holeDensity B μ T := by
    rcases le_total (a + b) 1 with h | h
    · have ha : 0 ≤ 1 - a := by linarith
      have hb : 0 ≤ 1 - b := by linarith
      calc (1 - a - b) * (nB * pB) ≤ ((1 - a) * nB) * ((1 - b) * pB) := by
            have := mul_nonneg (mul_nonneg a0 b0) (mul_nonneg hn.le hp.le)
            nlinarith
        _ ≤ _ := mul_le_mul n1 p1 (mul_nonneg hb hp.le) n0
    · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (mul_nonneg hn.le hp.le)).trans
        (mul_nonneg n0 p0)
  linarith

/-! ### The chemical potential from neutrality -/

/-- **Neutrality has exactly one solution**: `n - p + F(μ) = 0` for every continuous,
nondecreasing charge `F` of other origin that is not positive for `μ → -∞` and not negative for
`μ → ∞`. -/
theorem existsUnique_neutrality {F : ℝ → ℝ} (hF : Continuous F) (hm : Monotone F) {a b : ℝ}
    (ha : Tendsto F atBot (𝓝 a)) (ha0 : a ≤ 0) (hb : Tendsto F atTop (𝓝 b)) (hb0 : 0 ≤ b)
    (hT : 0 < T) : ∃! μ, electronDensity B μ T - holeDensity B μ T + F μ = 0 := by
  set h := fun μ => electronDensity B μ T - holeDensity B μ T + F μ with hh
  have mono : StrictMono h :=
    ((strictMono_electronDensity B hT).add (strictAnti_holeDensity B hT).neg).add_monotone hm
  have cont : Continuous h :=
    ((continuous_electronDensity B hT).sub (continuous_holeDensity B hT)).add hF
  have low : ∃ x, h x < 0 := by
    have lim := ((tendsto_electronDensity_atBot B hT).sub_const (holeDensity B 0 T)).add ha
    have neg : 0 - holeDensity B 0 T + a < 0 := by linarith [holeDensity_pos B 0 hT]
    obtain ⟨x, hx, h0⟩ := ((lim.eventually_lt_const neg).and (eventually_le_atBot 0)).exists
    have := (strictAnti_holeDensity B hT).antitone h0
    exact ⟨x, by simp only [hh] at this ⊢; linarith⟩
  have high : ∃ x, 0 < h x := by
    have lim := ((tendsto_holeDensity_atTop B hT).const_sub (electronDensity B 0 T)).add hb
    have pos : 0 < electronDensity B 0 T - 0 + b := by linarith [electronDensity_pos B 0 hT]
    obtain ⟨x, hx, h0⟩ := ((lim.eventually_const_lt pos).and (eventually_ge_atTop 0)).exists
    have := (strictMono_electronDensity B hT).monotone h0
    exact ⟨x, by simp only [hh] at this ⊢; linarith⟩
  obtain ⟨x, hx⟩ := low
  obtain ⟨y, hy⟩ := high
  obtain ⟨μ, hμ⟩ := mem_range_of_exists_le_of_exists_ge cont ⟨x, hx.le⟩ ⟨y, hy.le⟩
  exact ⟨μ, hμ, fun ν hν => mono.injective (hν.trans hμ.symm)⟩

/-- **A pure semiconductor** has exactly one chemical potential with `n = p`. -/
theorem existsUnique_intrinsicPotential (hT : 0 < T) :
    ∃! μ, electronDensity B μ T = holeDensity B μ T := by
  simpa only [add_zero, sub_eq_zero] using existsUnique_neutrality B (F := fun _ => 0)
    continuous_const monotone_const tendsto_const_nhds le_rfl tendsto_const_nhds le_rfl hT

end PhysicsMath.CondensedMatter.Semiconductors
