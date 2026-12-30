module

public import PhysicsMath.StatisticalMechanics.PopulationProcesses.Kurtz

/-!
# An epidemic (Kermack and McKendrick)

Susceptible `S`, infected `I` and removed `R` individuals with the reactions `S + I → 2 I` (rate
constant `β`) and `I → R` (rate constant `γ`). This is a reaction network with a conserved mass,
the number of individuals, so for a large population its random course follows the law of mass
action (`Kurtz.lean`):

`s' = -β s i`, `i' = β s i - γ i`, `r' = γ i`.

With susceptible and infected individuals at the start, the number of infected grows at first
exactly if `β s(0) > γ`. It tends to `0` in any case, and some susceptibles are left for ever:
the epidemic ends for lack of infected, not for lack of susceptibles. Their fraction `s_∞` is below
`γ/β` and solves the final size equation `log (s(0)/s_∞) = (β/γ) (s(0) + i(0) - s_∞)`.

## Physical assumptions
- The numbers of individuals form a Markov jump process (`StochasticThermodynamics/Postulates.lean`)
  in which every pair of individuals is equally likely to meet (`reactionRate`). The two reactions
  and their rate constants describe the system.
- The theorems on the course of the epidemic are about solutions of the law of mass action
  (`ReactionNetworks/Postulates.lean`), which `kurtz_epidemic` obtains from the jump process.

## Main definitions
- `epidemicNetwork`

## Main results
- `obeysMassAction_epidemic_iff`: the equations of Kermack and McKendrick
- `exists_epidemic`, `kurtz_epidemic`
- `epidemic_first_integral`: `s + i - (γ/β) log s` is constant
- `epidemic_grows`, `epidemic_declines`: the threshold `β s(0) = γ`
- `epidemic_final_state`: `i → 0` and `s → s_∞` with `0 < s_∞ < γ/β` and the final size equation
- `existsUnique_final_size`: the final size equation has exactly one solution below `γ/β`

Not covered: demography, loss of immunity, structured populations.

## References
- W. O. Kermack, A. G. McKendrick, *A contribution to the mathematical theory of epidemics*,
  Proc. R. Soc. Lond. A **115**, 700 (1927)
-/

@[expose] public section

open Set Filter Real
open scoped Topology
open PhysicsMath.StatisticalMechanics.StochasticThermodynamics
open PhysicsMath.StatisticalMechanics.Canonical

namespace PhysicsMath.StatisticalMechanics.PopulationProcesses

open SelfOrganization

variable {β γ t : ℝ} {hβ : 0 < β} {hγ : 0 < γ} {c : ℝ → Fin 3 → ℝ}

/-- The **epidemic** as a reaction network: the species are susceptible (`0`), infected (`1`) and
removed (`2`); reaction `0` is the infection `S + I → 2 I`, reaction `1` the removal `I → R`. -/
def epidemicNetwork (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) : Network (Fin 3) (Fin 2) where
  reactant := ![![1, 1, 0], ![0, 1, 0]]
  product := ![![0, 2, 0], ![0, 0, 1]]
  rate := ![β, γ]
  rate_pos r := by
    fin_cases r
    exacts [hβ, hγ]

/-- The number of individuals is conserved. -/
theorem isConservedMass_epidemic : IsConservedMass (epidemicNetwork β γ hβ hγ) fun _ => 1 := by
  refine ⟨fun _ => one_pos, fun r => ?_⟩
  fin_cases r <;> norm_num [Fin.sum_univ_three, Network.reactionVector, epidemicNetwork]

private theorem massActionField_epidemic (x : Fin 3 → ℝ) :
    (epidemicNetwork β γ hβ hγ).massActionField x
      = ![-(β * x 0 * x 1), β * x 0 * x 1 - γ * x 1, γ * x 1] := by
  funext s
  fin_cases s <;>
    simp [Network.massActionField, Network.massActionRate, Network.reactionVector,
      epidemicNetwork, Fin.sum_univ_two, Fin.prod_univ_three] <;> ring

/-- Mass action for this network are **the equations of Kermack and McKendrick**. -/
theorem obeysMassAction_epidemic_iff :
    (epidemicNetwork β γ hβ hγ).ObeysMassAction c ↔ ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u => c u 0) (-(β * c t 0 * c t 1)) (Ici 0) t ∧
      HasDerivWithinAt (fun u => c u 1) (β * c t 0 * c t 1 - γ * c t 1) (Ici 0) t ∧
      HasDerivWithinAt (fun u => c u 2) (γ * c t 1) (Ici 0) t := by
  refine forall₂_congr fun t _ => ?_
  rw [hasDerivWithinAt_pi, massActionField_epidemic, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp

/-- From every nonnegative start there is a solution. -/
theorem exists_epidemic (β γ : ℝ) (hβ : 0 < β) (hγ : 0 < γ) {c₀ : Fin 3 → ℝ}
    (h₀ : ∀ s, 0 ≤ c₀ s) :
    ∃ c : ℝ → Fin 3 → ℝ, c 0 = c₀ ∧ (epidemicNetwork β γ hβ hγ).ObeysMassAction c :=
  exists_obeysMassAction_of_conservedMass isConservedMass_epidemic h₀

/-- **The random epidemic follows these equations**: `kurtz_massAction` for this network, with the
population size of the order `V`. -/
theorem kurtz_epidemic (hc : (epidemicNetwork β γ hβ hγ).ObeysMassAction c)
    (h0 : ∀ s, 0 ≤ c 0 s) (M₀ C₀ T : ℝ) :
    ∃ C : ℝ, ∀ V : ℝ, 1 ≤ V → ∀ p : ℝ → massStates (fun _ : Fin 3 => (1 : ℝ)) (M₀ * V) → ℝ,
      SolvesMasterEquation (fun _ => countingRates (epidemicNetwork β γ hβ hγ) V
        (massStates (fun _ => 1) (M₀ * V))) p (Icc 0 T) →
      IsDistribution (p 0) →
      ∑ n, p 0 n * ∑ s, ((n.1 s : ℝ) / V - c 0 s) ^ 2 ≤ C₀ / V →
      ∀ t ∈ Icc 0 T, ∑ n, p t n * ∑ s, ((n.1 s : ℝ) / V - c t s) ^ 2 ≤ C / V :=
  kurtz_massAction isConservedMass_epidemic hc h0 M₀ C₀ T

/-! ### The course of the epidemic -/

section Course

variable (hc : (epidemicNetwork β γ hβ hγ).ObeysMassAction c) (h0 : ∀ s, 0 ≤ c 0 s)
  (hs : 0 < c 0 0) (hi : 0 < c 0 1)
include hc h0

include hs in
/-- There are always susceptibles. -/
theorem epidemic_susceptible_pos (ht : 0 ≤ t) : 0 < c t 0 :=
  hc.pos h0 le_rfl ht hs

include hi in
/-- The infection does not vanish at a finite time. -/
theorem epidemic_infected_pos (ht : 0 ≤ t) : 0 < c t 1 :=
  hc.pos h0 le_rfl ht hi

include hs in
/-- **The first integral** `s + i - (γ/β) log s` is constant. -/
theorem epidemic_first_integral (ht : 0 ≤ t) :
    c t 0 + c t 1 - γ / β * log (c t 0) = c 0 0 + c 0 1 - γ / β * log (c 0 0) := by
  have hd : ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt
      (fun u => c u 0 + c u 1 - γ / β * log (c u 0)) 0 (Ici 0) u := fun u hu => by
    obtain ⟨h1, h2, -⟩ := obeysMassAction_epidemic_iff.1 hc u hu
    have hpos := (epidemic_susceptible_pos hc h0 hs hu).ne'
    refine ((h1.add h2).sub ((h1.log hpos).const_mul (γ / β))).congr_deriv ?_
    field_simp
    ring
  exact constant_of_has_deriv_right_zero (a := 0) (b := t)
    (fun u hu => (hd u hu.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun u hu => (hd u hu.1).mono (Ici_subset_Ici.mpr hu.1)) t ⟨ht, le_rfl⟩

include hs hi in
/-- The number of susceptibles decreases. -/
theorem epidemic_susceptible_strictAntiOn : StrictAntiOn (fun t => c t 0) (Ici 0) := by
  have hd := fun u (hu : u ∈ Ici (0 : ℝ)) => (obeysMassAction_epidemic_iff.1 hc u hu).1
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    (f' := fun u => -(β * c u 0 * c u 1)) (fun u hu => (hd u hu).continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).mono interior_subset) fun u hu => ?_
  have hu' : (0 : ℝ) ≤ u := interior_subset hu
  exact neg_neg_of_pos (mul_pos (mul_pos hβ (epidemic_susceptible_pos hc h0 hs hu'))
    (epidemic_infected_pos hc h0 hi hu'))

omit h0 in
private theorem hasDerivWithinAt_infected (u : ℝ) (hu : u ∈ Ici (0 : ℝ)) :
    HasDerivWithinAt (fun u => c u 1) (c u 1 * (β * c u 0 - γ)) (Ici 0) u :=
  (obeysMassAction_epidemic_iff.1 hc u hu).2.1.congr_deriv (by ring)

include hi in
/-- **Above the threshold the epidemic breaks out**: if `β s(0) > γ`, the number of infected
increases for some time. -/
theorem epidemic_grows (h : γ < β * c 0 0) :
    ∃ δ > 0, StrictMonoOn (fun t => c t 1) (Icc 0 δ) := by
  have hcont : ContinuousWithinAt (fun t => β * c t 0) (Ici 0) 0 :=
    ((obeysMassAction_epidemic_iff.1 hc 0 self_mem_Ici).1.continuousWithinAt).const_mul β
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGE_iff_exists_Icc_subset.1 (hcont (Ioi_mem_nhds h))
  refine ⟨δ, hδ, strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 δ)
    (f' := fun u => c u 1 * (β * c u 0 - γ))
    (fun u hu => (hasDerivWithinAt_infected hc u hu.1).continuousWithinAt.mono
      Icc_subset_Ici_self)
    (fun u hu => (hasDerivWithinAt_infected hc u (interior_subset hu).1).mono
      (interior_subset.trans Icc_subset_Ici_self)) fun u hu => ?_⟩
  have hu' := interior_subset hu
  exact mul_pos (epidemic_infected_pos hc h0 hi hu'.1) (sub_pos.2 (hsub hu'))

include hs hi in
/-- **Below the threshold there is no outbreak**: if `β s(0) ≤ γ`, the number of infected
decreases from the start. -/
theorem epidemic_declines (h : β * c 0 0 ≤ γ) : StrictAntiOn (fun t => c t 1) (Ici 0) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici 0)
    (f' := fun u => c u 1 * (β * c u 0 - γ))
    (fun u hu => (hasDerivWithinAt_infected hc u hu).continuousWithinAt)
    (fun u hu => (hasDerivWithinAt_infected hc u (interior_subset hu)).mono interior_subset)
    fun u hu => ?_
  rw [interior_Ici] at hu
  have hlt := epidemic_susceptible_strictAntiOn hc h0 hs hi self_mem_Ici (le_of_lt hu) hu
  exact mul_neg_of_pos_of_neg (epidemic_infected_pos hc h0 hi (le_of_lt hu))
    (sub_neg.2 ((mul_lt_mul_of_pos_left hlt hβ).trans_le h))

include hs hi in
/-- The susceptibles decrease and the removed increase, so both have limits. -/
private theorem exists_tendsto_epidemic :
    (∃ sinf, Tendsto (fun t => c t 0) atTop (𝓝 sinf))
      ∧ ∃ rinf, Tendsto (fun t => c t 2) atTop (𝓝 rinf) := by
  have hsanti := epidemic_susceptible_strictAntiOn hc h0 hs hi
  have hspos := fun t (ht : (0 : ℝ) ≤ t) => epidemic_susceptible_pos hc h0 hs ht
  have hipos := fun t (ht : (0 : ℝ) ≤ t) => epidemic_infected_pos hc h0 hi ht
  have htotal : ∀ t, 0 ≤ t → c t 0 + c t 1 + c t 2 = c 0 0 + c 0 1 + c 0 2 := fun t ht => by
    have h := hc.conservation_law (isConservedMass_epidemic (hβ := hβ) (hγ := hγ)).2 ht
    simpa [Fin.sum_univ_three] using h
  -- `s` decreases and `r` increases, so both have limits
  have hlims : ∃ sinf, Tendsto (fun t => c t 0) atTop (𝓝 sinf) := by
    have hanti : Antitone fun t => c (max t 0) 0 := fun a b hab =>
      hsanti.antitoneOn (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
    refine ⟨_, (tendsto_atTop_ciInf hanti ⟨0, ?_⟩).congr' ?_⟩
    · rintro _ ⟨t, rfl⟩
      exact (hspos _ (le_max_right _ _)).le
    · filter_upwards [eventually_ge_atTop 0] with t ht
      rw [max_eq_left ht]
  have hrd := fun u (hu : u ∈ Ici (0 : ℝ)) => (obeysMassAction_epidemic_iff.1 hc u hu).2.2
  have hrmono : MonotoneOn (fun t => c t 2) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (f' := fun u => γ * c u 1)
      (fun u hu => (hrd u hu).continuousWithinAt)
      (fun u hu => (hrd u (interior_subset hu)).mono interior_subset) fun u hu =>
      mul_nonneg hγ.le (hipos u (interior_subset hu)).le
  have hlimr : ∃ rinf, Tendsto (fun t => c t 2) atTop (𝓝 rinf) := by
    have hmono : Monotone fun t => c (max t 0) 2 := fun a b hab =>
      hrmono (le_max_right a 0) (le_max_right b 0) (max_le_max_right 0 hab)
    refine ⟨_, (tendsto_atTop_ciSup hmono ⟨c 0 0 + c 0 1 + c 0 2, ?_⟩).congr' ?_⟩
    · rintro _ ⟨t, rfl⟩
      have h := htotal _ (le_max_right t 0)
      have h1 := hspos _ (le_max_right t 0)
      have h2 := hipos _ (le_max_right t 0)
      linarith
    · filter_upwards [eventually_ge_atTop 0] with t ht
      rw [max_eq_left ht]
  exact ⟨hlims, hlimr⟩

include hs hi in
/-- The infected die out: otherwise they would be removed for ever. -/
private theorem tendsto_infected_zero : Tendsto (fun t => c t 1) atTop (𝓝 0) := by
  have hipos := fun t (ht : (0 : ℝ) ≤ t) => epidemic_infected_pos hc h0 hi ht
  have htotal : ∀ t, 0 ≤ t → c t 0 + c t 1 + c t 2 = c 0 0 + c 0 1 + c 0 2 := fun t ht => by
    have h := hc.conservation_law (isConservedMass_epidemic (hβ := hβ) (hγ := hγ)).2 ht
    simpa [Fin.sum_univ_three] using h
  have hrd := fun u (hu : u ∈ Ici (0 : ℝ)) => (obeysMassAction_epidemic_iff.1 hc u hu).2.2
  obtain ⟨⟨sinf, hsinf⟩, rinf, hrinf⟩ := exists_tendsto_epidemic hc h0 hs hi
  set iinf := c 0 0 + c 0 1 + c 0 2 - sinf - rinf with hiinf
  have hlimi : Tendsto (fun t => c t 1) atTop (𝓝 iinf) := by
    refine ((tendsto_const_nhds.sub hsinf).sub hrinf).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    linarith [htotal t ht]
  have hiinf0 : iinf = 0 := by
    have hge : 0 ≤ iinf := ge_of_tendsto hlimi <| by
      filter_upwards [eventually_ge_atTop 0] with t ht using (hipos t ht).le
    refine le_antisymm (not_lt.1 fun hpos => ?_) hge
    obtain ⟨a, ha⟩ := eventually_atTop.1 ((hlimi.eventually (lt_mem_nhds (half_lt_self hpos))).and
      (eventually_ge_atTop 0))
    have ha0 : 0 ≤ a := (ha a le_rfl).2
    have hgrow : ∀ t, a ≤ t → c a 2 + γ * (iinf / 2) * (t - a) ≤ c t 2 := fun t ht => by
      refine (le_sub_iff_add_le'.1 ?_)
      refine (convex_Ici a).mul_sub_le_image_sub_of_le_deriv (f := fun t => c t 2) ?_ ?_ ?_
        a self_mem_Ici t ht ht
      · exact fun u hu => (hrd u (ha0.trans hu)).continuousWithinAt.mono
          (Ici_subset_Ici.2 ha0)
      · exact fun u hu => ((hrd u (ha0.trans (interior_subset hu : a ≤ u))).hasDerivAt
          (Ici_mem_nhds (ha0.trans_lt (by simpa using hu)))).differentiableAt
          |>.differentiableWithinAt
      · intro u hu
        rw [interior_Ici] at hu
        rw [((hrd u (ha0.trans hu.le)).hasDerivAt (Ici_mem_nhds (ha0.trans_lt hu))).deriv]
        exact mul_le_mul_of_nonneg_left (ha u hu.le).1.le hγ.le
    have htop : Tendsto (fun t => c a 2 + γ * (iinf / 2) * (t - a)) atTop atTop :=
      tendsto_atTop_add_const_left _ _ ((tendsto_atTop_add_const_right _ (-a) tendsto_id)
        |>.const_mul_atTop (mul_pos hγ (half_pos hpos)))
    refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ ?_ htop) _ hrinf
    filter_upwards [eventually_ge_atTop a] with t ht using hgrow t ht
  rwa [hiinf0] at hlimi

include hs hi in
/-- The first integral keeps the susceptibles away from `0`. -/
private theorem limit_susceptible_pos {sinf : ℝ}
    (hsinf : Tendsto (fun t => c t 0) atTop (𝓝 sinf)) : 0 < sinf := by
  have hspos := fun t (ht : (0 : ℝ) ≤ t) => epidemic_susceptible_pos hc h0 hs ht
  have hipos := fun t (ht : (0 : ℝ) ≤ t) => epidemic_infected_pos hc h0 hi ht
  set K := c 0 0 + c 0 1 - γ / β * log (c 0 0) with hK
  refine (exp_pos (-K / (γ / β))).trans_le (ge_of_tendsto hsinf ?_)
  filter_upwards [eventually_ge_atTop 0] with t ht
  rw [← le_log_iff_exp_le (hspos t ht), div_le_iff₀ (div_pos hγ hβ)]
  have h := epidemic_first_integral hc h0 hs ht
  have h1 := hspos t ht
  have h2 := hipos t ht
  linarith

include hs hi in
/-- If enough susceptibles were left, the number of the infected would not decrease. -/
private theorem limit_susceptible_lt {sinf : ℝ}
    (hsinf : Tendsto (fun t => c t 0) atTop (𝓝 sinf)) : sinf < γ / β := by
  have hsanti := epidemic_susceptible_strictAntiOn hc h0 hs hi
  have hipos := fun t (ht : (0 : ℝ) ≤ t) => epidemic_infected_pos hc h0 hi ht
  have hlimi := tendsto_infected_zero hc h0 hs hi
  refine not_le.1 fun hle => ?_
  have hbig : ∀ t, 0 ≤ t → γ ≤ β * c t 0 := fun t ht => by
    have h1 : sinf ≤ c t 0 := le_of_tendsto hsinf <| by
      filter_upwards [eventually_ge_atTop t] with u hu
      exact hsanti.antitoneOn ht (ht.trans hu) hu
    rw [← div_le_iff₀' hβ]
    exact hle.trans h1
  have himono : MonotoneOn (fun t => c t 1) (Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (f' := fun u => c u 1 * (β * c u 0 - γ))
      (fun u hu => (hasDerivWithinAt_infected hc u hu).continuousWithinAt)
      (fun u hu => (hasDerivWithinAt_infected hc u (interior_subset hu)).mono interior_subset)
      fun u hu => mul_nonneg (hipos u (interior_subset hu)).le
        (sub_nonneg.2 (hbig u (interior_subset hu)))
  have h : c 0 1 ≤ 0 := ge_of_tendsto hlimi <| by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact himono self_mem_Ici ht ht
  exact hi.not_ge h

include hs hi in
/-- **The end of an epidemic**: the infected die out, but not the susceptibles. Their number tends
to a limit `s_∞` with `0 < s_∞ < γ/β` that satisfies the final size equation
`log (s(0)/s_∞) = (β/γ) (s(0) + i(0) - s_∞)`. -/
theorem epidemic_final_state :
    ∃ sinf ∈ Ioo 0 (γ / β), Tendsto (fun t => c t 0) atTop (𝓝 sinf) ∧
      Tendsto (fun t => c t 1) atTop (𝓝 0) ∧
      log (c 0 0 / sinf) = β / γ * (c 0 0 + c 0 1 - sinf) := by
  obtain ⟨⟨sinf, hsinf⟩, -⟩ := exists_tendsto_epidemic hc h0 hs hi
  have hlimi := tendsto_infected_zero hc h0 hs hi
  have hsinf0 := limit_susceptible_pos hc h0 hs hi hsinf
  have hsinfγ := limit_susceptible_lt hc h0 hs hi hsinf
  refine ⟨sinf, ⟨hsinf0, hsinfγ⟩, hsinf, hlimi, ?_⟩
  have hlim : Tendsto (fun t => c t 0 + c t 1 - γ / β * log (c t 0)) atTop
      (𝓝 (sinf + 0 - γ / β * log sinf)) :=
    (hsinf.add hlimi).sub ((hsinf.log hsinf0.ne').const_mul _)
  have hconst : Tendsto (fun t => c t 0 + c t 1 - γ / β * log (c t 0)) atTop
      (𝓝 (c 0 0 + c 0 1 - γ / β * log (c 0 0))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (epidemic_first_integral hc h0 hs ht).symm
  have h := tendsto_nhds_unique hlim hconst
  rw [add_zero] at h
  rw [log_div hs.ne' hsinf0.ne']
  field_simp at h ⊢
  linear_combination h

end Course

/-- **The final size equation** `log (s₀/x) = (β/γ) (s₀ + i₀ - x)` has exactly one solution `x`
below the threshold `γ/β`. -/
theorem existsUnique_final_size (hβ : 0 < β) (hγ : 0 < γ) {s₀ i₀ : ℝ} (hs : 0 < s₀)
    (hi : 0 < i₀) : ∃! x, x ∈ Ioo 0 (γ / β) ∧ log (s₀ / x) = β / γ * (s₀ + i₀ - x) := by
  have h₀ : ∀ s, 0 ≤ (![s₀, i₀, 0] : Fin 3 → ℝ) s := fun s => by
    fin_cases s
    exacts [hs.le, hi.le, le_rfl]
  obtain ⟨c, hc0, hc⟩ := exists_epidemic β γ hβ hγ h₀
  have hc00 : c 0 0 = s₀ := by simp [hc0]
  have hc01 : c 0 1 = i₀ := by simp [hc0]
  obtain ⟨x, hx, -, -, heq⟩ := epidemic_final_state hc (hc0 ▸ h₀) (hc00 ▸ hs) (hc01 ▸ hi)
  rw [hc00, hc01] at heq
  refine ⟨x, ⟨hx, heq⟩, fun y hy => ?_⟩
  -- `x - (γ/β) log x` is strictly decreasing below `γ/β`
  have hanti : StrictAntiOn (fun x => x - γ / β * log x) (Ioo 0 (γ / β)) := by
    have hd : ∀ u ∈ Ioo 0 (γ / β), HasDerivAt (fun x => x - γ / β * log x)
        (1 - γ / β * u⁻¹) u := fun u hu =>
      (hasDerivAt_id u).sub ((hasDerivAt_log hu.1.ne').const_mul _)
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo _ _) (f' := fun u => 1 - γ / β * u⁻¹)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).hasDerivWithinAt) fun u hu => ?_
    have hu' := interior_subset hu
    rw [sub_neg, ← div_eq_mul_inv, one_lt_div hu'.1]
    exact hu'.2
  have key : ∀ z ∈ Ioo 0 (γ / β), log (s₀ / z) = β / γ * (s₀ + i₀ - z) →
      z - γ / β * log z = s₀ + i₀ - γ / β * log s₀ := fun z hz h => by
    rw [log_div hs.ne' hz.1.ne'] at h
    field_simp at h ⊢
    linear_combination h
  exact hanti.injOn hy.1 hx ((key y hy.1 hy.2).trans (key x hx heq).symm)

end PhysicsMath.StatisticalMechanics.PopulationProcesses
