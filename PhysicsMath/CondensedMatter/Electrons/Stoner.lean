module

public import PhysicsMath.CondensedMatter.Electrons.StonerCriterion

/-!
# The susceptibility of Stoner's model

Below the threshold of Stoner's criterion (`StonerCriterion.lean`) the susceptibility is Pauli's,
`μ_B² g(ε_F)`, divided by `1 - I g(ε_F)/2`.

## Physical assumptions
- Those of `StonerEnergy.lean`.

## Main results
- `exists_isLocalMinOn_zeemanEnergy`: below the threshold there are local minima in a weak field
- `tendsto_stoner_magnetization_div`: **`M/B → μ_B² g(ε_F)/(1 - I g(ε_F)/2)`**

## References
- E. C. Stoner, *Collective electron ferromagnetism*, Proc. R. Soc. Lond. A **165**, 372 (1938)
- N. W. Ashcroft, N. D. Mermin, *Solid State Physics*, ch. 32
-/

@[expose] public section

namespace PhysicsMath.CondensedMatter.Electrons

open MeasureTheory Set Filter
open PhysicsMath.Mathematics
open scoped Topology

variable {g : ℝ → ℝ} {εF I μB : ℝ}

private theorem continuous_zeemanEnergy (hg : IsCutoffGrowth g) (I μB B : ℝ) :
    Continuous (zeemanEnergy g I μB B) := by
  have h1 : Continuous (statesBelow g) := hg.continuous_integral_Iic
  have h2 : Continuous fun μ => ∫ ε in Iic μ, ε * g ε := hg.id_mul.continuous_integral_Iic
  have h3 : Continuous (kineticEnergy g) := h2.div_const 2
  have h4 : Continuous (spinElectrons g) := h1.div_const 2
  unfold zeemanEnergy stonerEnergy
  fun_prop

private theorem isClosed_fixedNumber (hg : IsCutoffGrowth g) (εF : ℝ) :
    IsClosed (fixedNumber g εF) := by
  have h1 : Continuous (statesBelow g) := hg.continuous_integral_Iic
  unfold fixedNumber spinElectrons
  exact isClosed_eq (by fun_prop) continuous_const

/-- **Below Stoner's threshold a weak field has a state of equilibrium close to the unmagnetized
one**: local minima of the energy at fixed number that tend to `(ε_F, ε_F)`. -/
theorem exists_isLocalMinOn_zeemanEnergy (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) (hI : I * g εF / 2 < 1) (μB : ℝ) :
    ∃ p : ℝ → ℝ × ℝ, Tendsto p (𝓝 0) (𝓝 (εF, εF)) ∧
      ∀ᶠ B in 𝓝 0, p B ∈ fixedNumber g εF ∧
        IsLocalMinOn (zeemanEnergy g I μB B) (fixedNumber g εF) (p B) := by
  obtain ⟨r, lo, hi, w, hk⟩ := exists_fermiWindow_stable hc hpos hI
  have hcg := hg.toIsCutoffGrowth
  set K := (Icc (εF - r) (εF + r) ×ˢ Icc (εF - r) (εF + r)) ∩ fixedNumber g εF with hK
  have hKc : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_fixedNumber hcg εF)
  have hne : K.Nonempty :=
    ⟨(εF, εF), ⟨w.center_mem, w.center_mem⟩, center_mem_fixedNumber⟩
  have hex : ∀ B, ∃ p ∈ K, IsMinOn (zeemanEnergy g I μB B) K p := fun B =>
    hKc.exists_isMinOn hne (continuous_zeemanEnergy hcg I μB B).continuousOn
  choose p hpK hmin using hex
  set k := lo / (2 * hi ^ 2) - I / 4 with hkdef
  -- the number of moved states is of first order in `B`
  have hbound : ∀ B, |statesBelow g (p B).1 - statesBelow g εF| ≤ |μB * B| / k := by
    intro B
    set δ := statesBelow g (p B).1 - statesBelow g εF with hδ
    have h1 : zeemanEnergy g I μB B (p B) ≤ zeemanEnergy g I μB B (εF, εF) :=
      hmin B ⟨⟨w.center_mem, w.center_mem⟩, center_mem_fixedNumber⟩
    have h2 := w.le_stonerEnergy_sub (I := I) hcg (hpK B).2 (hpK B).1.1 (hpK B).1.2
    rw [← hkdef, ← hδ] at h2
    have hmem := mem_fixedNumber_iff.1 (hpK B).2
    have e : spinElectrons g (p B).1 - spinElectrons g (p B).2 = δ := by
      simp only [spinElectrons, hδ]
      linarith
    have h3 : k * |δ| ^ 2 ≤ |μB * B| * |δ| := by
      rw [sq_abs]
      refine le_trans ?_ ((le_abs_self (μB * B * δ)).trans_eq (abs_mul _ _))
      simp only [zeemanEnergy, e, sub_self, mul_zero, sub_zero] at h1
      linarith
    rw [le_div_iff₀ hk, mul_comm]
    rcases eq_or_lt_of_le (abs_nonneg δ) with h0 | h0
    · rw [← h0, mul_zero]
      exact abs_nonneg _
    · rw [pow_two, ← mul_assoc] at h3
      exact le_of_mul_le_mul_right h3 h0
  have htend : Tendsto p (𝓝 0) (𝓝 (εF, εF)) := by
    have hb : Tendsto (fun B => |μB * B| / k / lo) (𝓝 0) (𝓝 0) := by
      have h : Continuous fun B => |μB * B| / k / lo := by fun_prop
      simpa using h.tendsto 0
    have close : ∀ (B x : ℝ), x ∈ Icc (εF - r) (εF + r) →
        |statesBelow g x - statesBelow g εF| ≤ |μB * B| / k → dist x εF ≤ |μB * B| / k / lo := by
      intro B x hx h
      rw [Real.dist_eq, le_div_iff₀ w.lo_pos, mul_comm]
      exact (w.abs_states_bounds hcg w.center_mem hx).1.trans h
    refine Tendsto.prodMk_nhds (tendsto_iff_dist_tendsto_zero.2 ?_)
      (tendsto_iff_dist_tendsto_zero.2 ?_)
    · exact squeeze_zero (fun _ => dist_nonneg) (fun B => close B _ (hpK B).1.1 (hbound B)) hb
    · refine squeeze_zero (fun _ => dist_nonneg) (fun B => close B _ (hpK B).1.2 ?_) hb
      have hmem := mem_fixedNumber_iff.1 (hpK B).2
      rw [show statesBelow g (p B).2 - statesBelow g εF
        = -(statesBelow g (p B).1 - statesBelow g εF) by linarith, abs_neg]
      exact hbound B
  refine ⟨p, htend, ?_⟩
  filter_upwards [htend.eventually (eventually_mem_nhds_iff.2 w.prod_mem_nhds)] with B hB
  refine ⟨(hpK B).2, ?_⟩
  have h : K ∈ 𝓝[fixedNumber g εF] (p B) := by
    rw [hK, inter_comm]
    exact inter_mem_nhdsWithin _ hB
  exact IsMinFilter.filter_mono (hmin B) (le_principal_iff.2 h)

/-- The condition of equilibrium: at a local minimum close to `ε_F` the difference of the
chemical potentials is `I (n_↑ - n_↓) + 2 μ_B B`. -/
private theorem FermiWindow.sub_eq_of_isLocalMinOn {r lo hi B : ℝ} (w : FermiWindow g εF r lo hi)
    (hg : IsCutoffGrowth g) {p : ℝ × ℝ} (h1 : p.1 ∈ Ioo (εF - r) (εF + r))
    (h2 : p.2 ∈ Ioo (εF - r) (εF + r)) (hp : p ∈ fixedNumber g εF)
    (hmin : IsLocalMinOn (zeemanEnergy g I μB B) (fixedNumber g εF) p) :
    p.1 - p.2 = I * (statesBelow g p.1 - statesBelow g p.2) / 2 + 2 * μB * B := by
  obtain ⟨a, b⟩ := p
  dsimp only at h1 h2 ⊢
  have hlo := w.lo_pos
  have hhi : 0 < hi := w.lo_pos.trans_le w.lo_le_hi
  have ha := Ioo_subset_Icc_self h1
  have hb := Ioo_subset_Icc_self h2
  -- preimages of the number of states near `a` and near `b`
  have hcont : Continuous (statesBelow g) := hg.continuous_integral_Iic
  have hinc : ∀ x ∈ Icc (εF - r) (εF + r), ∀ y ∈ Icc (εF - r) (εF + r), x ≤ y →
      lo * (y - x) ≤ statesBelow g y - statesBelow g x := fun x hx y hy hxy =>
    (w.states_bounds hg hx hy hxy).1
  obtain ⟨x, hx, hxe⟩ := exists_tendsto_preimage (s := 1) hcont hlo hinc h1 abs_one
  obtain ⟨y, hy, hye⟩ := exists_tendsto_preimage (s := -1) hcont hlo hinc h2
    (by rw [abs_neg, abs_one])
  set c := a - b - I * (statesBelow g a - statesBelow g b) / 2 - 2 * μB * B with hcdef
  -- along the fillings with `d` states moved from one spin to the other
  have hE : ∀ᶠ d in 𝓝 (0 : ℝ), 0 ≤ d / 2 * c + (hi / (2 * lo ^ 2) - I / 4) * d ^ 2 := by
    have hpath : Tendsto (fun d => (x d, y d)) (𝓝 0) (𝓝[fixedNumber g εF] (a, b)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨hx.prodMk_nhds hy, ?_⟩
      filter_upwards [hxe, hye] with d h3 h4
      rw [mem_fixedNumber_iff] at hp ⊢
      dsimp only at hp ⊢
      linarith [h3.2, h4.2]
    filter_upwards [hpath.eventually hmin, hxe, hye] with d h h3 h4
    have hA := w.excess_le_sq hg ha h3.1
    have hC := w.excess_le_sq hg hb h4.1
    rw [h3.2, one_mul] at hA
    rw [h4.2, neg_one_mul, neg_sq] at hC
    have k1 := kineticEnergy_sub hg a a (x d)
    have k2 := kineticEnergy_sub hg b b (y d)
    rw [excess_self, sub_zero, h3.2, one_mul] at k1
    rw [excess_self, sub_zero, h4.2, neg_one_mul] at k2
    have ex : statesBelow g (x d) = statesBelow g a + d := by linarith [h3.2]
    have ey : statesBelow g (y d) = statesBelow g b - d := by linarith [h4.2]
    have hdiff : zeemanEnergy g I μB B (x d, y d) - zeemanEnergy g I μB B (a, b)
        = d / 2 * c + (excess g a (x d) + excess g b (y d)) / 2 - I * d ^ 2 / 4 := by
      simp only [zeemanEnergy, stonerEnergy, spinElectrons, ex, ey, hcdef]
      linear_combination k1 + k2
    linarith
  -- the linear term must vanish
  have hderiv : HasDerivAt (fun d : ℝ => d / 2 * c + (hi / (2 * lo ^ 2) - I / 4) * d ^ 2)
      (c / 2) 0 := by
    have h := (((hasDerivAt_id (0 : ℝ)).div_const 2).mul_const c).add
      ((hasDerivAt_pow 2 (0 : ℝ)).const_mul (hi / (2 * lo ^ 2) - I / 4))
    exact h.congr_deriv (by simp; ring)
  have hloc : IsLocalMin (fun d : ℝ => d / 2 * c + (hi / (2 * lo ^ 2) - I / 4) * d ^ 2) 0 :=
    hE.mono fun d hd => by simpa using hd
  have h0 := hloc.hasDerivAt_eq_zero hderiv
  rw [hcdef] at h0
  linarith

/-- **Stoner's enhancement of Pauli's susceptibility**: below the threshold, the magnetization
`M = μ_B (n_↑ - n_↓)` of equilibrium states close to the unmagnetized one has
`M/B → μ_B² g(ε_F)/(1 - I g(ε_F)/2)`. -/
theorem tendsto_stoner_magnetization_div (hg : IsDensityOfStates g) (hc : ContinuousAt g εF)
    (hpos : 0 < g εF) (hI : I * g εF / 2 < 1) {p : ℝ → ℝ × ℝ}
    (hp : Tendsto p (𝓝[≠] 0) (𝓝 (εF, εF)))
    (hmin : ∀ᶠ B in 𝓝[≠] 0, p B ∈ fixedNumber g εF ∧
      IsLocalMinOn (zeemanEnergy g I μB B) (fixedNumber g εF) (p B)) :
    Tendsto (fun B => μB * (spinElectrons g (p B).1 - spinElectrons g (p B).2) / B) (𝓝[≠] 0)
      (𝓝 (μB ^ 2 * g εF / (1 - I * g εF / 2))) := by
  have hcg := hg.toIsCutoffGrowth
  obtain ⟨r, w⟩ := exists_fermiWindow hc (lo := g εF / 2) (hi := 2 * g εF) (half_pos hpos)
    (half_lt_self hpos) (by linarith)
  have hbox : Ioo (εF - r) (εF + r) ∈ 𝓝 εF :=
    Ioo_mem_nhds (by linarith [w.pos]) (by linarith [w.pos])
  have h1 : Tendsto (fun B => (p B).1) (𝓝[≠] 0) (𝓝 εF) := (continuous_fst.tendsto _).comp hp
  have h2 : Tendsto (fun B => (p B).2) (𝓝[≠] 0) (𝓝 εF) := (continuous_snd.tendsto _).comp hp
  set S := fun B => statesBelow g (p B).1 - statesBelow g (p B).2 with hS
  set d := fun B => (p B).1 - (p B).2 with hd
  have hev : ∀ᶠ B in 𝓝[≠] (0 : ℝ), (p B).1 ∈ Ioo (εF - r) (εF + r)
      ∧ (p B).2 ∈ Ioo (εF - r) (εF + r) ∧ d B = I * S B / 2 + 2 * μB * B := by
    filter_upwards [h1.eventually_mem hbox, h2.eventually_mem hbox, hmin] with B ha hb h
    exact ⟨ha, hb, w.sub_eq_of_isLocalMinOn hcg ha hb h.1 h.2⟩
  -- the mean density of states between the two chemical potentials
  set q := fun B => if d B = 0 then g εF else S B / d B with hq
  have hSq : ∀ B, (p B).1 ∈ Ioo (εF - r) (εF + r) → (p B).2 ∈ Ioo (εF - r) (εF + r) →
      S B = q B * d B := by
    intro B ha hb
    simp only [hq]
    split_ifs with h
    · have e : (p B).1 = (p B).2 := sub_eq_zero.1 h
      simp only [hS, e, sub_self, h, mul_zero]
    · rw [div_mul_cancel₀ _ h]
  have hqt : Tendsto q (𝓝[≠] 0) (𝓝 (g εF)) := by
    refine (tendsto_integral_div_sub hcg.intervalIntegrable hc h1 h2).congr fun B => ?_
    simp only [hq, hd, hS, sub_eq_zero, statesBelow_sub hcg]
  have hden : 1 - I * g εF / 2 ≠ 0 := (sub_pos.2 hI).ne'
  have hlim : Tendsto (fun B => μB ^ 2 * q B / (1 - I * q B / 2)) (𝓝[≠] 0)
      (𝓝 (μB ^ 2 * g εF / (1 - I * g εF / 2))) :=
    (hqt.const_mul _).div (((hqt.const_mul I).div_const 2).const_sub 1) hden
  refine hlim.congr' ?_
  have hne : ∀ᶠ B in 𝓝[≠] (0 : ℝ), 1 - I * q B / 2 ≠ 0 :=
    (((hqt.const_mul I).div_const 2).const_sub 1).eventually_ne hden
  filter_upwards [hev, hne, eventually_mem_nhdsWithin] with B h h3 (hB : B ≠ 0)
  obtain ⟨ha, hb, heq⟩ := h
  have hSB := hSq B ha hb
  have hspin : spinElectrons g (p B).1 - spinElectrons g (p B).2 = S B / 2 := by
    simp only [spinElectrons, hS]
    ring
  have hdB : d B * (1 - I * q B / 2) = 2 * μB * B := by
    rw [hSB] at heq
    linear_combination heq
  rw [hspin, hSB, div_eq_div_iff h3 hB]
  linear_combination (-(μB * q B) / 2) * hdB

end PhysicsMath.CondensedMatter.Electrons
