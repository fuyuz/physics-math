module

public import PhysicsMath.CondensedMatter.KondoEffect.GroundState

/-!
# Without coupling the ground state of the impurity problem is degenerate

At `J = 0` the impurity spin is free: for an odd number of electrons on the chain the lowest energy
is reached by a singlet and by a triplet. By `kondo_singlet` any coupling `J > 0` removes this
degeneracy in favour of the singlet, and by `kondo_triplet` any `J < 0` in favour of the triplet.

## Physical assumptions
Those of `KondoEffect/Impurity.lean`.

## Main results
- `free_spin_degenerate`

## References
- D. C. Mattis, *Symmetry of Ground State in a Dilute Magnetic Metal Alloy*, Phys. Rev. Lett. 19,
  1478 (1967)
-/

@[expose] public section

open Matrix Finset
open scoped ComplexOrder

namespace PhysicsMath.CondensedMatter.KondoEffect

open PhysicsMath.CondensedMatter.HubbardModel PhysicsMath.Mathematics

variable {N k : ℕ} {t : Matrix (Fin (N + 2)) (Fin (N + 2)) ℝ} {v : ModeSet (N + 2) → ℝ}

private theorem quadForm_kondo (J : ℝ) (φ : ModeSet (N + 2) → ℂ) :
    quadForm (kondoHamiltonian t v J) φ
      = quadForm (kondoHamiltonian t v 0) φ + J * quadForm (exchange 0 1) φ := by
  simp only [quadForm, kondoHamiltonian, Complex.ofReal_zero, zero_smul, add_zero, add_mulVec,
    smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul, Complex.add_re,
    Complex.re_ofReal_mul]

/-- The ground energy of the sector with `N_↑ = N_↓` at `J = 0` is that of all states with this
number of electrons: it is the limit of the singlet energies for `J > 0`. -/
private theorem le_quadForm_shell (ht : IsOpenChain t 1)
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i)) (hk : k ≤ N) {E₀ : ℝ}
    (hE₀ : IsLeastEnergy (kondoHamiltonian t v 0) (SpinSector HasImpurity (k + 1) (k + 1)) E₀)
    (φ : ModeSet (N + 2) → ℂ) (hφ : IsSupported (SpinShell HasImpurity (2 * k + 2)) φ) :
    E₀ * sqNorm φ ≤ quadForm (kondoHamiltonian t v 0) φ := by
  obtain ⟨C, hC0, hC⟩ := exists_abs_quadForm_le (exchange 0 1 : HubbardOp (N + 2))
  have key : ∀ J : ℝ, 0 < J →
      E₀ * sqNorm φ ≤ quadForm (kondoHamiltonian t v 0) φ + J * (2 * C * sqNorm φ) := by
    intro J hJ
    obtain ⟨E, ψ, hE, hψ, -⟩ := kondo_multiplet ht hv hJ.ne' (n := 2 * k + 2) (by omega)
      (by omega)
    have h0 : groundSpin J (2 * k + 2) = 0 := by
      rw [groundSpin, ite_eq_right (by omega), ite_eq_right hJ.not_gt]
    have hψk := hψ (k + 1) (by omega) (by
      rw [h0, show 2 * k + 2 - (k + 1) = k + 1 by omega, sub_self, abs_zero, mul_zero])
    rw [show 2 * k + 2 - (k + 1) = k + 1 by omega] at hψk
    have hpos := sqNorm_pos hψk.ne_zero
    have h1 : E₀ ≤ E + J * C := by
      refine le_of_mul_le_mul_right ?_ hpos
      have h := hE₀.le_quadForm _ hψk.supported
      have e := quadForm_of_mulVec_eq hψk.energy
      rw [quadForm_kondo] at e
      have h' := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (hC (ψ (k + 1)))) hJ.le
      linarith
    have h2 := hE.le_quadForm φ hφ
    rw [quadForm_kondo] at h2
    have h3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC φ)) hJ.le
    have h4 := mul_le_mul_of_nonneg_right h1 (sqNorm_nonneg φ)
    linarith
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hD : 0 ≤ 2 * C * sqNorm φ := mul_nonneg (by positivity) (sqNorm_nonneg φ)
  have hd : 0 < 2 * C * sqNorm φ + 1 := by linarith
  refine (key _ (div_pos hε hd)).trans ?_
  gcongr
  rw [div_mul_eq_mul_div, div_le_iff₀ hd]
  exact mul_le_mul_of_nonneg_left (by linarith) hε.le

/-- At `J = 0` the sector `N_↑ = N_↓` has a ground state that overlaps with the singlet and with
the triplet state of the unpaired electron and the impurity: the one with a definite direction of
the impurity spin. -/
private theorem exists_overlapping_ground (ht : IsOpenChain t 1) (hk : k ≤ N) {E₀ : ℝ}
    (hE₀ : IsLeastEnergy (kondoHamiltonian t v 0) (SpinSector HasImpurity (k + 1) (k + 1)) E₀) :
    ∃ u : ModeSet (N + 2) → ℂ, IsSupported (SpinSector HasImpurity (k + 1) (k + 1)) u
      ∧ kondoHamiltonian t v 0 *ᵥ u = (E₀ : ℂ) • u
      ∧ ∀ c : ℂ, c = 1 ∨ c = -1 → star (occupationKet (unpairedSet N (k + 1))
          - c • occupationKet (unpairedSetSwap N (k + 1))) ⬝ᵥ u ≠ 0 := by
  set H := kondoHamiltonian t v 0 with hH
  set p : ModeSet (N + 2) → Prop := SpinSector HasImpurity (k + 1) (k + 1) with hp
  have hk1 : k + 1 ≤ N + 1 := by omega
  have hsec := spinSector_unpaired (N := N) (by omega : 1 ≤ k + 1) hk1
  have hherm : H.IsHermitian := isHermitian_kondoHamiltonian ht.symm v 0
  have hpres : PreservesSupport p H := by
    intro S T hT hS
    by_contra h
    have h' := kondoHamiltonian_apply_ne_zero ht h
    exact hS ⟨h'.1.trans hT.1, h'.2.1.trans hT.2.1, h'.2.2.trans hT.2.2⟩
  -- without exchange the impurity spin is conserved
  have hdiag : ∀ {S T : ModeSet (N + 2)}, S ≠ T → H S T = kinetic t S T := by
    intro S T h
    rw [hH, kondoHamiltonian_apply_of_ne h, Complex.ofReal_zero, zero_mul, add_zero]
  have hd : ∀ {S T : ModeSet (N + 2)}, H S T ≠ 0 → ∀ σ, (mode (0, σ) ∈ S ↔ mode (0, σ) ∈ T) := by
    intro S T h σ
    rcases eq_or_ne S T with rfl | hST
    · rfl
    rw [hdiag hST] at h
    exact impurity_of_hop (hopStep_of_kinetic_ne_zero ht hST h) σ
  obtain ⟨g, hg0, hgs, hgE⟩ := hE₀.exists_eigenvector
  -- a ground state with a definite direction of the impurity spin
  obtain ⟨S₀, hS₀⟩ := Function.ne_iff.1 hg0
  have hS₀p : p S₀ := not_not.1 fun h => hS₀ (hgs S₀ h)
  obtain ⟨σ, hσ⟩ : ∃ σ : Fin 2, mode (0, σ) ∈ S₀ := by
    by_cases h : mode (0, 0) ∈ S₀
    · exact ⟨0, h⟩
    · exact ⟨1, (spinSector_down hS₀p).2 h⟩
  set q : ModeSet (N + 2) → Prop := fun S => p S ∧ mode (0, σ) ∈ S with hq
  set gσ : ModeSet (N + 2) → ℂ := fun S => if mode (0, σ) ∈ S then g S else 0 with hgσ
  have hgσs : IsSupported q gσ := fun S hS => by
    by_cases h : mode (0, σ) ∈ S
    · exact (ite_eq_left h).trans (hgs S fun h' => hS ⟨h', h⟩)
    · exact ite_eq_right h
  have hgσ0 : gσ ≠ 0 := fun h => hS₀ ((ite_eq_left hσ).symm.trans (congrFun h S₀))
  have hgσE : H *ᵥ gσ = (E₀ : ℂ) • gσ :=
    mulVec_ite_eq_smul_of_iff (r := fun S : ModeSet (N + 2) => mode (0, σ) ∈ S)
      (fun S T h => hd h σ) hgE
  have hqpres : PreservesSupport q H := by
    intro S T hT hS
    by_contra h
    exact hS ⟨not_not.1 fun h' => h (hpres S T hT.1 h'), (hd h σ).2 hT.2⟩
  have hqS₀ : q S₀ := ⟨hS₀p, hσ⟩
  obtain ⟨η, hη, hpos⟩ := ht.exists_siteSign
  have hspin : ∀ S T, q S → q T → (mode (0, 0) ∈ S ↔ mode (0, 0) ∈ T) := by
    intro S T hS hT
    have h01 : σ = 0 ∨ σ = 1 := by omega
    rcases h01 with h | h <;> rw [hq] at hS hT <;> subst h
    · exact iff_of_true hS.2 hT.2
    · exact iff_of_false ((spinSector_down hS.1).1 hS.2) ((spinSector_down hT.1).1 hT.2)
  obtain ⟨E', u, hE', hus, huE, hupos, -⟩ := exists_gauged_ground hherm hqpres ⟨S₀, hqS₀⟩
    (kondoSign η 0) (kondoSign_mul_self hη 0)
    (fun S T _ _ hST => kondoSign_offDiag_nonpos ht hη hpos hST)
    (fun S T hS hT => by
      have h := reflTransGen_kondoStep_of_spin (v := v) (J := 0) ht hη hpos hS.1 hT.1
        (hspin S T hS hT)
      -- the hops stay among the states with this direction of the impurity spin
      have lift : ∀ B, Relation.ReflTransGen
          (KondoStep t v 0 (k + 1) (k + 1)) S B → q B ∧ Relation.ReflTransGen
            (fun A B => q A ∧ q B ∧ A ≠ B ∧ H A B ≠ 0) S B := by
        intro B hB
        induction hB with
        | refl => exact ⟨hS, .refl⟩
        | tail _ hbc ih =>
          have hc := (hd hbc.2.2.2 σ).1 ih.1.2
          exact ⟨⟨hbc.2.1, hc⟩, ih.2.tail ⟨ih.1, ⟨hbc.2.1, hc⟩, hbc.2.2.1, hbc.2.2.2⟩⟩
      exact (lift T h).2)
  have husp : IsSupported p u := fun S hS => hus S fun h => hS h.1
  have hu0 : u ≠ 0 := fun h => by
    have := hupos S₀ hqS₀
    rw [h, Pi.zero_apply, mul_zero] at this
    exact lt_irrefl _ this
  have hEE : E' = E₀ := le_antisymm (hE'.le_of_eigenvector hgσs hgσ0 hgσE)
    (hE₀.le_of_eigenvector husp hu0 huE)
  refine ⟨u, husp, hEE ▸ huE, fun c hc => ?_⟩
  have hc1 : c ≠ 0 ∧ star c = c := by
    rcases hc with rfl | rfl <;> simp
  rw [star_sub, star_smul, sub_dotProduct, smul_dotProduct, hc1.2, smul_eq_mul,
    star_occupationKet_dotProduct, star_occupationKet_dotProduct]
  have hne : ∀ S, q S → u S ≠ 0 := fun S hS => right_ne_zero_of_mul (hupos S hS).ne'
  have h1 : mode (0, 0) ∈ unpairedSet N (k + 1) := by
    simp [unpairedSet, mode_mem_pairSet]
  have h2 : mode (0, 1) ∈ unpairedSetSwap N (k + 1) := by
    simp [unpairedSetSwap, mode_mem_pairSet]
  have h01 : σ = 0 ∨ σ = 1 := by omega
  rcases h01 with h | h
  · have hz : u (unpairedSetSwap N (k + 1)) = 0 := hus _ fun h' =>
      (spinSector_down hsec.2).1 h2 (h ▸ h'.2)
    rw [hz, mul_zero, sub_zero]
    exact hne _ ⟨hsec.1, h ▸ h1⟩
  · have hz : u (unpairedSet N (k + 1)) = 0 := hus _ fun h' =>
      (spinSector_down hsec.1).1 (h ▸ h'.2) h1
    rw [hz, zero_sub, neg_ne_zero]
    exact mul_ne_zero hc1.1 (hne _ ⟨hsec.2, h ▸ h2⟩)

/-- **The free spin is degenerate**: at `J = 0` and with an odd number `2k + 1` of electrons on the
chain, a singlet and a triplet both have the lowest energy. -/
theorem free_spin_degenerate (ht : IsOpenChain t 1)
    (hv : ∀ i, Commute (diagonal fun S => (v S : ℂ)) (electronSpin i)) (hk : k ≤ N) :
    ∃ E : ℝ, IsLeastEnergy (kondoHamiltonian t v 0) (SpinShell HasImpurity (2 * k + 2)) E
      ∧ (∃ ψ : ModeSet (N + 2) → ℂ, ψ ≠ 0 ∧ IsSupported (SpinShell HasImpurity (2 * k + 2)) ψ
        ∧ kondoHamiltonian t v 0 *ᵥ ψ = (E : ℂ) • ψ ∧ electronSpinSq (N + 2) *ᵥ ψ = 0)
      ∧ ∃ ψ : ModeSet (N + 2) → ℂ, ψ ≠ 0 ∧ IsSupported (SpinShell HasImpurity (2 * k + 2)) ψ
        ∧ kondoHamiltonian t v 0 *ᵥ ψ = (E : ℂ) • ψ
        ∧ electronSpinSq (N + 2) *ᵥ ψ = (2 : ℂ) • ψ := by
  set H := kondoHamiltonian t v 0 with hH
  set p : ModeSet (N + 2) → Prop := SpinSector HasImpurity (k + 1) (k + 1) with hp
  have hk1 : k + 1 ≤ N + 1 := by omega
  have hsec := spinSector_unpaired (N := N) (by omega : 1 ≤ k + 1) hk1
  have hherm : H.IsHermitian := isHermitian_kondoHamiltonian ht.symm v 0
  have hpres : PreservesSupport p H := by
    intro S T hT hS
    by_contra h
    have h' := kondoHamiltonian_apply_ne_zero ht h
    exact hS ⟨h'.1.trans hT.1, h'.2.1.trans hT.2.1, h'.2.2.trans hT.2.2⟩
  obtain ⟨E₀, hE₀⟩ := exists_isLeastEnergy hherm hpres ⟨_, hsec.1⟩
  have hshell : ∀ ψ, IsSupported p ψ → IsSupported (SpinShell HasImpurity (2 * k + 2)) ψ :=
    fun ψ hψ => hψ.shell (by omega)
  obtain ⟨g, hg0, hgs, hgE⟩ := hE₀.exists_eigenvector
  have hleast : IsLeastEnergy H (SpinShell HasImpurity (2 * k + 2)) E₀ :=
    ⟨⟨g, hg0, hshell g hgs, hgE⟩, fun φ hφ => le_quadForm_shell ht hv hk hE₀ φ hφ⟩
  obtain ⟨u, husp, huE, hover⟩ := exists_overlapping_ground ht hk hE₀
  -- the ground states of the sector
  set V : Submodule ℂ (ModeSet (N + 2) → ℂ) :=
    { carrier := {w | IsSupported p w ∧ H *ᵥ w = (E₀ : ℂ) • w}
      add_mem' := fun ha hb => ⟨ha.1.add hb.1, by rw [mulVec_add, ha.2, hb.2, smul_add]⟩
      zero_mem' := ⟨fun _ _ => rfl, by rw [mulVec_zero, smul_zero]⟩
      smul_mem' := fun c w hw => ⟨hw.1.smul c, by rw [mulVec_smul, hw.2, smul_comm]⟩ }
  have hV : ∀ w ∈ V, electronSpinSq (N + 2) *ᵥ w ∈ V := by
    intro w hw
    refine ⟨(preservesSupport_electronSpinSq_sector HasImpurity _ _).mulVec hw.1, ?_⟩
    have hc : Commute H (electronSpinSq (N + 2)) :=
      commute_electronSpinSq_of_spin (commute_kondoHamiltonian_electronSpin hv t 0)
    rw [mulVec_mulVec, hc.eq, ← mulVec_mulVec, hw.2, mulVec_smul]
  have huV : u ∈ V := ⟨husp, huE⟩
  have main : ∀ (c j : ℂ) (r : ℝ), c = 1 ∧ j = 0 ∨ c = -1 ∧ j = 1 → j * (j + 1) = r →
      ∃ w : ModeSet (N + 2) → ℂ, w ≠ 0 ∧ IsSupported (SpinShell HasImpurity (2 * k + 2)) w
        ∧ H *ᵥ w = (E₀ : ℂ) • w ∧ electronSpinSq (N + 2) *ᵥ w = (r : ℂ) • w := by
    intro c j r hc hr
    set φ := occupationKet (unpairedSet N (k + 1))
      - c • occupationKet (unpairedSetSwap N (k + 1)) with hφ
    have hφS : electronSpinSq (N + 2) *ᵥ φ = (r : ℂ) • φ := by
      rw [← hr]
      exact electronSpinSq_mulVec_unpaired (by omega) hk1 hc
    obtain ⟨w, hwV, hw0, hwS⟩ := exists_eigenvector_of_invariant_overlap
      isHermitian_electronSpinSq V hV hφS huV
      (hover c (hc.imp And.left And.left))
    exact ⟨w, hw0, hshell w hwV.1, hwV.2, hwS⟩
  obtain ⟨s, hs0, hss, hsE, hsS⟩ := main 1 0 0 (Or.inl ⟨rfl, rfl⟩) (by simp)
  obtain ⟨w, hw0, hws, hwE, hwS⟩ := main (-1) 1 2 (Or.inr ⟨rfl, rfl⟩) (by norm_num)
  refine ⟨E₀, hleast, ⟨s, hs0, hss, hsE, ?_⟩, w, hw0, hws, hwE, ?_⟩
  · rw [hsS, Complex.ofReal_zero, zero_smul]
  · rw [hwS, Complex.ofReal_ofNat]

end PhysicsMath.CondensedMatter.KondoEffect
