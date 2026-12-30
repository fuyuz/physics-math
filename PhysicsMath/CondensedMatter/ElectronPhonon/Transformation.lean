module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import PhysicsMath.CondensedMatter.ElectronPhonon.Polaron

/-!
# The first transformation of Lee, Low and Pines

Electron and lattice together: the state is a function of the position `x` of the electron with
values in the states of the vibrations, and the Hamiltonian is Fröhlich's (`ħ = 1`)

`H = -∇²/(2m) + ∑ ω_j a†_j a_j + ∑ v_j (e^{ik_j·x} a_j + e^{-ik_j·x} a†_j)`.

The total momentum `P` is conserved. On a state of total momentum `P`,
`F(x) = e^{i(P - K)·x} ψ` with `K = ∑ k_j a†_j a_j`, the Hamiltonian acts as
`(H F)(x) = e^{i(P - K)·x} H(P) ψ`, where `H(P)` of `Polaron.lean` does not contain the position of
the electron. In the number states `F(x)` has the components `e^{i(P - K(n))·x} ψ(n)` with
`K(n) = ∑ n_j k_j`, and the identity is stated and proved component by component.

## Physical input
Fröhlich's Hamiltonian with finitely many modes (an input that describes the system). No new
postulate. The transformation is exact.

## Main definitions
- `quantaMomentum k n`: `K(n)`
- `totalMomentumState k P ψ x`: `F(x)`
- `froehlichAction m ω v k F x n`: the component `n` of `H F` at the point `x`

## Main results
- `froehlichAction_eq`: at each position, `H` is the kinetic energy of the electron plus the
  linear coupling of the vibrations to a source at that position
- `froehlichAction_totalMomentumState`: **`H F = e^{i(P - K)·x} H(P) ψ`**

## Not covered
That every state is a superposition of states of this form, self-adjointness.

## References
- T. D. Lee, F. E. Low, D. Pines, *The Motion of Slow Electrons in a Polar Crystal*,
  Phys. Rev. 90, 297 (1953)
- H. Fröhlich, *Electrons in lattice fields*, Adv. Phys. 3, 325 (1954)
-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace PhysicsMath.CondensedMatter.ElectronPhonon

variable {κ ι : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] (k : κ → EuclideanSpace ℝ ι)
  (P : EuclideanSpace ℝ ι)

/-- The momentum `K(n) = ∑ n_j k_j` of the vibrations in the number state `n`. -/
noncomputable def quantaMomentum (n : κ → ℕ) : EuclideanSpace ℝ ι := ∑ j, (n j : ℝ) • k j

omit [Fintype ι] in
private theorem quantaMomentum_add_single (n : κ → ℕ) (j : κ) :
    quantaMomentum k (n + Pi.single j 1) = quantaMomentum k n + k j := by
  have h : ∀ l, ((n + Pi.single j 1 : κ → ℕ) l : ℝ) • k l
      = (n l : ℝ) • k l + if l = j then k l else 0 := by
    intro l
    rw [Pi.add_apply, Nat.cast_add, add_smul, Pi.single_apply]
    split_ifs <;> simp
  simp only [quantaMomentum, h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]

/-- The phase `e^{i(P - K(n))·x}`. -/
noncomputable def momentumPhase (n : κ → ℕ) (x : EuclideanSpace ℝ ι) : ℂ :=
  Complex.exp ((⟪P - quantaMomentum k n, x⟫_ℝ : ℝ) * Complex.I)

omit [DecidableEq κ] in
private theorem norm_momentumPhase (n : κ → ℕ) (x : EuclideanSpace ℝ ι) :
    ‖momentumPhase k P n x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

omit [DecidableEq κ] in
/-- A phase does not change the decrease in the number of quanta. -/
theorem isRapid_momentumPhase (ψ : rapidStates κ) (x : EuclideanSpace ℝ ι) :
    IsRapid fun n => momentumPhase k P n x * (ψ : lp (fun _ : κ → ℕ => ℂ) 2) n := by
  intro m
  simp only [norm_mul, norm_momentumPhase, one_mul]
  exact rapidStates_isRapid ψ m

/-- The state of total momentum `P`, `F(x) = e^{i(P - K)·x} ψ`, at the position `x` of the
electron. -/
noncomputable def totalMomentumState (ψ : rapidStates κ) (x : EuclideanSpace ℝ ι) :
    rapidStates κ :=
  rapidState _ (isRapid_momentumPhase k P ψ x)

omit [DecidableEq κ] in
theorem totalMomentumState_apply (ψ : rapidStates κ) (x : EuclideanSpace ℝ ι) (n : κ → ℕ) :
    (totalMomentumState k P ψ x : lp (fun _ : κ → ℕ => ℂ) 2) n
      = momentumPhase k P n x * (ψ : lp (fun _ : κ → ℕ => ℂ) 2) n :=
  rapidState_apply _ _ _

/-- The component `n` of **Fröhlich's Hamiltonian** applied to a state `F` of electron and
lattice, at the position `x`:
`(-∇²/(2m) + ∑ ω a†a + ∑ v (e^{ik·x} a + e^{-ik·x} a†)) F`. -/
noncomputable def froehlichAction [DecidableEq ι] (m : ℝ) (ω v : κ → ℝ)
    (F : EuclideanSpace ℝ ι → rapidStates κ) (x : EuclideanSpace ℝ ι) (n : κ → ℕ) : ℂ :=
  -((2 * m : ℝ) : ℂ)⁻¹ * (∑ i, iteratedDeriv 2
      (fun s : ℝ => (F (x + s • EuclideanSpace.single i 1) : lp (fun _ : κ → ℕ => ℂ) 2) n) 0)
    + ∑ j, (ω j : ℂ)
      * (raiseState j (lowerState j (F x)) : lp (fun _ : κ → ℕ => ℂ) 2) n
    + ∑ j, (v j : ℂ)
      * (Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I)
          * (lowerState j (F x) : lp (fun _ : κ → ℕ => ℂ) 2) n
        + Complex.exp ((-⟪k j, x⟫_ℝ : ℝ) * Complex.I)
          * (raiseState j (F x) : lp (fun _ : κ → ℕ => ℂ) 2) n)

/-- Fröhlich's Hamiltonian is the kinetic energy of the electron and, at each position, the
Hamiltonian of the vibrations with the linear coupling `g_j = v_j e^{-ik_j·x}`. -/
theorem froehlichAction_eq [DecidableEq ι] (m : ℝ) (ω v : κ → ℝ)
    (F : EuclideanSpace ℝ ι → rapidStates κ) (x : EuclideanSpace ℝ ι) (n : κ → ℕ) :
    froehlichAction k m ω v F x n
      = -((2 * m : ℝ) : ℂ)⁻¹ * (∑ i, iteratedDeriv 2
          (fun s : ℝ => (F (x + s • EuclideanSpace.single i 1) : lp (fun _ : κ → ℕ => ℂ) 2) n) 0)
        + rapidComponent n ((numberModes κ).linearHamiltonian ω
          (fun j => (v j : ℂ) * Complex.exp ((-⟪k j, x⟫_ℝ : ℝ) * Complex.I)) (F x)) := by
  have he : ∀ j, conj (Complex.exp ((-⟪k j, x⟫_ℝ : ℝ) * Complex.I))
      = Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I) := by
    intro j
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
      neg_mul_neg]
  have ha : (numberModes κ).a = lowerState := rfl
  have had : (numberModes κ).adag = raiseState := rfl
  simp only [froehlichAction, BosonModes.linearHamiltonian_apply, ha, had, map_add, map_sum,
    map_smul, smul_eq_mul, map_mul, Complex.conj_ofReal, he, rapidComponent_apply, add_assoc]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by ring

/-- `e^{ik_j·x} a_j` passes the phases. -/
private theorem exp_mul_lowerState_totalMomentumState (ψ : rapidStates κ)
    (x : EuclideanSpace ℝ ι) (n : κ → ℕ) (j : κ) :
    Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I)
        * (lowerState j (totalMomentumState k P ψ x) : lp (fun _ : κ → ℕ => ℂ) 2) n
      = momentumPhase k P n x * (lowerState j ψ : lp (fun _ : κ → ℕ => ℂ) 2) n := by
  have e : Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I) * momentumPhase k P (n + Pi.single j 1) x
      = momentumPhase k P n x := by
    rw [momentumPhase, momentumPhase, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      quantaMomentum_add_single, ← sub_sub, inner_sub_left (P - quantaMomentum k n),
      add_sub_cancel]
  rw [lowerState_apply, lowerState_apply, totalMomentumState_apply, ← e]
  ring

/-- `e^{-ik_j·x} a†_j` passes the phases. -/
private theorem exp_mul_raiseState_totalMomentumState (ψ : rapidStates κ)
    (x : EuclideanSpace ℝ ι) (n : κ → ℕ) (j : κ) :
    Complex.exp ((-⟪k j, x⟫_ℝ : ℝ) * Complex.I)
        * (raiseState j (totalMomentumState k P ψ x) : lp (fun _ : κ → ℕ => ℂ) 2) n
      = momentumPhase k P n x * (raiseState j ψ : lp (fun _ : κ → ℕ => ℂ) 2) n := by
  rw [raiseState_apply, raiseState_apply, totalMomentumState_apply]
  rcases eq_or_ne (n j) 0 with h | h
  · simp [h]
  have e : Complex.exp ((-⟪k j, x⟫_ℝ : ℝ) * Complex.I)
      * momentumPhase k P (n - Pi.single j 1) x = momentumPhase k P n x := by
    have hq := quantaMomentum_add_single k (n - Pi.single j 1) j
    rw [sub_add_single h] at hq
    rw [momentumPhase, momentumPhase, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      hq, ← sub_sub, inner_sub_left (P - _) (k j), neg_add_eq_sub]
  rw [← e]
  ring

/-- On the states of total momentum `P` the position of the electron drops out of the Hamiltonian
of the vibrations. -/
private theorem linearHamiltonian_totalMomentumState (ω v : κ → ℝ) (ψ : rapidStates κ)
    (x : EuclideanSpace ℝ ι) (n : κ → ℕ) :
    rapidComponent n ((numberModes κ).linearHamiltonian ω
        (fun j => (v j : ℂ) * Complex.exp ((-⟪k j, x⟫_ℝ : ℝ) * Complex.I))
        (totalMomentumState k P ψ x))
      = momentumPhase k P n x
        * rapidComponent n ((numberModes κ).linearHamiltonian ω (fun j => (v j : ℂ)) ψ) := by
  have he : ∀ j, conj (Complex.exp ((-⟪k j, x⟫_ℝ : ℝ) * Complex.I))
      = Complex.exp ((⟪k j, x⟫_ℝ : ℝ) * Complex.I) := by
    intro j
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg,
      neg_mul_neg]
  have ha : (numberModes κ).a = lowerState := rfl
  have had : (numberModes κ).adag = raiseState := rfl
  simp only [BosonModes.linearHamiltonian_apply, ha, had, map_add, map_sum, map_smul,
    smul_eq_mul, map_mul, Complex.conj_ofReal, he, rapidComponent_apply, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [raiseState_lowerState_apply, raiseState_lowerState_apply, totalMomentumState_apply]
    ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    linear_combination (v j : ℂ) * exp_mul_lowerState_totalMomentumState k P ψ x n j
      + (v j : ℂ) * exp_mul_raiseState_totalMomentumState k P ψ x n j

omit [DecidableEq κ] in
private theorem iteratedDeriv_momentumPhase [DecidableEq ι] (n : κ → ℕ)
    (x : EuclideanSpace ℝ ι) (i : ι) (c : ℂ) :
    iteratedDeriv 2 (fun s : ℝ => momentumPhase k P n (x + s • EuclideanSpace.single i 1) * c) 0
      = -(((P - quantaMomentum k n) i : ℝ) : ℂ) ^ 2 * (momentumPhase k P n x * c) := by
  set q : ℝ := (P - quantaMomentum k n) i with hq
  have e : (fun s : ℝ => momentumPhase k P n (x + s • EuclideanSpace.single i 1) * c)
      = fun s : ℝ => momentumPhase k P n x * c * Complex.exp ((q : ℂ) * Complex.I * s) := by
    funext s
    have h : ⟪P - quantaMomentum k n, x + s • EuclideanSpace.single i 1⟫_ℝ
        = ⟪P - quantaMomentum k n, x⟫_ℝ + q * s := by
      rw [inner_add_right, real_inner_smul_right, EuclideanSpace.inner_single_right, one_mul,
        conj_trivial, ← hq, mul_comm s]
    have h' : ((q : ℂ) * Complex.I * s) = ((q * s : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [momentumPhase, momentumPhase, h, h', Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  have hd : ∀ d : ℂ, deriv (fun s : ℝ => d * Complex.exp ((q : ℂ) * Complex.I * s))
      = fun s : ℝ => d * ((q : ℂ) * Complex.I) * Complex.exp ((q : ℂ) * Complex.I * s) := by
    intro d
    funext s
    have h1 : HasDerivAt (fun s : ℝ => (q : ℂ) * Complex.I * s) ((q : ℂ) * Complex.I) s := by
      simpa using ((hasDerivAt_id s).ofReal_comp).const_mul ((q : ℂ) * Complex.I)
    rw [(h1.cexp.const_mul d).deriv]
    ring
  rw [e, iteratedDeriv_succ, iteratedDeriv_one, hd, hd]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one]
  rw [mul_assoc (momentumPhase k P n x * c), ← sq, mul_pow, Complex.I_sq]
  ring

omit [Fintype ι] in
private theorem phononMomentum_numberModes (i : ι) (ψ : rapidStates κ) (n : κ → ℕ) :
    ((numberModes κ).phononMomentum k i ψ : lp (fun _ : κ → ℕ => ℂ) 2) n
      = (quantaMomentum k n i : ℂ) * (ψ : lp (fun _ : κ → ℕ => ℂ) 2) n := by
  have h : ((numberModes κ).phononMomentum k i ψ : lp (fun _ : κ → ℕ => ℂ) 2) n
      = ∑ j, (k j i : ℂ)
        * (raiseState j (lowerState j ψ) : lp (fun _ : κ → ℕ => ℂ) 2) n := by
    rw [BosonModes.phononMomentum_apply, Submodule.coe_sum, FunLike.coe_sum, Finset.sum_apply]
    rfl
  have hq : quantaMomentum k n i = ∑ j, k j i * (n j : ℝ) := by
    rw [quantaMomentum, WithLp.ofLp_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [PiLp.smul_apply, smul_eq_mul, mul_comm]
  rw [h, hq, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [raiseState_lowerState_apply, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]

omit [Fintype ι] in
private theorem electronMomentum_numberModes (i : ι) (ψ : rapidStates κ) (n : κ → ℕ) :
    ((numberModes κ).electronMomentum k P i ψ : lp (fun _ : κ → ℕ => ℂ) 2) n
      = (((P - quantaMomentum k n) i : ℝ) : ℂ) * (ψ : lp (fun _ : κ → ℕ => ℂ) 2) n := by
  rw [BosonModes.electronMomentum_apply, Submodule.coe_sub, FunLike.coe_sub, Pi.sub_apply,
    Submodule.coe_smul, FunLike.coe_smul, Pi.smul_apply, phononMomentum_numberModes,
    PiLp.sub_apply, Complex.ofReal_sub, smul_eq_mul, sub_mul]

/-- **The first transformation of Lee, Low and Pines**: on a state of total momentum `P`,
`F(x) = e^{i(P - K)·x} ψ`, Fröhlich's Hamiltonian acts as `e^{i(P - K)·x} H(P) ψ`. -/
theorem froehlichAction_totalMomentumState [DecidableEq ι] (m : ℝ) (ω v : κ → ℝ)
    (ψ : rapidStates κ) (x : EuclideanSpace ℝ ι) (n : κ → ℕ) :
    froehlichAction k m ω v (totalMomentumState k P ψ) x n
      = momentumPhase k P n x
        * ((numberModes κ).polaronHamiltonian k m ω v P ψ : lp (fun _ : κ → ℕ => ℂ) 2) n := by
  have hkin : ∀ i, iteratedDeriv 2 (fun s : ℝ => (totalMomentumState k P ψ
        (x + s • EuclideanSpace.single i 1) : lp (fun _ : κ → ℕ => ℂ) 2) n) 0
      = -(momentumPhase k P n x * rapidComponent n ((numberModes κ).electronMomentum k P i
        ((numberModes κ).electronMomentum k P i ψ))) := by
    intro i
    simp only [totalMomentumState_apply, rapidComponent_apply]
    rw [iteratedDeriv_momentumPhase, electronMomentum_numberModes, electronMomentum_numberModes]
    ring
  rw [froehlichAction_eq, linearHamiltonian_totalMomentumState, ← rapidComponent_apply,
    BosonModes.polaronHamiltonian, LinearMap.add_apply, map_add, mul_add]
  simp only [hkin, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul,
    map_sum, smul_eq_mul, Finset.sum_neg_distrib, neg_mul_neg, ← Finset.mul_sum]
  ring

end PhysicsMath.CondensedMatter.ElectronPhonon
