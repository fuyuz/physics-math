module

public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.ParticlePhysics.Anomalies.Yukawa

/-!
# Electric charges

A Higgs field `(0, v/√2)` of hypercharge `y_H ≠ 0` leaves one combination of `T₃` and the
hypercharge `Y` unbroken, `Q = T₃ + Y/(2 y_H)` (`Electroweak/Masses.lean` proves this for
`y_H = 1/2`): the electric charge, in the unit of the charge of the positron. The anomaly
conditions and the couplings to the Higgs field then give the charges of all fermions. No charge is
put in by hand.

## Physical assumptions
No gauge anomaly (the mixed anomaly with gravity is not needed); the couplings are invariant
(`IsYukawaCharged`).

## Main results
- `smRep_chargeGenerator`: the charge is the generator of an element of the gauge algebra
- `charges`: quarks have `(N+1)/(2N)` and `-(N-1)/(2N)`, the neutrino is neutral, the electron has
  `-1`, and the left- and right-handed parts have the same charge
- `hydrogen_neutral`: with three colours a proton and an electron, and a neutron, are neutral
- `baryon_charge`: the charge of `N` quarks
- `charges_of_dirac`: with a right-handed neutrino without a
  Majorana mass the neutrino and the neutron may be charged, while hydrogen stays neutral

## References
- C. Q. Geng, R. E. Marshak, *Uniqueness of quark and lepton representations in the standard model
  from the anomalies viewpoint*, Phys. Rev. D 39, 693 (1989)
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*, §20.2
-/

@[expose] public section

open Matrix Complex PhysicsMath.Mathematics PhysicsMath.GaugeTheory.YangMills
open scoped Kronecker

namespace PhysicsMath.ParticlePhysics.Anomalies

variable {N : ℕ} {h : Hypercharges} {yH : ℝ}

/-- The electric charge `T₃ + Y/(2 y_H)` of a state with weak isospin `t₃` and hypercharge `y`,
for a Higgs field of hypercharge `y_H`. -/
noncomputable def electricCharge (yH t₃ y : ℝ) : ℝ := t₃ + y / (2 * yH)

/-- The weak isospin of the two members of a doublet. -/
noncomputable def isospin : Fin 2 → ℝ := ![1 / 2, -(1 / 2)]

/-- The charges of the left-handed fermions of one generation. -/
noncomputable def chargeOf (N : ℕ) (h : Hypercharges) (yH : ℝ) : Generation N → ℝ :=
  Sum.elim
    (Sum.elim (fun p => electricCharge yH (isospin p.2) h.q)
      (fun _ => electricCharge yH 0 h.u))
    (Sum.elim (fun _ => electricCharge yH 0 h.d)
      (Sum.elim (fun a => electricCharge yH (isospin a) h.l)
        (fun _ => electricCharge yH 0 h.e)))

/-- The element `(0, i σ₃/2, 1/(2 y_H))` of the gauge algebra. -/
noncomputable def chargeGenerator (N : ℕ) (yH : ℝ) : GaugeLie N :=
  (0, ⟨(I / 2) • pauliSigma 2, mem_specialUnitaryAlgebra.2 ⟨by
      have h2 : star (I / 2) = -(I / 2) := by
        rw [star_def, map_div₀, conj_I, map_ofNat, neg_div]
      rw [star_smul, h2, star_eq_conjTranspose, conjTranspose_pauliSigma, neg_smul],
    by simp [pauliSigma, trace_fin_two]⟩⟩, (2 * yH)⁻¹)

/-- The representation of `chargeGenerator` is `i` times the diagonal matrix of the charges. -/
theorem smRep_chargeGenerator :
    smRep N h (chargeGenerator N yH) = diagonal (fun s => I * chargeOf N h yH s) := by
  have hc : colour (chargeGenerator N yH) = 0 := rfl
  have hw : weak (chargeGenerator N yH) = diagonal fun a => I * isospin a := by
    change (I / 2) • pauliSigma 2 = _
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauliSigma, isospin, div_eq_mul_inv]
  have ha : abelian (chargeGenerator N yH) = (2 * yH)⁻¹ := rfl
  have phase : ∀ {n : Type} [DecidableEq n] (y : ℝ),
      phaseRep N n y (chargeGenerator N yH)
        = diagonal fun _ => I * electricCharge yH 0 y := by
    intro n _ y
    rw [phaseRep_apply, ha, smul_one_eq_diagonal, electricCharge]
    congr 1
    funext _
    push_cast
    ring
  have hq : quarkDoubletRep N h.q (chargeGenerator N yH)
      = diagonal fun p => I * electricCharge yH (isospin p.2) h.q := by
    rw [quarkDoubletRep_apply, hc, hw, ha, zero_kronecker, zero_add, ← diagonal_one,
      diagonal_kronecker_diagonal, smul_one_eq_diagonal, diagonal_add]
    congr 1
    funext p
    rw [electricCharge]
    push_cast
    ring
  have hanti : ∀ y, antiquarkRep N y (chargeGenerator N yH)
      = diagonal fun _ => I * electricCharge yH 0 y := fun y => by
    rw [antiquarkRep_apply, hc, transpose_zero, neg_zero, zero_add, ← phaseRep_apply, phase]
  have hl : doubletRep N h.l (chargeGenerator N yH)
      = diagonal fun a => I * electricCharge yH (isospin a) h.l := by
    rw [doubletRep_apply, hw, ha, smul_one_eq_diagonal, diagonal_add]
    congr 1
    funext a
    rw [electricCharge]
    push_cast
    ring
  rw [smRep]
  simp only [blockSum_apply, hq, hanti, hl, phase, fromBlocks_diagonal]
  congr 1
  funext s
  rcases s with (p | c) | (c | a | e) <;> rfl

/-- **The charges of one generation.** The listed states are the left-handed `u`, `d`, `u^c`,
`d^c`, `ν`, `e`, `e^c`. -/
structure StandardCharges (N : ℕ) (h : Hypercharges) (yH : ℝ) : Prop where
  /-- Left-handed up quark. -/
  up : electricCharge yH (1 / 2) h.q = (N + 1) / (2 * N)
  /-- Left-handed down quark. -/
  down : electricCharge yH (-(1 / 2)) h.q = -((N - 1) / (2 * N))
  /-- `u^c`: minus the charge of the up quark. -/
  antiUp : electricCharge yH 0 h.u = -((N + 1) / (2 * N))
  /-- `d^c`: minus the charge of the down quark. -/
  antiDown : electricCharge yH 0 h.d = (N - 1) / (2 * N)
  /-- Neutrino. -/
  neutrino : electricCharge yH (1 / 2) h.l = 0
  /-- Left-handed electron. -/
  electron : electricCharge yH (-(1 / 2)) h.l = -1
  /-- `e^c`: minus the charge of the electron. -/
  positron : electricCharge yH 0 h.e = 1

/-- **Charge quantization**: without gauge anomalies and with a charged Higgs field that gives all
fermions their masses, the charges are those observed. -/
theorem charges (hN : 2 ≤ N) (hcubic : ∀ X, trace (smRep N h X ^ 3) = 0)
    (hY : IsYukawaCharged h yH) (hH : yH ≠ 0) : StandardCharges N h yH := by
  obtain ⟨hs, he⟩ := (cubic_and_yukawa_iff hN yH).1 ⟨hcubic, hY⟩
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  have hq : h.q ≠ 0 := fun h0 => hH (by rw [he, h0, mul_zero])
  have hu : h.u = -((N + 1) * h.q) := congrArg Hypercharges.u hs
  have hd : h.d = (N - 1) * h.q := congrArg Hypercharges.d hs
  have hl : h.l = -(N * h.q) := congrArg Hypercharges.l hs
  have hee : h.e = 2 * N * h.q := congrArg Hypercharges.e hs
  constructor <;> simp only [electricCharge, he, hu, hd, hl, hee] <;> field_simp <;> ring

/-- **The hydrogen atom is neutral**: with three colours the charges of `uud` and of the electron
cancel, and so do those of `udd`. -/
theorem hydrogen_neutral (hcubic : ∀ X, trace (smRep 3 h X ^ 3) = 0)
    (hY : IsYukawaCharged h yH) (hH : yH ≠ 0) :
    2 * electricCharge yH (1 / 2) h.q + electricCharge yH (-(1 / 2)) h.q
        + electricCharge yH (-(1 / 2)) h.l = 0 ∧
      electricCharge yH (1 / 2) h.q + 2 * electricCharge yH (-(1 / 2)) h.q = 0 := by
  have c := charges (by norm_num) hcubic hY hH
  rw [c.up, c.down, c.electron]
  norm_num

/-- A state of `N` quarks, `k` of them of up type, has the charge `k - (N - 1)/2`: it is an
integer for an odd number of colours. -/
theorem baryon_charge (hN : 2 ≤ N) (hcubic : ∀ X, trace (smRep N h X ^ 3) = 0)
    (hY : IsYukawaCharged h yH) (hH : yH ≠ 0) (k : ℝ) :
    k * electricCharge yH (1 / 2) h.q + (N - k) * electricCharge yH (-(1 / 2)) h.q
      = k - (N - 1) / 2 := by
  have c := charges hN hcubic hY hH
  have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by lia)
  rw [c.up, c.down]
  field_simp
  ring

/-! ### A right-handed neutrino without Majorana mass -/

/-- With the couplings of a Dirac neutrino the neutrino has the charge `-y_ν/(2 y_H)`, the neutron
`udd` the opposite one, and the hydrogen atom is still neutral. -/
theorem charges_of_dirac {ν : ℝ} (hcubic : ∀ X, trace (nuRep 3 h ν X ^ 3) = 0)
    (hY : IsYukawaCharged h yH) (hν : h.l + ν + yH = 0) (hH : yH ≠ 0) :
    electricCharge yH (1 / 2) h.l = -(ν / (2 * yH)) ∧
      electricCharge yH (1 / 2) h.q + 2 * electricCharge yH (-(1 / 2)) h.q = ν / (2 * yH) ∧
      2 * electricCharge yH (1 / 2) h.q + electricCharge yH (-(1 / 2)) h.q
        + electricCharge yH (-(1 / 2)) h.l = 0 := by
  have hsum : hyperchargeSum 3 h ν = 0 := by
    have hu : h.u = -h.q - yH := by linear_combination hY.up
    have hd : h.d = -h.q + yH := by linear_combination hY.down
    have he : h.e = -h.l + yH := by linear_combination hY.lepton
    have hn : ν = -h.l - yH := by linear_combination hν
    rw [hyperchargeSum, hu, hd, he, hn]
    ring
  have ha : IsAnomalyFree (nuRep 3 h ν) := (isAnomalyFree_nuRep_iff_equations (by norm_num)).2
    ⟨(cubic_nuRep_iff (by norm_num)).1 hcubic, hsum⟩
  obtain ⟨hs, hn⟩ := (isAnomalyFree_yukawa_nu_iff (by norm_num) yH).1 ⟨ha, hY, hν⟩
  have hl : h.l = -(3 * h.q) := by
    have := congrArg Hypercharges.l hs
    simpa using this
  have hq : h.q = (ν + yH) / 3 := by
    rw [hn]
    push_cast
    ring
  refine ⟨?_, ?_, ?_⟩ <;> simp only [electricCharge, hl, hq] <;> field_simp <;> ring

end PhysicsMath.ParticlePhysics.Anomalies
