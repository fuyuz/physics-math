module

public import PhysicsMath.Mathematics.PauliMatrices
public import PhysicsMath.ParticlePhysics.QuarkModel.Baryons
public import PhysicsMath.ParticlePhysics.QuarkModel.Multiplets

/-!
# Magnetic moments and the axial coupling

The magnetic moment of a hadron at rest in the quark model is `∑_q μ_q σ_z` in its spin–flavour
state. For the octet with spin up this gives all moments in terms of the three quark moments, and
`μ_p/μ_n = -3/2` if the moments of the quarks are proportional to their charges.

## Physical assumptions
Those of `Baryons`. The magnetic moment operator `∑_i μ(f_i) σ_z(i)` is an input that describes the
system: quarks at rest, no orbital motion, no contribution of gluons or quark pairs. The quark
moments `μ` are free parameters.

## Main definitions
- `spinUpBaryon B`: the spin–flavour state of the octet baryon `B` with spin up (not normalized)
- `momentOp μ`, `expectation μ Ψ`: the operator `∑ μ σ_z` and its mean value

## Main results
- `spinInner_spinUpBaryon_self`: the norm
- `expectation_doubletMap_single`: the mean value for any traceless flavour matrix
- `expectation_proton`, `expectation_neutron`, and the other octet moments
- `proton_div_neutron`: `μ_p/μ_n = -3/2`
- `expectation_delta`: the moment of the `Δ⁺⁺` is `3 μ_u`
- `axialCoupling_proton`: `G_A/G_V = 5/3`

## References
- M. A. B. Bég, B. W. Lee, A. Pais, *SU(6) and electromagnetic interactions*, Phys. Rev. Lett.
  13, 514 (1964)
- S. Navas et al. (Particle Data Group), *Review of particle physics*, Phys. Rev. D 110, 030001
  (2024): the measured values of `μ_p/μ_n` and `G_A/G_V`
-/

@[expose] public section

namespace PhysicsMath.ParticlePhysics.QuarkModel

open Matrix Complex PhysicsMath.Mathematics
open scoped ComplexConjugate

/-- Twice the `z` component of the spin of a quark in the state `0` (up) or `1` (down). -/
def spinZ : Fin 2 → ℝ := ![1, -1]

/-- `spinZ` is the diagonal of the Pauli matrix `σ_z`. -/
theorem pauliSigma_two_apply (x y : Fin 2) :
    pauliSigma 2 x y = if x = y then (spinZ x : ℂ) else 0 := by
  fin_cases x <;> fin_cases y <;> simp [pauliSigma, spinZ]

/-- Spin–flavour states of three quarks. -/
local notation "SF" => (Fin 3 → Fin 3) → (Fin 3 → Fin 2) → ℂ

/-- The inner product of spin–flavour states. -/
noncomputable def spinInner (Ψ Φ : SF) : ℂ := ∑ f, ∑ s, conj (Ψ f s) * Φ f s

/-- The operator `∑_i μ(f_i) σ_z(i)`. -/
noncomputable def momentOp (μ : Fin 3 → ℝ) (Ψ : SF) : SF :=
  fun f s => ((∑ i, μ (f i) * spinZ (s i) : ℝ) : ℂ) * Ψ f s

/-- The mean value of `∑ μ σ_z` in the state `Ψ`. -/
noncomputable def expectation (μ : Fin 3 → ℝ) (Ψ : SF) : ℝ :=
  (spinInner Ψ (momentOp μ Ψ)).re / (spinInner Ψ Ψ).re

/-- The spin–flavour state of an octet baryon with spin up. -/
noncomputable def spinUpBaryon (B : OctetBaryon) : SF :=
  doubletMap (Pi.single 0 (octetMatrix B))

/-! ### The inner products -/

private theorem momentOp_mem (μ : Fin 3 → ℝ) {Ψ : SF} (h : Ψ ∈ jointSymmetric) :
    momentOp μ Ψ ∈ jointSymmetric := by
  intro π f s
  simp only [momentOp, h π f s, Function.comp_apply]
  rw [Equiv.sum_comp π fun i => μ (f i) * spinZ (s i)]

/-- Against a symmetric state only one of the three terms of `doubletMap` has to be computed. -/
private theorem spinInner_doubletMap (Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) {Φ : SF}
    (hΦ : Φ ∈ jointSymmetric) :
    spinInner (doubletMap Y) Φ = 3 * ∑ f, ∑ s, conj (doubletTerm Y f s) * Φ f s := by
  have h : ∀ π : Equiv.Perm (Fin 3),
      ∑ f, ∑ s, conj (doubletTerm Y (f ∘ π) (s ∘ π)) * Φ f s
        = ∑ f, ∑ s, conj (doubletTerm Y f s) * Φ f s := by
    intro π
    have hc : ∀ {β : Type} (w : Fin 3 → β),
        (π.symm.arrowCongr (Equiv.refl β)) w = w ∘ π := fun _ => rfl
    rw [← (π.symm.arrowCongr (Equiv.refl (Fin 3))).sum_comp
      fun f => ∑ s, conj (doubletTerm Y f s) * Φ f s]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [← (π.symm.arrowCongr (Equiv.refl (Fin 2))).sum_comp
      fun s => conj (doubletTerm Y ((π.symm.arrowCongr (Equiv.refl (Fin 3))) f) s)
        * Φ ((π.symm.arrowCongr (Equiv.refl (Fin 3))) f) s]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hc, hc, hΦ π f s]
  have hsplit : ∀ f s, doubletMap Y f s = doubletTerm Y (f ∘ (1 : Equiv.Perm (Fin 3)))
        (s ∘ (1 : Equiv.Perm (Fin 3)))
      + doubletTerm Y (f ∘ finRotate 3) (s ∘ finRotate 3)
      + doubletTerm Y (f ∘ (finRotate 3 * finRotate 3 : Equiv.Perm (Fin 3)))
        (s ∘ (finRotate 3 * finRotate 3 : Equiv.Perm (Fin 3))) := fun _ _ => rfl
  simp only [spinInner, hsplit, map_add, add_mul, Finset.sum_add_distrib]
  rw [h, h, h]
  ring

/-- The spins of `doubletTerm` with spin up: the third quark is up and the first two form a spin
singlet. -/
private theorem sum_conj_doubletTerm (Y : Matrix (Fin 3) (Fin 3) ℂ) (Φ : (Fin 3 → Fin 2) → ℂ)
    (f : Fin 3 → Fin 3) :
    ∑ s, conj (doubletTerm (Pi.single 0 Y) f s) * Φ s
      = conj (octetTensor Y f) * (Φ ![0, 1, 0] - Φ ![1, 0, 0]) := by
  rw [sum_fin_three_words]
  have h : ∀ x y z : Fin 2, doubletTerm (Pi.single 0 Y) f ![x, y, z]
      = leviCivita ![x, y] * octetTensor ((Pi.single 0 Y : Fin 2 → _) z) f :=
    fun _ _ _ => rfl
  simp [h, Fin.sum_univ_two, leviCivita_two, sub_eq_add_neg]
  ring

private theorem doubletMap_single_values (Y : Matrix (Fin 3) (Fin 3) ℂ) (a b c : Fin 3) :
    doubletMap (Pi.single 0 Y) ![a, b, c] ![0, 1, 0]
        = octetTensor Y ![a, b, c] - octetTensor Y ![b, c, a]
      ∧ doubletMap (Pi.single 0 Y) ![a, b, c] ![1, 0, 0]
        = octetTensor Y ![c, a, b] - octetTensor Y ![a, b, c] := by
  constructor <;> rw [doubletMap_vec] <;> simp [leviCivita_two, sub_eq_add_neg, add_comm]

/-- The entries of an octet tensor. -/
private theorem octetTensor_entries (Y : Matrix (Fin 3) (Fin 3) ℂ) (c : Fin 3) :
    (octetTensor Y ![0, 0, c] = 0 ∧ octetTensor Y ![1, 1, c] = 0
      ∧ octetTensor Y ![2, 2, c] = 0)
    ∧ (octetTensor Y ![0, 1, c] = Y c 2 ∧ octetTensor Y ![1, 0, c] = -Y c 2)
    ∧ (octetTensor Y ![1, 2, c] = Y c 0 ∧ octetTensor Y ![2, 1, c] = -Y c 0)
    ∧ (octetTensor Y ![2, 0, c] = Y c 1 ∧ octetTensor Y ![0, 2, c] = -Y c 1) := by
  simp only [octetTensor_vec, Fin.sum_univ_three, leviCivita_three]
  norm_num

/-- The two sums of flavour entries for the norm and the mean value. -/
private theorem flavour_sums {Y : Matrix (Fin 3) (Fin 3) ℂ} (hY : trace Y = 0)
    (μ : Fin 3 → ℝ) :
    (∑ a, ∑ b, ∑ c, conj (octetTensor Y ![a, b, c]) * octetTensor Y ![a, b, c]
        = 2 * trace (Yᴴ * Y))
      ∧ ∑ a, ∑ b, ∑ c, conj (octetTensor Y ![a, b, c])
          * (((μ a - μ b + μ c : ℝ) : ℂ)
              * (octetTensor Y ![a, b, c] - octetTensor Y ![b, c, a])
            + ((-μ a + μ b + μ c : ℝ) : ℂ)
              * (octetTensor Y ![a, b, c] - octetTensor Y ![c, a, b]))
        = 2 * (5 * trace (Yᴴ * diagonal (fun x => (μ x : ℂ)) * Y)
          + trace (Yᴴ * Y * diagonal fun x => (μ x : ℂ))
          - (∑ x, (μ x : ℂ)) * trace (Yᴴ * Y)) := by
  have h22 : Y 2 2 = -Y 0 0 - Y 1 1 := by
    rw [trace_fin_three] at hY
    linear_combination hY
  have htr : ∀ M : Matrix (Fin 3) (Fin 3) ℂ, trace (Yᴴ * M) = ∑ i, ∑ j, conj (Y j i) * M j i :=
    fun M => by
      simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Complex.star_def]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, htr, htr, htr]
  simp only [diagonal_mul, mul_diagonal, Fin.sum_univ_three,
    (octetTensor_entries Y _).1.1, (octetTensor_entries Y _).1.2.1,
    (octetTensor_entries Y _).1.2.2, (octetTensor_entries Y _).2.1.1,
    (octetTensor_entries Y _).2.1.2, (octetTensor_entries Y _).2.2.1.1,
    (octetTensor_entries Y _).2.2.1.2, (octetTensor_entries Y _).2.2.2.1,
    (octetTensor_entries Y _).2.2.2.2, h22, map_neg, map_sub, map_zero]
  push_cast
  constructor <;> ring

/-- **The norm of an octet state with spin up**, and **the mean value of `∑ μ σ_z`**, for any
traceless flavour matrix `Y`. -/
theorem spinInner_doubletMap_single {Y : Matrix (Fin 3) (Fin 3) ℂ} (hY : trace Y = 0)
    (μ : Fin 3 → ℝ) :
    spinInner (doubletMap (Pi.single 0 Y)) (doubletMap (Pi.single 0 Y))
        = 18 * trace (Yᴴ * Y)
      ∧ spinInner (doubletMap (Pi.single 0 Y)) (momentOp μ (doubletMap (Pi.single 0 Y)))
        = 6 * (5 * trace (Yᴴ * diagonal (fun x => (μ x : ℂ)) * Y)
          + trace (Yᴴ * Y * diagonal fun x => (μ x : ℂ))
          - (∑ x, (μ x : ℂ)) * trace (Yᴴ * Y)) := by
  have hmem := doubletMap_mem (Pi.single 0 Y)
  have hsums := flavour_sums hY μ
  have hcyc : ∀ a b c, octetTensor Y ![a, b, c] + octetTensor Y ![b, c, a]
      + octetTensor Y ![c, a, b] = 0 := fun a b c => by
    rw [octetTensor_cyclic, hY, mul_zero]
  constructor
  · rw [spinInner_doubletMap _ hmem,
      Finset.sum_congr rfl fun f _ => sum_conj_doubletTerm Y _ f, sum_fin_three_words]
    have h : ∀ a b c, conj (octetTensor Y ![a, b, c])
          * (doubletMap (Pi.single 0 Y) ![a, b, c] ![0, 1, 0]
            - doubletMap (Pi.single 0 Y) ![a, b, c] ![1, 0, 0])
        = 3 * (conj (octetTensor Y ![a, b, c]) * octetTensor Y ![a, b, c]) := by
      intro a b c
      rw [(doubletMap_single_values Y a b c).1, (doubletMap_single_values Y a b c).2]
      linear_combination (-conj (octetTensor Y ![a, b, c])) * hcyc a b c
    simp only [h, ← Finset.mul_sum]
    rw [hsums.1]
    ring
  · rw [spinInner_doubletMap _ (momentOp_mem μ hmem),
      Finset.sum_congr rfl fun f _ => sum_conj_doubletTerm Y _ f, sum_fin_three_words]
    have h : ∀ a b c : Fin 3, momentOp μ (doubletMap (Pi.single 0 Y)) ![a, b, c] ![0, 1, 0]
          - momentOp μ (doubletMap (Pi.single 0 Y)) ![a, b, c] ![1, 0, 0]
        = ((μ a - μ b + μ c : ℝ) : ℂ)
              * (octetTensor Y ![a, b, c] - octetTensor Y ![b, c, a])
            + ((-μ a + μ b + μ c : ℝ) : ℂ)
              * (octetTensor Y ![a, b, c] - octetTensor Y ![c, a, b]) := by
      intro a b c
      simp only [momentOp, (doubletMap_single_values Y a b c).1,
        (doubletMap_single_values Y a b c).2, Fin.sum_univ_three, spinZ, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]
      push_cast
      ring
    simp only [h]
    rw [hsums.2]
    ring

/-- **The mean magnetic moment of an octet state** with the real flavour matrix `Y`, written with
the sums over the rows and columns of `|Y|²`. -/
theorem expectation_doubletMap_single {Y : Matrix (Fin 3) (Fin 3) ℂ} (hY : trace Y = 0)
    (μ : Fin 3 → ℝ) :
    expectation μ (doubletMap (Pi.single 0 Y))
      = (5 * ∑ i, ∑ j, μ i * normSq (Y i j) + ∑ i, ∑ j, μ j * normSq (Y i j)
          - (∑ x, μ x) * ∑ i, ∑ j, normSq (Y i j)) / (3 * ∑ i, ∑ j, normSq (Y i j)) := by
  have h1 : trace (Yᴴ * Y) = ((∑ i, ∑ j, normSq (Y i j) : ℝ) : ℂ) := by
    simp only [trace, diag, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
      normSq_eq_conj_mul_self, ofReal_sum]
    exact Finset.sum_comm
  have h2 : trace (Yᴴ * diagonal (fun x => (μ x : ℂ)) * Y)
      = ((∑ i, ∑ j, μ i * normSq (Y i j) : ℝ) : ℂ) := by
    simp only [Matrix.mul_assoc, trace, diag, Matrix.mul_apply (M := Yᴴ), diagonal_mul,
      conjTranspose_apply, Complex.star_def, ofReal_sum, ofReal_mul, normSq_eq_conj_mul_self]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  have h3 : trace (Yᴴ * Y * diagonal fun x => (μ x : ℂ))
      = ((∑ i, ∑ j, μ j * normSq (Y i j) : ℝ) : ℂ) := by
    simp only [trace, diag, mul_diagonal]
    simp only [Matrix.mul_apply, conjTranspose_apply, Complex.star_def, ofReal_sum, ofReal_mul,
      normSq_eq_conj_mul_self, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  obtain ⟨hn, hm⟩ := spinInner_doubletMap_single hY μ
  rw [expectation, hn, hm, h1, h2, h3, ← ofReal_sum]
  simp only [← ofReal_mul, ← ofReal_add, ← ofReal_sub, ← ofReal_ofNat, ofReal_re]
  rw [show (18 : ℝ) = 6 * 3 by norm_num, mul_assoc, mul_div_mul_left _ _ (by norm_num)]

/-- The norm of an octet state is `18 tr(B†B)`: for the proton it is `18`, so the normalized
proton state is `spinUpBaryon .proton / √18`. -/
theorem spinInner_spinUpBaryon_self (B : OctetBaryon) :
    spinInner (spinUpBaryon B) (spinUpBaryon B)
      = 18 * trace ((octetMatrix B)ᴴ * octetMatrix B) :=
  (spinInner_doubletMap_single (trace_octetMatrix B) 0).1

/-! ### The octet moments -/

private theorem expectation_spinUpBaryon (B : OctetBaryon) (μ : Fin 3 → ℝ) :
    expectation μ (spinUpBaryon B)
      = (5 * ∑ i, ∑ j, μ i * normSq (octetMatrix B i j)
          + ∑ i, ∑ j, μ j * normSq (octetMatrix B i j)
          - (∑ x, μ x) * ∑ i, ∑ j, normSq (octetMatrix B i j))
        / (3 * ∑ i, ∑ j, normSq (octetMatrix B i j)) :=
  expectation_doubletMap_single (trace_octetMatrix B) μ

/-- **The moment of the proton** is `(4 μ_u - μ_d)/3`. -/
theorem expectation_proton (μ : Fin 3 → ℝ) :
    expectation μ (spinUpBaryon .proton) = (4 * μ 0 - μ 1) / 3 := by
  rw [expectation_spinUpBaryon]
  simp [octetMatrix, Fin.sum_univ_three, single_apply, Finset.filter_eq]
  ring

/-- **The moment of the neutron** is `(4 μ_d - μ_u)/3`. -/
theorem expectation_neutron (μ : Fin 3 → ℝ) :
    expectation μ (spinUpBaryon .neutron) = (4 * μ 1 - μ 0) / 3 := by
  rw [expectation_spinUpBaryon]
  simp [octetMatrix, Fin.sum_univ_three, single_apply, Finset.filter_eq]
  ring

theorem expectation_sigmaPlus (μ : Fin 3 → ℝ) :
    expectation μ (spinUpBaryon .sigmaPlus) = (4 * μ 0 - μ 2) / 3 := by
  rw [expectation_spinUpBaryon]
  simp [octetMatrix, Fin.sum_univ_three, single_apply, Finset.filter_eq]
  ring

theorem expectation_sigmaMinus (μ : Fin 3 → ℝ) :
    expectation μ (spinUpBaryon .sigmaMinus) = (4 * μ 1 - μ 2) / 3 := by
  rw [expectation_spinUpBaryon]
  simp [octetMatrix, Fin.sum_univ_three, single_apply, Finset.filter_eq]
  ring

theorem expectation_sigmaZero (μ : Fin 3 → ℝ) :
    expectation μ (spinUpBaryon .sigmaZero) = (2 * μ 0 + 2 * μ 1 - μ 2) / 3 := by
  rw [expectation_spinUpBaryon]
  simp [octetMatrix, Fin.sum_univ_three, diagonal_apply]
  ring

/-- **The moment of the `Λ`** is that of the strange quark. -/
theorem expectation_lambda (μ : Fin 3 → ℝ) :
    expectation μ (spinUpBaryon .lambda) = μ 2 := by
  rw [expectation_spinUpBaryon]
  simp [octetMatrix, Fin.sum_univ_three, diagonal_apply]
  ring

theorem expectation_xiZero (μ : Fin 3 → ℝ) :
    expectation μ (spinUpBaryon .xiZero) = (4 * μ 2 - μ 0) / 3 := by
  rw [expectation_spinUpBaryon]
  simp [octetMatrix, Fin.sum_univ_three, single_apply, Finset.filter_eq]
  ring

theorem expectation_xiMinus (μ : Fin 3 → ℝ) :
    expectation μ (spinUpBaryon .xiMinus) = (4 * μ 2 - μ 1) / 3 := by
  rw [expectation_spinUpBaryon]
  simp [octetMatrix, Fin.sum_univ_three, single_apply, Finset.filter_eq]
  ring

/-- **`μ_p/μ_n = -3/2`** if the quark moments are proportional to the quark charges, as for quarks
of equal mass with the same gyromagnetic factor. The measured ratio is about `-1.46`. -/
theorem proton_div_neutron {κ : ℝ} (hκ : κ ≠ 0) :
    expectation (fun x => κ * quarkCharge x) (spinUpBaryon .proton)
      / expectation (fun x => κ * quarkCharge x) (spinUpBaryon .neutron) = -(3 / 2) := by
  rw [expectation_proton, expectation_neutron]
  simp only [quarkCharge, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp
  norm_num

/-! ### The `Δ⁺⁺` -/

/-- The state `u↑u↑u↑` of the `Δ⁺⁺` with spin `3/2`. -/
def deltaPlusPlus : SF := fun f s => if f = 0 ∧ s = 0 then 1 else 0

theorem deltaPlusPlus_mem : deltaPlusPlus ∈ doublySymmetric := by
  have h : ∀ {n : ℕ} [NeZero n] (w : Fin 3 → Fin n) (π : Equiv.Perm (Fin 3)),
      w ∘ π = 0 ↔ w = 0 := by
    intro n _ w π
    refine ⟨fun h => funext fun i => ?_, fun h => by rw [h]; rfl⟩
    simpa using congrFun h (π.symm i)
  exact ⟨fun π f s => by simp only [deltaPlusPlus, h], fun π f s => by
    simp only [deltaPlusPlus, h]⟩

/-- **The moment of the `Δ⁺⁺`** is `3 μ_u`. -/
theorem expectation_delta (μ : Fin 3 → ℝ) : expectation μ deltaPlusPlus = 3 * μ 0 := by
  have h : ∀ Φ : SF, spinInner deltaPlusPlus Φ = Φ 0 0 := by
    intro Φ
    rw [spinInner, Finset.sum_eq_single 0, Finset.sum_eq_single 0]
    · simp [deltaPlusPlus]
    · intro s _ hs
      simp [deltaPlusPlus, hs]
    · simp
    · intro f _ hf
      simp [deltaPlusPlus, hf]
    · simp
  rw [expectation, h, h]
  simp [momentOp, deltaPlusPlus, spinZ]

/-! ### The axial coupling -/

/-- Twice the third component of isospin. -/
def isospinSign : Fin 3 → ℝ := ![1, -1, 0]

theorem isospinSign_eq (x : Fin 3) : isospinSign x = 2 * isospin x := by
  fin_cases x <;> norm_num [isospinSign, isospin]

/-- The vector charge `∑_i τ₃(i)` is `1` in the proton. -/
theorem vectorCharge_proton (f : Fin 3 → Fin 3) (s : Fin 3 → Fin 2) :
    ((∑ i, isospinSign (f i) : ℝ) : ℂ) * spinUpBaryon .proton f s = spinUpBaryon .proton f s := by
  rcases eq_or_ne (spinUpBaryon .proton f s) 0 with h0 | h0
  · rw [h0, mul_zero]
  have hcontent : letterCount f = octetContent .proton := by
    have key : ∀ π : Equiv.Perm (Fin 3),
        doubletTerm (Pi.single 0 (octetMatrix .proton)) (f ∘ π) (s ∘ π) ≠ 0 →
          letterCount f = octetContent .proton := by
      intro π h
      rw [← letterCount_comp_perm f π]
      refine octetTensor_octetMatrix_apply_ne_zero _ fun h' => h ?_
      rw [doubletTerm]
      rcases Fin.exists_fin_two.1 ⟨(s ∘ π) 2, rfl⟩ with e | e
      · rw [e, Pi.single_eq_same, h', mul_zero]
      · rw [e, Pi.single_eq_of_ne one_ne_zero, map_zero, Pi.zero_apply, mul_zero]
    by_contra hne
    refine h0 ?_
    have hz : ∀ π : Equiv.Perm (Fin 3),
        doubletTerm (Pi.single 0 (octetMatrix .proton)) (f ∘ π) (s ∘ π) = 0 :=
      fun π => by_contra fun h => hne (key π h)
    have h1 := hz 1
    have h2 := hz (finRotate 3)
    have h3 := hz (finRotate 3 * finRotate 3)
    have hsplit : spinUpBaryon .proton f s
        = doubletTerm (Pi.single 0 (octetMatrix .proton)) (f ∘ (1 : Equiv.Perm (Fin 3)))
            (s ∘ (1 : Equiv.Perm (Fin 3)))
          + doubletTerm (Pi.single 0 (octetMatrix .proton)) (f ∘ finRotate 3) (s ∘ finRotate 3)
          + doubletTerm (Pi.single 0 (octetMatrix .proton))
              (f ∘ (finRotate 3 * finRotate 3 : Equiv.Perm (Fin 3)))
              (s ∘ (finRotate 3 * finRotate 3 : Equiv.Perm (Fin 3))) := rfl
    rw [hsplit, h1, h2, h3, add_zero, add_zero]
  have h : ∑ i, isospinSign (f i) = 1 := by
    rw [sum_comp_eq_sum_letterCount, hcontent, Fin.sum_univ_three]
    norm_num [octetContent, isospinSign]
  rw [h, ofReal_one, one_mul]

/-- **`G_A/G_V = 5/3`** for the nucleon: the mean value of `∑_i τ₃(i) σ_z(i)` in the proton with
spin up, divided by that of `∑_i τ₃(i)`, which is `1` (`vectorCharge_proton`). The measured value
of `G_A/G_V` in neutron decay is about `1.27`: the model is only approximate. -/
theorem axialCoupling_proton : expectation isospinSign (spinUpBaryon .proton) = 5 / 3 := by
  rw [expectation_proton]
  norm_num [isospinSign]

end PhysicsMath.ParticlePhysics.QuarkModel
