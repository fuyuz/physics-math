module

public import PhysicsMath.Mathematics.KatoRellich
public import PhysicsMath.Mathematics.RadialLaplacian
public import PhysicsMath.QuantumMechanics.Unbounded.Stone

/-!
# The Hamiltonian of the hydrogen atom

One particle of mass `m` in three dimensions, attracted to a fixed centre by the Coulomb potential:
`H = p²/2m - κ/‖x‖` with `p = -iħ∇`, so that `H = -(ħ²/2m) Δ - κ/‖x‖`. For a nucleus of charge
`Z e` and an electron, `κ = Z e²/(4π)` in Heaviside–Lorentz units. The nucleus is at rest; for a
moving nucleus `m` is the reduced mass and `x` the relative coordinate, and the motion of the centre
of mass is left out.

The state space `L²(ℝ³)` and this Hamiltonian are the description of the system, an input and not a
postulate. No physical assumption beyond the Schrödinger equation of `Unbounded/Postulates.lean`
is used.

The operator is defined on the domain of the kinetic energy. By the theorem of Kato and Rellich it
is self-adjoint there, so the time evolution exists for all times and is unique: the wave function
does not get lost in the singularity of the potential.

## Main definitions
- `HydrogenAtom`: `ħ`, the mass and the coupling `κ`
- `HydrogenAtom.kinetic`: `-(ħ²/2m) Δ`, the Hamiltonian of the free particle
- `HydrogenAtom.potential`: multiplication by `-κ/‖x‖`
- `HydrogenAtom.hamiltonian`: the observable `H`

## Main results
- `HydrogenAtom.kinetic_toLp`: on Schwartz functions the kinetic energy is `-(ħ²/2m) Δ`
- `HydrogenAtom.exists_norm_potential_le`: the potential has the relative bound `0`
- `HydrogenAtom.hamiltonian`: `H` is self-adjoint on `D(-Δ)`
- `HydrogenAtom.existsUnique_isUnboundedSchrodingerEvolution`: **existence and uniqueness of the
  time evolution**
- `HydrogenAtom.exists_schwartz_tendsto_hamiltonian`: the Schwartz functions are a core of `H`

## Not covered
The fine structure (relativity and spin; see `ParticlePhysics/DiracEquation/Hydrogen/` for the
solutions of Dirac's equation), the motion of the nucleus beyond the reduced mass, its finite size,
radiation and hence the finite lifetime of the excited states, the Lamb shift (for the small part
of it from the polarization of the vacuum see `ParticlePhysics/VacuumPolarization/`), atoms with
several electrons, and scattering states. It is not proved that `E₁/n²` are the only eigenvalues
(see `ExcitedStates.lean`), nor that the spectrum contains `[0, ∞)`.

## References
- T. Kato, *Fundamental properties of Hamiltonian operators of Schrödinger type*,
  Trans. Amer. Math. Soc. **70**, 195 (1951)
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* II, §X.2
-/

@[expose] public section

open MeasureTheory Filter SchwartzMap Laplacian
open scoped InnerProductSpace Topology

namespace PhysicsMath.QuantumMechanics.Hydrogen

open Mathematics Unbounded

/-- A particle in the Coulomb potential `-κ/‖x‖`. -/
structure HydrogenAtom where
  /-- The reduced Planck constant. -/
  hbar : ℝ
  /-- The mass of the particle (the reduced mass for a moving nucleus). -/
  mass : ℝ
  /-- The strength `κ` of the attraction, `Z e²/(4π)` for a nucleus of charge `Z e`. A negative
  value describes repulsion. -/
  coupling : ℝ
  /-- `ħ > 0`. -/
  hbar_pos : 0 < hbar
  /-- `m > 0`. -/
  mass_pos : 0 < mass

namespace HydrogenAtom

variable (o : HydrogenAtom)

/-- The factor `ħ²/2m` of the kinetic energy. -/
noncomputable def kineticCoeff : ℝ := o.hbar ^ 2 / (2 * o.mass)

theorem kineticCoeff_pos : 0 < o.kineticCoeff := by
  have := o.hbar_pos
  have := o.mass_pos
  unfold kineticCoeff
  positivity

/-- **The kinetic energy** `-(ħ²/2m) Δ`, the Hamiltonian of the free particle in three
dimensions. -/
noncomputable def kinetic : L²(ℝ³) →ₗ.[ℂ] L²(ℝ³) := negLaplacian o.kineticCoeff

/-- The free Hamiltonian is self-adjoint. -/
theorem isSelfAdjoint_kinetic : IsSelfAdjoint o.kinetic := isSelfAdjoint_negLaplacian _

/-- In Fourier space the free Hamiltonian is multiplication by `(ħ²/2m)(2π‖k‖)²`, the square of the
momentum `2πħk` divided by `2m`. -/
theorem fourier_kinetic_ae (ψ : o.kinetic.domain) :
    fourierUnitary (o.kinetic ψ) =ᵐ[volume] fun k =>
      ((o.hbar ^ 2 * (2 * Real.pi * ‖k‖) ^ 2 / (2 * o.mass) : ℝ) : ℂ)
        * fourierUnitary (ψ : L²(ℝ³)) k := by
  filter_upwards [fourier_negLaplacian_ae o.kineticCoeff ψ] with k hk
  refine hk.trans ?_
  unfold laplacianSymbol kineticCoeff
  rw [div_mul_eq_mul_div]

/-- **On Schwartz functions** the kinetic energy is `-(ħ²/2m) Δ`. -/
theorem kinetic_toLp (f : 𝓢(ℝ³, ℂ)) :
    ∃ h : f.toLp 2 volume ∈ o.kinetic.domain,
      o.kinetic ⟨f.toLp 2 volume, h⟩ = ((-o.kineticCoeff : ℂ) • Δ f).toLp 2 volume :=
  negLaplacian_toLp _ f

/-- The potential energy `-κ/‖x‖`. -/
noncomputable def coulombPotential (x : ℝ³) : ℝ := -o.coupling * ‖x‖⁻¹

theorem measurable_coulombPotential : Measurable o.coulombPotential :=
  measurable_const.mul measurable_norm.inv

/-- **The potential energy**: multiplication by `-κ/‖x‖` with its maximal domain. -/
noncomputable def potential : L²(ℝ³) →ₗ.[ℂ] L²(ℝ³) :=
  multiplicationPMap o.measurable_coulombPotential

theorem isSelfAdjoint_potential : IsSelfAdjoint o.potential :=
  isSelfAdjoint_multiplicationPMap _

/-- The domain of the potential energy: `ψ/‖x‖`, times the coupling, is square integrable. -/
theorem mem_domain_potential_iff (ψ : L²(ℝ³)) :
    ψ ∈ o.potential.domain ↔ MemLp (fun x => (o.coulombPotential x : ℂ) * ψ x) 2 :=
  mem_domain_multiplicationPMap_iff o.measurable_coulombPotential ψ

/-- `(V ψ)(x) = -κ/‖x‖ ψ(x)` almost everywhere. -/
theorem potential_ae (ψ : o.potential.domain) :
    o.potential ψ =ᵐ[volume] fun x => (o.coulombPotential x : ℂ) * (ψ : L²(ℝ³)) x :=
  multiplicationPMap_ae o.measurable_coulombPotential ψ

/-- Every `ψ` in the domain of the kinetic energy is in the domain of the potential, and for every
`a > 0` there is `b` with `‖V ψ‖ ≤ a ‖H₀ ψ‖ + b ‖ψ‖`: **the Coulomb potential is small compared
with the kinetic energy**. -/
theorem exists_norm_potential_le {a : ℝ} (ha : 0 < a) :
    ∃ b, ∀ ψ : o.kinetic.domain, ∃ h : (ψ : L²(ℝ³)) ∈ o.potential.domain,
      ‖o.potential ⟨ψ, h⟩‖ ≤ a * ‖o.kinetic ψ‖ + b * ‖(ψ : L²(ℝ³))‖ := by
  set K := |o.coupling| + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨b, hb⟩ := exists_norm_inv_norm_mul_le (E := ℝ³) finrank_euclideanSpace_fin
    o.kineticCoeff_pos (div_pos ha hK0)
  refine ⟨K * max b 0, fun ψ => ?_⟩
  obtain ⟨hm, hle⟩ := hb ψ
  have hae : (fun x => (o.coulombPotential x : ℂ) * (ψ : L²(ℝ³)) x)
      = fun x => (-o.coupling : ℂ) * (((‖x‖⁻¹ : ℝ) : ℂ) * (ψ : L²(ℝ³)) x) := by
    funext x
    rw [coulombPotential]
    push_cast
    ring
  have hmem : (ψ : L²(ℝ³)) ∈ o.potential.domain := by
    rw [mem_domain_potential_iff, hae]
    exact hm.const_mul _
  have hval : o.potential ⟨ψ, hmem⟩ = (-o.coupling : ℂ) • hm.toLp _ := by
    refine Lp.ext ?_
    filter_upwards [o.potential_ae ⟨ψ, hmem⟩, Lp.coeFn_smul (-o.coupling : ℂ) (hm.toLp _),
      hm.coeFn_toLp] with x h1 h2 h3
    refine h1.trans ?_
    rw [h2, Pi.smul_apply, h3, smul_eq_mul]
    exact congrFun hae x
  refine ⟨hmem, ?_⟩
  have hn : ‖(-o.coupling : ℂ)‖ ≤ K := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, hK]
    exact le_add_of_nonneg_right zero_le_one
  rw [hval, norm_smul]
  have hle' : ‖hm.toLp _‖ ≤ a / K * ‖o.kinetic ψ‖ + max b 0 * ‖(ψ : L²(ℝ³))‖ :=
    hle.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  refine (mul_le_mul hn hle' (norm_nonneg _) hK0.le).trans_eq ?_
  field_simp

/-- The domain of the kinetic energy lies in the domain of the potential. -/
theorem domain_kinetic_le : o.kinetic.domain ≤ o.potential.domain := by
  intro ψ hψ
  obtain ⟨b, hb⟩ := o.exists_norm_potential_le one_pos
  exact (hb ⟨ψ, hψ⟩).1

/-- The sum `-(ħ²/2m) Δ - κ/‖x‖` is self-adjoint, by the theorem of Kato and Rellich. -/
theorem isSelfAdjoint_kinetic_add_potential : IsSelfAdjoint (o.kinetic + o.potential) := by
  obtain ⟨b, hb⟩ := o.exists_norm_potential_le (a := 1 / 2) (by norm_num)
  refine isSelfAdjoint_add_of_relativelyBounded o.isSelfAdjoint_kinetic
    (isFormalAdjoint_of_isSelfAdjoint o.isSelfAdjoint_potential) o.domain_kinetic_le
    (a := 1 / 2) (b := b) (by norm_num) fun ψ => ?_
  exact (hb ψ).2

/-- **The Hamiltonian of the hydrogen atom** `H = -(ħ²/2m) Δ - κ/‖x‖`, a self-adjoint operator on
the domain of the kinetic energy. -/
noncomputable def hamiltonian : UnboundedObservable L²(ℝ³) :=
  ⟨o.kinetic + o.potential, o.isSelfAdjoint_kinetic_add_potential⟩

/-- The domain of `H` is the domain of the kinetic energy. -/
theorem domain_hamiltonian : o.hamiltonian.1.domain = o.kinetic.domain :=
  inf_eq_left.mpr o.domain_kinetic_le

theorem mem_domain_hamiltonian_iff (ψ : L²(ℝ³)) :
    ψ ∈ o.hamiltonian.1.domain ↔ ψ ∈ o.kinetic.domain := by
  rw [domain_hamiltonian]

/-- `H ψ = H₀ ψ + V ψ`. -/
theorem hamiltonian_apply (ψ : o.hamiltonian.1.domain) :
    o.hamiltonian.1 ψ
      = o.kinetic ⟨ψ, ψ.2.1⟩ + o.potential ⟨ψ, ψ.2.2⟩ := rfl

/-- `(H ψ)(x) = (H₀ ψ)(x) - κ/‖x‖ ψ(x)` almost everywhere. -/
theorem hamiltonian_apply_ae (ψ : o.hamiltonian.1.domain) :
    o.hamiltonian.1 ψ =ᵐ[volume] fun x =>
      o.kinetic ⟨ψ, ψ.2.1⟩ x + (o.coulombPotential x : ℂ) * (ψ : L²(ℝ³)) x := by
  filter_upwards [Lp.coeFn_add (o.kinetic ⟨ψ, ψ.2.1⟩) (o.potential ⟨ψ, ψ.2.2⟩),
    o.potential_ae ⟨ψ, ψ.2.2⟩] with x h1 h2
  rw [Pi.add_apply, h2] at h1
  exact h1

/-- **The time evolution**: for every `ψ₀` in the domain there is exactly one solution of the
Schrödinger equation `iħ dψ/dt = H ψ` with `ψ 0 = ψ₀`, defined for all times. -/
theorem existsUnique_isUnboundedSchrodingerEvolution {ψ₀ : L²(ℝ³)}
    (h0 : ψ₀ ∈ o.kinetic.domain) :
    ∃! ψ : ℝ → L²(ℝ³), IsUnboundedSchrodingerEvolution o.hbar o.hamiltonian ψ ∧ ψ 0 = ψ₀ := by
  obtain ⟨ψ, h, h0'⟩ := exists_isUnboundedSchrodingerEvolution o.hamiltonian o.hbar_pos
    ((o.mem_domain_hamiltonian_iff ψ₀).mpr h0)
  exact ⟨ψ, ⟨h, h0'⟩, fun φ hφ => hφ.1.unique h (t₀ := 0) (hφ.2.trans h0'.symm)⟩

/-- **The Schwartz functions are a core** of the kinetic energy, of the potential and of `H`: every
`ψ` of the domain is a limit of Schwartz functions `f n` such that `H₀ (f n)` and `V (f n)` converge
to `H₀ ψ` and `V ψ`. -/
theorem exists_schwartz_tendsto_hamiltonian (ψ : o.kinetic.domain) :
    ∃ (f : ℕ → 𝓢(ℝ³, ℂ)) (h : ∀ n, (f n).toLp 2 volume ∈ o.kinetic.domain),
      Tendsto (fun n => (f n).toLp 2 volume) atTop (𝓝 (ψ : L²(ℝ³))) ∧
      Tendsto (fun n => o.kinetic ⟨_, h n⟩) atTop (𝓝 (o.kinetic ψ)) ∧
      Tendsto (fun n => o.potential ⟨_, o.domain_kinetic_le (h n)⟩) atTop
        (𝓝 (o.potential ⟨ψ, o.domain_kinetic_le ψ.2⟩)) := by
  obtain ⟨f, h1, h2⟩ := exists_schwartz_tendsto_negLaplacian o.kineticCoeff_pos.le ψ
  have hm := fun n => (o.kinetic_toLp (f n)).1
  have h2' : Tendsto (fun n => o.kinetic ⟨_, hm n⟩) atTop (𝓝 (o.kinetic ψ)) :=
    h2.congr fun n => (o.kinetic_toLp (f n)).2.symm
  refine ⟨f, hm, h1, h2', tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  obtain ⟨b, hb⟩ := o.exists_norm_potential_le one_pos
  have h0 : Tendsto (fun n => 1 * ‖o.kinetic ⟨_, hm n⟩ - o.kinetic ψ‖
      + b * ‖(f n).toLp 2 volume - (ψ : L²(ℝ³))‖) atTop (𝓝 (1 * 0 + b * 0)) :=
    ((tendsto_iff_norm_sub_tendsto_zero.mp h2').const_mul 1).add
      ((tendsto_iff_norm_sub_tendsto_zero.mp h1).const_mul b)
  rw [mul_zero, mul_zero, add_zero] at h0
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h0
  obtain ⟨_, hle⟩ := hb (⟨_, hm n⟩ - ψ)
  rw [← LinearPMap.map_sub, ← LinearPMap.map_sub]
  exact hle

end HydrogenAtom

end PhysicsMath.QuantumMechanics.Hydrogen
