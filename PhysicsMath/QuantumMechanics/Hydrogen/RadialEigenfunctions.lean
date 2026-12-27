module

public import PhysicsMath.QuantumMechanics.Hydrogen.Hamiltonian

/-!
# Eigenfunctions of the form `P(x) g(‖x‖)`

For a solid harmonic `P` of degree `l` the eigenvalue equation `H (P g) = E P g` reduces to the
radial equation `-(ħ²/2m) (g'' + (2l + 2)/r g') - κ/r g = E g`. No spherical coordinates are
needed, and `P g` is shown to be in the domain of `H` although it need not be differentiable at
the origin. The assumptions are those of `Hamiltonian.lean`.

## Main results
- `HydrogenAtom.hamiltonian_radial`: a decaying solution of the radial equation gives an
  eigenfunction

## References
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics* II, §X.2
-/

@[expose] public section

open MeasureTheory
open scoped InnerProductSpace

namespace PhysicsMath.QuantumMechanics.Hydrogen

open Mathematics Unbounded

namespace HydrogenAtom

variable (o : HydrogenAtom)

/-- **The radial equation**: if `g` decays exponentially together with `g'` and `g''` and solves
`-(ħ²/2m) (g'' + (2l + 2)/r g') - κ/r g = E g` for `r > 0`, then `P(x) g(‖x‖)` is in the domain of
`H` and `H (P g) = E P g`. -/
theorem hamiltonian_radial {p : MvPolynomial (Fin 3) ℂ} {l : ℕ} (hp : IsSolidHarmonic l p)
    {g g₁ g₂ : ℝ → ℝ} {C γ : ℝ} (hg : IsDecayingProfile g g₁ g₂ C γ) {E : ℝ}
    (hode : ∀ r, 0 < r →
      -o.kineticCoeff * (g₂ r + (2 * l + 2) / r * g₁ r) - o.coupling / r * g r = E * g r) :
    ∃ h : (memLp_radialFun hp.isHomogeneous hg).toLp _ ∈ o.hamiltonian.1.domain,
      o.hamiltonian.1 ⟨_, h⟩ = (E : ℂ) • (memLp_radialFun hp.isHomogeneous hg).toLp _ := by
  obtain ⟨hmem, hval⟩ := mem_domain_negLaplacian_radial o.kineticCoeff_pos.le hp hg
  have hdom := (o.mem_domain_hamiltonian_iff
    ((memLp_radialFun hp.isHomogeneous hg).toLp _)).mpr hmem
  refine ⟨hdom, Lp.ext ?_⟩
  set F := (memLp_radialFun hp.isHomogeneous hg).toLp (radialFun p g) with hF
  have hkin : o.kinetic ⟨F, hmem⟩ = (-o.kineticCoeff : ℂ)
      • (memLp_radialLaplacian hp.isHomogeneous hg).toLp _ := hval
  filter_upwards [o.hamiltonian_apply_ae ⟨F, hdom⟩,
    Lp.coeFn_smul (-o.kineticCoeff : ℂ) ((memLp_radialLaplacian hp.isHomogeneous hg).toLp _),
    (memLp_radialLaplacian hp.isHomogeneous hg).coeFn_toLp,
    (memLp_radialFun hp.isHomogeneous hg).coeFn_toLp, Lp.coeFn_smul (E : ℂ) F,
    volume.ae_ne (0 : ℝ³)] with x h1 h2 h3 h4 h5 hx
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have h1' : o.hamiltonian.1 ⟨F, hdom⟩ x
      = o.kinetic ⟨F, hmem⟩ x + (o.coulombPotential x : ℂ) * F x := h1
  rw [h1', hkin, h2, h5, Pi.smul_apply, Pi.smul_apply, h3, h4]
  have e := hode ‖x‖ hr
  have e' : -o.kineticCoeff * (g₂ ‖x‖ + (2 * l + 2) / ‖x‖ * g₁ ‖x‖)
      + o.coulombPotential x * g ‖x‖ = E * g ‖x‖ := by
    rw [← e, coulombPotential]
    ring
  have e'' := congrArg (fun t : ℝ => (t : ℂ)) e'
  push_cast at e''
  rw [radialFun, radialLaplacian, smul_eq_mul, smul_eq_mul]
  push_cast
  linear_combination polyFun p x * e''

end HydrogenAtom

end PhysicsMath.QuantumMechanics.Hydrogen
