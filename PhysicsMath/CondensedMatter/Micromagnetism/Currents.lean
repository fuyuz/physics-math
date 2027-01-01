module

public import PhysicsMath.CondensedMatter.Micromagnetism.Thiele

/-!
# Textures driven by a current

A spin-polarized current adds the torques of Zhang and Li to Gilbert's equation,
`-(w · ∇)m + β m × (w · ∇)m`, where the velocity `w` is proportional to the current density. If
the non-adiabaticity `β` equals the damping `α`, then for every static texture `m₀` the rigid motion
with the velocity `w`, `m(x, t) = m₀(x - w t)`, is a solution. That it is the only one with this
initial state is not proved.

## Physical assumptions
The torques of the current are inputs that describe the model. The effective field has to commute
with translations, as it does in a homogeneous magnet without an applied field that depends on the
position.

Not covered: the motion for `β ≠ α`, the derivation of the torques from the conduction electrons,
and the spin torque of Slonczewski and Berger through a layered structure (see `AxialField.lean`
for its effect on a single magnetic moment).

## Main definitions
- `convectiveDeriv w m x`, `currentTorque β w m x`

## Main results
- `isTextureSolution_current`
- `isTextureSolution_current_textureField`

## References
- S. Zhang, Z. Li, *Roles of Nonequilibrium Conduction Electrons on the Magnetization Dynamics of
  Ferromagnets*, Phys. Rev. Lett. **93**, 127204 (2004)
- J. C. Slonczewski, *Current-driven excitation of magnetic multilayers*, J. Magn. Magn. Mater.
  **159**, L1 (1996); L. Berger, *Emission of spin waves by a magnetic multilayer traversed by a
  current*, Phys. Rev. B **54**, 9353 (1996)
-/

@[expose] public section

open Matrix PhysicsMath.Mathematics

namespace PhysicsMath.CondensedMatter.Micromagnetism

/-- The derivative `(w · ∇)m`. -/
noncomputable def convectiveDeriv (w : Fin 2 → ℝ) (m : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  w 0 • partialDeriv 0 m x + w 1 • partialDeriv 1 m x

/-- The torques `-(w · ∇)m + β m × (w · ∇)m` of a current. -/
noncomputable def currentTorque (β : ℝ) (w : Fin 2 → ℝ) (m : (Fin 2 → ℝ) → Fin 3 → ℝ)
    (x : Fin 2 → ℝ) : Fin 3 → ℝ :=
  -convectiveDeriv w m x + β • (m x ⨯₃ convectiveDeriv w m x)

variable {m₀ : (Fin 2 → ℝ) → Fin 3 → ℝ} {γ α A D M : ℝ} {w : Fin 2 → ℝ}

/-- **For `β = α` a static texture that is carried along with the current is a solution.** The
effective field `B` has to commute with translations, and `m₀` has to be static without the
current. -/
theorem isTextureSolution_current
    {B : ((Fin 2 → ℝ) → Fin 3 → ℝ) → (Fin 2 → ℝ) → Fin 3 → ℝ} (hm : Differentiable ℝ m₀)
    (hB : ∀ c x, B (fun y => m₀ (y - c)) x = B m₀ (x - c)) (hs : ∀ x, m₀ x ⨯₃ B m₀ x = 0) :
    IsTextureSolution γ α B (currentTorque α w) fun t x => m₀ (x - t • w) := by
  intro t x
  refine ⟨_, hasDerivAt_rigid (hm _), ?_⟩
  have hd : ∀ i : Fin 2, partialDeriv i (fun y => m₀ (y - t • w)) x
      = partialDeriv i m₀ (x - t • w) := fun i => by
    rw [partialDeriv, fderiv_comp_sub, partialDeriv]
  have hc : convectiveDeriv w (fun y => m₀ (y - t • w)) x = convectiveDeriv w m₀ (x - t • w) := by
    simp only [convectiveDeriv, hd]
  rw [GilbertAt, currentTorque, hc, hB, hs, smul_zero, zero_add, convectiveDeriv, map_neg,
    smul_neg]
  abel

/-- The case of exchange, interaction of Dzyaloshinskii and Moriya and a potential. -/
theorem isTextureSolution_current_textureField {V : (Fin 3 → ℝ) → ℝ} (hm : Differentiable ℝ m₀)
    (hs : ∀ x, m₀ x ⨯₃ textureField A D M V 0 m₀ x = 0) :
    IsTextureSolution γ α (textureField A D M V 0) (currentTorque α w)
      fun t x => m₀ (x - t • w) := by
  refine isTextureSolution_current hm (fun c x => ?_) hs
  have hd : ∀ (f : (Fin 2 → ℝ) → Fin 3 → ℝ) (i : Fin 2),
      partialDeriv i (fun y => f (y - c)) = fun x => partialDeriv i f (x - c) := fun f i => by
    funext x
    rw [partialDeriv, fderiv_comp_sub, partialDeriv]
  simp only [textureField, planarCurl, hd, Pi.zero_apply]

end PhysicsMath.CondensedMatter.Micromagnetism
