# physics-math

A formalization of physics in Lean 4, built from scratch on [Mathlib](https://github.com/leanprover-community/mathlib4). It does not use any other physics library.

## Getting started

Install [elan](https://github.com/leanprover/elan), which picks the right Lean version from `lean-toolchain`. Then:

```sh
lake exe cache get   # download the prebuilt Mathlib files (first time only)
lake build
```

With [mise](https://mise.jdx.dev), the same steps are `mise run setup` and `mise run build`. After adding or removing a file, run `mise run sync` to update the import list. The tasks run with a low priority and 4 threads; set `LEAN_NUM_THREADS` to use more or fewer.

`mise run check` has to pass before anything is merged into `main`. It builds the project, checks that every file is imported, checks with Lean's axiom tracking (the mechanism behind `#print axioms`) that nothing depends on `sorry` or on axioms other than the three standard ones, and checks the proofs again with the Lean kernel. This last step skips files that passed before, if neither they nor anything they depend on has changed since; `mise run check:full` checks every file with `leanchecker`, and is run after each refactoring pass and after a change of the Lean or Mathlib version. The check also lists the physical postulates: whether those describe nature correctly has to be judged by people.

## Principles

- **Physical laws are never `axiom`s.** They are fields of a `structure` or hypotheses of a theorem. The type of each result then shows which laws it depends on, and the assumptions of one theory cannot affect another.
- **No `sorry` on `main`.** Warnings are errors, so a `sorry` breaks the build. Unfinished proofs stay on branches.
- **Assumptions must be satisfiable.** Every `structure` that states a law comes with at least one concrete example.
- **Definitions explain their physical meaning.** Lean only guarantees that conclusions follow from assumptions. Whether a definition describes the physics correctly has to be checked by people, so each file states its assumptions, main results and references. Literature that was only consulted to choose goals is listed in [`REFERENCES.md`](REFERENCES.md).

## Postulates

The goal is to start from as few physical assumptions as possible and to derive everything else.

| Starting point | What should follow from it |
|---|---|
| Stationary action, with spacetime symmetry | Euler–Lagrange equation, Newton's second law, conservation laws (Noether), the Lagrangian of a free particle, Kepler's laws, Rutherford's scattering formula, Hamilton's equations, Liouville's theorem, normal modes of small oscillations |
| Stationary action under rigid motions of a body | Euler's equations, conservation of energy and angular momentum of a free body, stable and unstable axes of rotation; with gravity, precession and stability of the heavy top |
| Stationary action for a pendulum whose support moves up and down; then small angles and a support with piecewise constant acceleration (inputs that describe the system) | The equation of the pendulum; fast shaking makes the upper position stable above a certain strength and not below it (Kapitza's criterion) |
| Stationary action, with gauge symmetry or general covariance | Maxwell's equations, the Yang–Mills equations, Einstein's equations; from Maxwell's equations, the laws of electrostatics, retarded potentials, Poynting's theorem, propagation of the fields at the speed of light, Larmor's formula for the radiation of a dipole; the fields of a point charge in any motion slower than light (Liénard, Wiechert), the power and the momentum that it radiates, the loss of energy in a storage ring |
| Stationary action for the Dirac Lagrangian density, with matrices for which `(α·p + βm)² = p² + m²` | The Dirac equation, its gauge and Lorentz covariance, spin ½, a conserved current with a positive density, charge conjugation, the magnetic moment `g = 2` of the electron; in the field of a point charge (an input that describes the system) the bound states of the hydrogen atom with Sommerfeld's formula for the energies, the fine structure, and Schrödinger's levels as the nonrelativistic limit |
| Gauge invariance survives quantization, in the form that the traces of the anomaly vanish, for a generation of quarks and leptons with couplings to a Higgs doublet (inputs that describe the system) | The hypercharges and electric charges of the Standard Model, up to the unit; the hydrogen atom is neutral |
| Stationary action for a massive vector field, with the masses given by a Higgs field (an input that describes the system) | The Proca and Klein–Gordon equations; the ratio of the masses of the W and Z bosons, a massless photon, Goldstone's theorem for classical fields |
| Observed hadrons are colour singlets, and states of several quarks are antisymmetric; the quarks with their charges, and the form of the magnetic moment and of the mass operator, are inputs that describe the system | No hadrons of one or two quarks, integer charges of all hadrons, three colours from an antisymmetric colour state of three quarks; the baryons of the decuplet with spin 3/2 and of the octet with spin 1/2; `μ_p/μ_n = −3/2`; the equal spacing rule and the mass formula of Gell-Mann and Okubo; with a spin force between the quarks, the relations between the masses of `N, Δ, Λ, Σ, Σ*` and `(K* − K)/(ρ − π) = m/m_s` |
| The mass matrices of the quarks and the form of their currents (inputs that describe the system) | The mixing matrix, determined up to phases, with three angles and one phase for three generations; no change of flavour through neutral currents; CP is violated exactly if `det [M_u M_u†, M_d M_d†] ≠ 0`, which needs three generations |
| The postulates of quantum mechanics for neutrinos whose states of definite flavour are not those of definite mass, with a potential in matter (inputs that describe the system) | Oscillations in vacuum and in matter of constant density, the resonance of Mikheyev, Smirnov and Wolfenstein, the invariant of three flavours; for a slowly varying density, the adiabatic conversion of solar neutrinos (Parke's formula without crossing of the levels) with an error bound, and the survival probability `sin² θ` for production in dense matter; for a potential that changes linearly, Parke's probability `e^(−πγ/2)` of a crossing |
| The equation `iħ ψ' = (M − iΓ/2) ψ` for unstable states, or a Lindblad evolution with jumps into the decay products (inputs that describe the system) | Exponential decay, the oscillations of neutral mesons, the condition for CP violation in the mixing and its asymmetry, which does not depend on the time; the overlap of the decaying states (Bell and Steinberger, Lee and Wolfenstein) |
| The Schrödinger equation for discrete levels coupled to a continuum of final states (an input that describes the system) | In the limit of weak coupling and long times, exponential decay with `iħ ψ' = (M − iΓ/2) ψ` and `Γ ≥ 0`; Fermi's golden rule; at short times no decay is exponential; an atom that emits obeys the Lindblad equation of spontaneous emission |
| The time-independent Schrödinger equation in one dimension, and for s-waves, with a given potential (an input that describes the system) | Exactly one scattering solution, reciprocity; tunnelling through a barrier of any shape for `ħ → 0`; the particle in a box and its exact return; the number of levels of a square well; weak attraction lowers the energy below zero in one dimension but not in three; two attracting points and the splitting of their levels; the exponent of alpha decay and the law of Geiger and Nuttall (the decay rate as attempts times transmission is a model); the deuteron as a square well |
| The mass formula of von Weizsäcker; nucleons in a harmonic oscillator with a spin–orbit force (inputs that describe a model) | The line of stability, energy from fusion and fission, the most strongly bound nuclei near iron; the magic numbers 2, 8, 20, 28, 50, 82, 126 |
| Fermi's golden rule for relativistic particles, with the normalization of the states; the amplitudes of the lowest order for electrons and photons, for Fermi's `V − A` coupling and for the W and Z bosons (inputs that describe the interaction) | The rate `G²m⁵/(192π³)` of the decay of the muon, also with the mass of the electron, and the spectrum of the electron (Michel); the fifth power of the mass for heavier leptons; the pion decays into a muon and hardly ever into an electron; the cross section of `e⁺e⁻ → μ⁺μ⁻` and its distribution `1 + cos² θ`; the ratio `R = N ∑ Q²` counts the colours of the quarks; the scattering of light by electrons (Compton's shift, Klein and Nishina, Thomson's limit) and of electrons by electrons and positrons (Møller, Bhabha); polarized muons emit their electrons rather against the spin, which violates parity; `sin² θ_W` from the scattering of neutrinos by electrons; moving particles live longer, by the factor of time dilation |
| The same golden rule with the amplitudes of the lowest order for the W, Z and Higgs bosons and the top quark, and the width of the Z boson in its propagator (inputs that describe the interaction) | The widths of the W boson, the Z boson, the Higgs boson and the top quark; the peak and the asymmetry of `e⁺e⁻ → Z → f f̄`; the measured invisible width of the Z boson leaves room for three light neutrinos, not for two or four |
| The amplitude with one virtual photon around the vertex of the electron (Feynman's rules with the regularization of Pauli and Villars), and the measured charge as the value of the form factor `F₁(0)` (inputs that describe the interaction) | Two form factors describe the vertex; the anomalous magnetic moment of the electron, `(g − 2)/2 = α/2π` (Schwinger); a heavy vector boson that couples like the photon changes the moment of a fermion in proportion to the square of the mass of the fermion |
| The loop of an electron and a positron in the propagator of the photon (Feynman's rules with the regularization of Pauli and Villars), the sum of the chain of such loops, and for atoms the first order of perturbation theory (inputs that describe the interaction) | The photon stays massless; the regulators disappear into the measured charge; the fine-structure constant grows with the momentum, with the coefficient `4/3` of the beta function, and heavy particles decouple; the scale at which the sum of the loops diverges, beyond `10²⁸⁰` electron masses (Landau); the loop follows from the cross section of the production of pairs (unitarity, dispersion relation); the correction to Coulomb's law (Uehling), which lowers the level 2s of hydrogen by about 27 MHz; the part of the leptons at the mass of the Z: `1/α` from 137.0 to 132.7 |
| The same rules for an electron that emits a photon and absorbs it again, the sum of the chain of such loops, the emission of one photon in a collision, a small mass of the photon that is removed at the end, and a classical current that jumps (inputs that describe the interaction) | The mass of the electron depends on the cutoff only through its logarithm: with the mass of Planck as the cutoff it shifts by less than a fifth (Weisskopf); vertex and self-energy together do not change the charge (Ward), with Takahashi's identity for all momenta; the propagator has a pole at the mass of the electron, and the renormalized self-energy is finite; elastic scattering alone has no limit for a photon without mass, but together with the emission of photons below the resolution of the detector it has one (Bloch and Nordsieck; proved in the frame `𝐩' = −𝐩`); a jump radiates infinitely many soft photons with a finite mean energy; the coefficient `4α(Zα)⁴m/(3πn³)` of the logarithm in the Lamb shift of `1s` and `2s`, with the sum rule of the atom as a further input |
| The proton in fast collisions as a beam of free particles without mass, of which the electron hits one through the exchange of one photon, and the rates at which quarks radiate gluons and gluons split (inputs that describe the system) | Two structure functions, which do not depend on the resolution `Q²` (Bjorken); their ratio gives the spin 1/2 of the quarks (Callan and Gross); bounds and sum rules for proton and neutron, and with measured integrals about half of the momentum for the gluons; the rate of `q → q g` from its amplitude; the equations of Altarelli and Parisi have exactly one solution for every initial distribution; with the running coupling the moments fall like powers of `ln Q²`; at large scales the gluons carry the share `16/(16 + 3 n_f)` of the momentum |
| Conservation of probability for partial waves (unitarity of the S matrix), with amplitudes of the lowest order; for the Higgs boson also that at high energy longitudinal vector bosons scatter like the components of the Higgs field (inputs) | Fermi's theory of the weak interaction fails below `618 GeV`, which the exchange of the W boson repairs; the bound of Lee, Quigg and Thacker, `1008 GeV`, for the mass of the Higgs boson |
| The equation of the running gauge couplings at one loop, with its coefficient as a function of the fields; the gauge group SU(5) and its representations (inputs that describe a model) | Asymptotic freedom, for at most 16 flavours of quarks; the coefficients `41/10, −19/6, −7` of the Standard Model; a generation is `5̄ ⊕ 10`, hence quantized charges and no anomalies; `sin² θ_W = 3/8` at the scale of unification; a ratio of the couplings that tests unification |
| The axioms of Haag and Kastler: observables belong to regions of spacetime, those of spacelike separated regions commute, the energy is positive, and there is one vacuum | No signals faster than light. The free scalar field of any positive mass, constructed on Fock space, satisfies the axioms; its locality follows from the finite speed of propagation of the Klein–Gordon equation |
| The canonical anticommutation relations; the solutions of the Dirac equation with positive and with negative energy as particles and antiparticles (the definition of the free Dirac field) | Pauli's principle and the uniqueness of the Fock space with a vacuum; the energy of the field is positive; the quantized field solves the Dirac equation; fields in spacelike separated regions anticommute. Spin and statistics for free fields: the scalar field is local with commutators and not with anticommutators, the Dirac field the other way round |
| The energy `ħω/2` of the ground state of each mode between ideal walls, with an exponential cutoff (an input that describes the system) | The Casimir effect: the energy `-π/(24a)` in one dimension and the force `-π²/(240a⁴)` per area between two plates (`ħ = c = 1`) |
| Maxwell's equations with the averaged charges and currents of neutral molecules | Polarization and magnetization, the macroscopic Maxwell equations |
| Maxwell's equations in matter with a linear response, `D = εE` and `B = μH`, and Ohm's law in conductors | The conditions at an interface, a dielectric sphere in a field, the skin effect and Joule heat; laws of reflection and refraction, Fresnel's formulas, Brewster's angle, total reflection |
| Gauge symmetry, Lorentz symmetry and superposition | The free Lagrangian density of electromagnetism, up to a factor; with stationary action and a nonzero factor, the vacuum Maxwell equations |
| Stationary action, with a quadratic isotropic strain energy | Hooke's law, the equations of motion of an elastic body, two kinds of waves and their speeds |
| The equations of linear elasticity, with a free surface, a layer, a cut, a hole or a force at one point; for rods, crystals and cracks the energy of a bent rod, the chain of Frenkel and Kontorova and the energy of a surface (inputs that describe the system) | One speed for the wave bound to a free surface (Rayleigh), Love's waves in a layer; the fields and energies of screw and edge dislocations, the forces between them, and a moving screw dislocation that is contracted and gains energy as in the theory of relativity, with the speed of shear waves in the place of light; a perfect crystal would yield only at `μb/(2πd)`, while a dislocation of the chain in the continuum limit has the same smallest energy at every place; the stress around a crack in shear, and three times the load at the edge of a round hole; Rice's integral, and Griffith's criterion for the length at which a crack runs; the loads at which rods and columns buckle (Euler, Greenhill), with the bent shape; the solutions of Kelvin and Lamé, torsion |
| Newton's laws for particles with central forces | The balance of mass, momentum, angular momentum and energy for averaged fields, with the stress given by the motion and the forces of the particles |
| Newton's laws for many particles with a weak, smooth pair force | The Vlasov equation as the limit of infinitely many particles, with a rate; conservation of energy, momentum and entropy |
| The Vlasov equation with Gauss's law for electrons in a neutralizing background, linearized about a uniform state (an input that describes the system) | Phase mixing; the exact density for a Lorentzian distribution of the velocities, damped without collisions (Landau); no growing modes for a distribution with one maximum, such as Maxwell's (one half of Penrose's criterion) |
| Mobile charges with Boltzmann's distribution in the mean potential, linearized (an input that describes the system) | The screened potential of a point charge, the only radial one that vanishes at infinity; complete screening |
| Maxwell's equations with cold electrons, or two cold beams, linearized (inputs that describe the system) | Oscillations with the plasma frequency, `ω² = ω_p² + k²` for light in a plasma and no propagation below `ω_p`; the two-stream instability and its largest growth rate |
| Newton's second law for a lattice of masses and springs | The equations of linear elasticity as the limit of small spacing, with the elastic constants; Cauchy's relations between them |
| Newton's laws for a particle among fixed, randomly placed hard spheres | The linear Boltzmann equation as the limit of small spheres, without assuming molecular chaos; its irreversibility, the diffusion coefficient |
| Newton's laws for hard spheres that collide elastically | The law of the collision; a unique motion for all times from almost every initial state (Alexander), conservation of phase space volume and of the entropy of the full distribution; how often spheres collide (Santaló's formula), and the hierarchy of equations for the densities of one, two, … spheres (BBGKY), whose collision term becomes that of the Boltzmann equation if the density of two spheres factorizes |
| The Boltzmann equation for a dilute gas | The balance of mass, momentum, angular momentum and energy, the H-theorem, the Maxwell distribution as the only distribution without entropy production, the Euler equations in local equilibrium |
| Relaxation of a gas to the local Maxwell distribution within a given time (Bhatnagar, Gross and Krook) | The same laws; to first order in that time, the Newtonian viscous stress with `μ = pτ` and Fourier's law |
| Balance of mass, momentum and angular momentum, with a linear isotropic material | Euler's equation and the Navier–Stokes equations |
| The Navier–Stokes equations of an incompressible fluid between two plates to which it sticks (inputs that describe the system), for every smooth solution | The long-time mean of the dissipation in the flow driven by a moving plate is at most `U³/(8√2 h)`, a bound without the viscosity, for `Re ≥ 8√2` (Doering and Constantin); disturbances of any size die out for `Re < 2√2 π² ≈ 27.9` (Serrin); without viscosity, a flow with a growing mode has an inflection point (Rayleigh, Fjørtoft) and its growth is bounded (Howard) |
| A fluid layer heated from below in the approximation of Boussinesq (an input that describes the system), for every smooth solution | Motions of any size die out below the Rayleigh number `27π⁴/4`, except for a uniform drift between free walls; the long-time mean of the heat transport is at most `(3√3/(16√2)) √Ra − ½` times that of conduction for `Ra ≥ 128/3`; the equations of Lorenz from three modes, with the one term that they neglect |
| The linear equations of irrotational waves on the surface of water and on the interface of two streams (an input that describes the system) | The dispersion of water waves, the slowest wave and the group velocity in deep water; the instabilities of Rayleigh and Taylor and of Kelvin and Helmholtz, for wind over water between `6` and `7 m/s` |
| Euler's equation and the Navier–Stokes equations seen from a rotating frame (derived); for some results the approximations of Boussinesq, of a shallow layer, of the beta plane and of quasi-geostrophic flow (inputs that describe the system) | The accelerations of Coriolis and of the centrifugal force, for every solution; geostrophic flow, thermal wind and the columns of Taylor and Proudman; the layer of Ekman, where the transport by the wind is at a right angle to it whatever the viscosity; inertial, internal, Poincaré, Kelvin and Rossby waves, inertial and Rossby waves as exact solutions of the nonlinear equations; potential vorticity, and the bounded steady state of Rossby's adjustment, which keeps one third of the released energy as motion; the instability that makes the weather in Eady's model, exactly for `NHk/f < μ_c` with `2.39 < μ_c < 2.41`, with a growth time of 24 to 36 hours; the criteria of Rayleigh and Kuo and of Charney and Stern; Fjørtoft's theorem on the scales in two dimensions |
| Balance of energy and the second law in every process of a fluid | The Gibbs relation, signs of the viscosities and of the heat conductivity, the heat equation, entropy production |
| The balance of a conserved density in one dimension, with a current that depends on the density (an input that describes the system) | Smooth solutions end in finite time, the condition of Rankine and Hugoniot for shocks, two solutions with the same initial data; for Burgers' equation, the solution of Cole and Hopf and a dissipation in shocks that does not depend on the viscosity |
| Maxwell's equations without the displacement current, a fluid without resistance, and the balance of its mass and momentum (inputs that describe the system) | The magnetic field moves with the fluid (Alfvén), conservation of helicity, exact Alfvén waves of any amplitude, slow and fast magnetosonic waves, stability of the uniform state |
| Invariance of the interval | Poincaré transformations, time dilation, length contraction, addition of velocities |
| Stationary action for freely falling bodies and for the metric | Geodesics, Einstein's equation, conservation of energy and momentum, Newton's law of gravitation as a limit, the constant `8πG/c⁴`, the Schwarzschild and de Sitter solutions, Birkhoff's theorem, the Friedmann equations, orbits and redshift, gravitational waves: their speed, their two polarizations, exact solutions |
| Einstein's equation for a static sphere of a perfect fluid (an input that describes the system) | The equation of Tolman, Oppenheimer and Volkoff, Schwarzschild's interior solution; no star with `2GM/(c²R) ≥ 8/9` (Buchdahl) |
| Stationary action for the metric and for the electromagnetic potential, and signals on causal curves | The equations of Einstein and Maxwell in curved spacetime; the charged black hole (Reissner and Nordström), also with a cosmological constant, as the only spherical solution with a radial electric field; coordinates that are regular at the horizon, from below which nothing escapes, and at most the time `π r_s/(2c)` to the end inside an uncharged black hole; a falling body passes the horizon after a finite proper time, while the time of an observer far away grows beyond all bounds; the first law of black hole mechanics and Smarr's formula |
| The temperature of a horizon is the one for which imaginary time closes smoothly there (Gibbons and Hawking), it radiates like a black body, the area of horizons does not decrease, and the correlations of a massless field in the vacuum (inputs) | Hawking's temperature `ħc³/(8πGM)`; from it and the first law the entropy `Ac³/(4Għ)`, up to a constant the only function of the area with this property; without charge a negative heat capacity; the lifetime `5120πG²M³/(ħc⁴)`; at most the fraction `1 − 1/√2` of the energy is radiated when two black holes without charge and rotation merge into one; the response of an accelerated detector is thermal with the temperature `ħa/(2πc)` (Unruh) |
| Einstein's equation for a homogeneous and isotropic universe that contains fluids or a scalar field (inputs that describe the system), and signals on causal curves | The horizon and the flatness problem; accelerated expansion exactly if `φ'² < V(φ)`, an exact inflating solution, solutions whose field moves in the same direction approach each other, the approach to de Sitter space with a cosmological constant (Wald's theorem in the isotropic case); universes of matter and radiation, of dust with a cosmological constant, and the closed one that collapses; in equilibrium the expansion conserves the entropy, which makes the neutrino background colder than the light by the factor `(4/11)^(1/3)` |
| Newton's law for a spherical shell that keeps its mass, and the equations of a fluid in its own gravity (inputs that describe the system) | The equation for the acceleration of an expanding universe of dust, the same as Einstein's; Jeans' instability; density perturbations grow like the scale factor in a universe of dust and hardly at all before matter dominates (Meszaros); the exact collapse of a uniform sphere and the threshold `1.686` of the linear theory |
| Maximum entropy with exchange of particles for gases without interaction; the smallest free energy for one reaction in an ideal mixture; rates of reactions in an expanding universe with `T ∝ 1/a` and `H ∝ T²` (inputs that describe the system) | The law of mass action: exactly one equilibrium, in the interior; van 't Hoff's equation; Saha's equation; in equilibrium half of the hydrogen of the universe is ionized at a temperature between `3700` and `3830 K`, forty times below the binding energy; Planck's spectrum survives without collisions, with `T ∝ 1/a`; reactions with `Γ/H = (T/T_f)^p` freeze; the abundance of relic particles between `x_f/(2λ)` and `2x_f/λ` (Lee and Weinberg); the neutrons that are left over, their fraction for the measured constants, and from it the mass fraction of helium between `0.17` and `0.28` if the neutrons are bound after three to five minutes (this time is an input); Sakharov's three conditions for more matter than antimatter, for systems with finitely many states |
| Balance of momentum of an ideal fluid in the Newtonian gravity of its own mass, with an equation of state (an input that describes the system) | Hydrostatic equilibrium of stars, bounds on the central pressure, the virial theorem, polytropes; from the pressure of cold electrons, a maximum mass of white dwarfs |
| The equation of transfer for light in matter, in a plane atmosphere with scattering that is the same in all directions or with radiative equilibrium; in stars the diffusion of radiation; for a planet the balance of energy (inputs that describe the system) | Bright and dark lines of the spectrum (Kirchhoff); in a scattering atmosphere of one temperature the source of the light at the surface is exactly `√ε` of the thermal radiation, so that it is darker than a black body; the atmosphere in radiative equilibrium exists, is unique and has the surface temperature `T⁴ = (√3/4) T_e⁴` (Milne, Hopf, Bronstein), with a darkening towards the limb and a bound on the error of Eddington's approximation; thick clouds let through at most `4/(3t)` of the light; the curve of growth of a line; Eddington's limit on the luminosity and his standard model of the stars; convection (Schwarzschild); the greenhouse effect of layers, and a planet with two climates (Budyko) |
| Independent electrons in a periodic Hamiltonian (an input that describes the system) | Bloch's theorem, energy bands and gaps, the Dirac points of graphene; with the semiclassical equations of motion, Bloch oscillations |
| Independent electrons that hop between sites with independent random energies of bounded density (inputs that describe the system), Schrödinger's equation and the Born rule | For strong disorder and bounded energies an electron stays near the place where it starts for all times, with bounds that do not depend on the size of the crystal (Anderson localization); a bounded density of states (Wegner) |
| The Hamiltonian of a charged particle in a magnetic field, and independent electrons (inputs that describe the system) | Landau levels with one state per flux quantum, the Hall current `ν (q²/h) F` of filled levels; for electrons on a lattice, the equation of Thouless, Kohmoto, Nightingale and den Nijs; Laughlin's states as the densest ones with zeros of order `m` |
| The postulates of quantum mechanics, with the Hamiltonian of Heisenberg or of Affleck, Kennedy, Lieb and Tasaki (an input that describes the system) | Ground states of the ferromagnet and its spin waves; no magnetic order at positive temperature in one and two dimensions (Mermin and Wagner); the antiferromagnet has a unique ground state, a singlet (Marshall, Lieb and Mattis), and no gap for a long chain of half-odd-integer spins (Lieb, Schultz and Mattis); for spin 1 the AKLT chain has a unique ground state on a ring, a gap that does not shrink with the length (as Haldane predicted for integer spins), correlations that decay exponentially with a hidden string order, and free spins ½ at the ends of an open chain; for chains whose bonds are reflection positive, among them Heisenberg's for every spin, two inequalities between the partition functions of two short rings give a gap for all longer ones, and with it a gap for the ladder with two legs, the dimerized chain and the Ising ring in a field, for weak coupling with explicit constants |
| The postulates of quantum mechanics and the anticommutation relations, with the Hamiltonian of Hubbard for electrons that hop on a lattice and repel each other at the same site (an input that describes the system) | The Heisenberg antiferromagnet from the motion of electrons (superexchange), with bounds for the energy; Mott's gap at half filling; with one hole and infinite repulsion all spins parallel (Nagaoka); a unique ground state without spin for attraction, and at half filling for every repulsion if the sublattices are equal (Lieb); exact eigenstates with off-diagonal long-range order (Yang) |
| The same with electrons on an open chain that repel or attract each other in any way that does not act on the spin, also with an impurity that holds one electron and is coupled to its neighbour by `J S·s` (inputs) | The ground state has the smallest possible spin: no ferromagnetism on a chain (Lieb and Mattis); an odd number of electrons on the chain compensates the spin of the impurity for every `J > 0`, however small, but not for `J < 0` (Mattis); in second order the scattering off the impurity grows logarithmically at low temperatures for `J > 0` (Kondo); with input formulas for the flow of the coupling and for the resistance, the Kondo temperature and the minimum of the resistance |
| The same with a connected lattice whose lowest band is flat (an input), and as many electrons as this band has states | For every repulsion, however weak, all ground states have parallel spins; without repulsion there are others (Mielke, Tasaki) |
| Independent electrons on a ring whose hoppings cost elastic energy (an input) | On an even ring of lowest energy the hoppings have period two (Kennedy and Lieb); on a long one they are never uniform, however stiff the lattice is: the metal becomes an insulator (Peierls) |
| Independent electrons in the grand canonical state, in a weak static potential | The change of their density; on a bipartite lattice at half filling, the sign of the coupling that they carry between localized spins (Ruderman, Kittel, Kasuya, Yosida); from the integral over the plane waves (an input) Lindhard's function, its divergence at `2k_F` in one dimension and its infinite slope there in three (Kohn) |
| The mean-field energy of electrons that repel each other (an approximation, an input) | Stoner's criterion for ferromagnetism, and the susceptibility below the threshold |
| The equation of motion of the magnetization (Landau, Lifshitz and Gilbert), its energy with exchange, anisotropy, field and the interaction of Dzyaloshinskii and Moriya, the torques of a current, and Brown's equation for thermal noise (inputs that describe a magnet) | Reversal by a field, fastest for damping `1`, and by a current above a threshold proportional to the damping; two stable directions inside the astroid of Stoner and Wohlfarth, one outside; a domain wall costs at least `4√(AK)`, and in a field its profile can move steadily exactly up to Walker's field; the number of windings of a skyrmion bounds its exchange energy (Belavin and Polyakov) and cannot change under smooth deformations; a moving skyrmion is deflected (Thiele); spin waves; the time of thermal reversal grows as `e^{K/T}` (Arrhenius) |
| The postulates of quantum mechanics, with the Hamiltonian of Kitaev's toric code (an input that describes the system) | As many ground states as homology classes, four on a torus, and a gap; no measurement on fewer edges than the width of the torus distinguishes them, so that errors can be corrected; particles that change the sign of the state when one moves around another, and a pair of them that is a fermion; the entanglement entropy of a region with `n` boundary vertices is `(n − 1) log 2` |
| The postulates of quantum mechanics, with the Hamiltonian of the Ising chain in a transverse field (an input that describes the system) | All energies of the ring from free fermions; a quantum phase transition at `h = J`: long-range order in the ground state for `h < J`, a gap and exponentially decaying correlations for `h > J`, a gap that closes like `1/N` and a logarithmic singularity of the energy at `h = J`; no transition at positive temperature; a field that is reversed in the time `τ` leaves behind a density of defects that decreases only like `τ^(−1/2)` in a long ring (Kibble, Zurek; Dziarmaga) |
| The postulates of quantum mechanics, with a Hamiltonian that depends periodically on the time (an input that describes the system) | Floquet's theorem, quasi-energies and what is conserved once per period; Rabi's formula and the resonance line; a fast drive acts by its average, with the first correction and bounds for the error, so that circular driving creates a magnetic field; an oscillating field keeps an electron on a chain near its starting point exactly at the zeros of a Bessel function; in linear response a lattice system absorbs energy from a fast local drive only at an exponentially small rate, whatever its size; beyond linear response its energy per site stays nearly constant for exponentially long times, during which local observables follow an effective Hamiltonian; a symmetry that the drive has only together with a shift by half a period becomes one of this Hamiltonian; the ground state of a lattice system is no time crystal (Watanabe and Oshikawa) |
| The postulates of quantum mechanics, with a mode of light as a harmonic oscillator, beam splitters as unitary matrices and the model of Jaynes and Cummings (inputs that describe the system) | Coherent states and their Poisson statistics; mixtures of them have `g² ≥ 1`, so a single photon is not classical light; interference of two photons (Hong, Ou and Mandel); Rabi oscillations in the vacuum; squeezed states as the states of minimal uncertainty |
| Atoms with two levels that absorb and emit at rates proportional to their number; rate equations for inversion and photons; gain and loss of photons with saturation; white noise for the field of one mode; the equations of Maxwell and Bloch for one mode; atoms that emit together as one large spin (inputs that describe a laser) | Einstein's relations, `g₁B₁₂ = g₂B₂₁` and `A/B₂₁ = ħω³/π²` with Planck's law; amplification exactly for inversion, which no equilibrium has, and its saturation; two levels cannot be inverted by the pump; the threshold: below it every solution goes dark, above it every solution with some light tends to the same steady state; the stationary statistics of the photons, unique for every gain, with a sharp transition only in the limit of large systems (`g²` from `2` to `1`); the laser is a Lorenz system, for a cavity with large losses with a second threshold beyond which steady light is unstable; superradiance: a rate `∝ N²`, over after a time of the order `(log N)/N` |
| Maxwell's equations with the conditions at every surface of a stack of transparent layers | The reflected and transmitted light as a product of matrices, and the balance of energy; Airy's formula for a film or an etalon; coatings that remove the reflection; mirrors from transparent layers, which transmit an exponentially small part; frequencies for which a periodic stack has no waves (a crystal for light in one dimension) |
| Monochromatic light behind a screen, with Kirchhoff's assumption that the field in the opening is the incident one (an input); scatterers that each scatter once (an input) | A solution of the wave equation with these boundary values, and its Fourier transform as the pattern far away: gratings, the first dark ring of a round opening at `sin θ = c λ/D` with `1.20 < c < 1.25`, the bright spot in the middle of a shadow; the laws of Laue and Bragg, missing reflections of cubic crystals, the weakening of the peaks by thermal motion; the size of a star from the visibility of its fringes (Michelson) |
| Beams along an axis, with the paraxial equation (an approximation, an input) | A bound for its error; Gaussian beams; waist times divergence is at least `λ/4π` for every beam (standard deviations, one transverse dimension); lenses, and the resonators that keep a Gaussian beam |
| The postulates of quantum mechanics | Uncertainty relations, spectra, the probability densities of position and momentum, the harmonic oscillator, the hydrogen atom (stability, ground state, energy levels), existence and uniqueness of the time evolution, perturbation theory, conservation and precession of angular momentum, no-signalling, no-cloning, reduced states, Tsirelson's bound |
| Operations can be applied to a part of a larger system, and this respects mixtures | Linearity, complete positivity, the Kraus form, unitary evolution together with an environment, the data processing inequality, Holevo's bound |
| An open system evolves by physical operations without memory, continuously from its initial state | The Lindblad equation; reversible evolutions are unitary and obey the Schrödinger equation; a stationary state exists, and the entropy production is not negative; for jumps between levels the classical master equation and the relaxation to equilibrium; the coherence of a two-level system decays at least half as fast as its populations relax |
| Local hidden variables, or values that do not depend on the context | Bell's inequalities; a contradiction with the predictions of quantum mechanics (Bell, GHZ, Kochen–Specker) |
| Maximum entropy | Canonical and grand canonical distributions, thermodynamic relations, Fermi–Dirac and Bose–Einstein statistics, Bose–Einstein condensation of the ideal gas in a large box in three and more dimensions and its absence in one and two, Planck's law, the laws of the classical ideal gas, the heat capacity of solids (`T³` law, Dulong–Petit), the phase transition of the Ising model in two and more dimensions, with exponential decay of correlations up to the critical temperature; Onsager's free energy of the two-dimensional Ising model, its duality and the divergence of the specific heat, and the proof that its magnetization sets in at `½ log (1 + √2)`; for independent electrons with a given density of states, the linear heat capacity of metals and Pauli's paramagnetism |
| Maximum entropy, for chains of rigid links and for small particles among large balls (inputs that describe the system) | A stretched polymer pulls back in proportion to the temperature; a chain with bending energy is a random walk with longer steps, and the chain of Kratky and Porod is its continuum limit; the attraction of large balls by the small ones around them (Asakura and Oosawa) |
| Maximum entropy, for spins whose couplings or energies are random and do not change in time (inputs that describe the system) | The random energy model freezes: at a finite temperature its entropy per spin vanishes, and below it two copies of the system are in the same one of the `2^N` states with a positive probability (Derrida); the free energy of the model of Sherrington and Kirkpatrick exists for infinitely many spins (Guerra, Toninelli), with the replica-symmetric bound and its value at high temperature; the exact energy on Nishimori's line, where the thermal average is the best way to decode a message sent with errors; frustration |
| Maximum entropy, for Ising spins on a chain and on a lattice made by replacing bonds again and again (inputs that describe the system); for two further systems the flow equations of Wilson and Fisher and of Kosterlitz and Thouless, which are approximations (inputs) | Leaving out spins gives the same model with another coupling: no transition on the chain, a transition with the exponent `ν = log 2 / log Λ` on the hierarchical lattice; if the free energy is homogeneous near the critical point, the relations between the critical exponents; Rushbrooke's inequality from stability alone; the central limit theorem as a fixed point that attracts; from the flow equations the exponent `ν` to first order in `4 - d` and the universal jump of the stiffness |
| Maximum entropy, for classical unit vectors with `N` components on a lattice whose neighbours like to be parallel (an input that describes the system) | In three and more dimensions they order at low temperature, at every number of components, although the energy does not prefer a direction: `⟨M²⟩ ≥ 1 − NT` in units of the coupling, on every torus of even size (Fröhlich, Simon and Spencer), and the magnetization remains when the field is removed; in one and two dimensions, for `N ≥ 2`, the correlations decay at least like a power of the distance and there is no order at any positive temperature (McBryan and Spencer) |
| Every bond of a lattice is open with the same probability, independently of the others (an input that describes the system) | Percolation: no transition on the line, two phases in two and more dimensions; an infinite cluster exists with probability zero or one; the transition is sharp (Duminil-Copin and Tassion): below the critical probability large clusters are exponentially rare, above it the probability to belong to an infinite one grows at least linearly; the exact solution on trees |
| Approximate free energies of soft matter, which are inputs and are not derived (Maier and Saupe, Onsager, Oseen and Frank, Flory and Huggins, Poland and Scheraga) | The nematic order of a liquid crystal appears by a jump; hard rods align at high density without attraction; a critical magnetic field turns the molecules between two walls; polymer solutions separate above a critical interaction; the order of the melting transition of DNA is decided by the weights of long loops |
| The first law for cycles, Kelvin's statement and reversible engines | Absolute temperature, Carnot's theorem, Clausius' inequality, internal energy, entropy |
| Which states can be reached adiabatically | Existence and uniqueness of entropy; that it is extensive and does not decrease when systems are joined |
| Extensive entropy that does not decrease when systems are joined | Zeroth law, direction of heat flow, stability, Euler and Gibbs–Duhem relations |
| `dU = T dS - p dV` | Maxwell relations, heat capacities, the Stefan–Boltzmann law |
| Von Neumann's equation for a system in thermal equilibrium that is driven by a force | Kubo's formula, the fluctuation–dissipation theorem, no energy gain from equilibrium by a pulse, Onsager's reciprocal relations, the Hall conductance of filled bands |
| Von Neumann's equation for an isolated finite system | At almost all times every observable (Reimann) and every small subsystem (Linden, Popescu, Short and Winter) is close to equilibrium if many energies are occupied and few differences of energies coincide; nevertheless the initial state recurs; almost all pure states of a large space look like the microcanonical ensemble in a small part; what must hold for the energy eigenstates if the equilibrium is to be thermal; Mazur's bound for conserved quantities |
| Reversible maps as models of motion: the ring of Kac, a chain of baker's maps, Arnold's cat map (inputs that describe a model) | Relaxation of averages and of typical large systems although every state returns (Kac); the diffusion equation and growth of the entropy of the cells while the entropy of the density stays constant; mean values that relax because the map is mixing |
| A motion that preserves a finite volume of states, e.g. Hamilton's equations in a bounded region | No function of the state can increase, and almost every state returns (Zermelo's objection); the fraction of time spent in a set is its measure if the motion is ergodic (Birkhoff); uncoupled oscillators do not explore the energy surface |
| The logistic map, the equations of Lorenz, a rotor that is kicked periodically (inputs that describe a model) | The first period doubling, the Lyapunov exponent `log 2` for `r = 4`; a ball that every solution enters, volumes that shrink to zero, the stability of rest and the linear stability of steady convection up to `r = 470/19`; the standard map with its elliptic and hyperbolic fixed points |
| Von Neumann's equation with a slowly changing Hamiltonian that has a gap (an input that describes the system) | The adiabatic theorem with an error of order `ħ/T`; Berry's phase, which depends only on the loop; a spin that follows a field once around a plane returns with the opposite sign; Berry's phase as the flux of a curvature, which is a magnetic monopole at a crossing of two levels; for degenerate levels, Kato's parallel transport and the matrix of Wilczek and Zee, with two loops whose matrices do not commute |
| Schrödinger's equation for two levels whose difference of energies changes linearly in time (an input that describes the system) | The exact probability `e^(−2π\|V\|²/(ħ\|v\|))` that the state is unchanged (Landau, Zener), for slow changes smaller than every power of the speed; the phases of the amplitudes; the interference of two passages (Stückelberg) |
| Von Neumann's equation for the electrons of a crystal whose Bloch Hamiltonian runs slowly through a cycle with an open gap, and the current of each momentum (inputs that describe the system) | Thouless's pump: the charge transported in one cycle is an integer, the Chern number, up to an error of order `ħ/T`, and does not change while the gap stays open; the transported charge is the change of the polarization (King-Smith and Vanderbilt); the pump of Rice and Mele |
| Time reversal symmetry with `Θ² = −1` for electrons that do not interact (inputs that describe the system) | Pairs of states of equal energy (Kramers); a conductor with an odd number of channels has at least the conductance `e²/h`, however disordered; no Hall effect, but an invariant with two values that does not change while the gap stays open (Kane and Mele), its formula for crystals with inversion symmetry (Fu and Kane), and its values for the model of Bernevig, Hughes and Zhang; the edge states of a half plane and their relation to the Chern number for the model of Qi, Wu and Zhang |
| Friction proportional to the velocity and a random force without memory (Langevin's equation) | Relaxation to equilibrium, the strength `σ² = 2γT` of the random force if the Maxwell distribution is stationary, diffusion, Einstein's relation, the response to a force from the correlations in equilibrium; in a force field, the Fokker–Planck equations, the limit of strong friction, and that the Boltzmann distribution is preserved; for strong friction in a uniformly convex potential, exponential relaxation to it from every initial distribution |
| Newton's equations for a particle coupled to many oscillators (an input that describes the system), and the canonical distribution of the oscillators at the start | The generalized Langevin equation, exactly; friction and random force have the same origin, `E ξ(t) ξ(s) = T Γ(t - s)`; a free particle never relaxes completely with finitely many oscillators; in the limit of a large bath the velocity obeys Langevin's equation, and `σ² = 2γT` comes out |
| The backward equation for the mean first passage time of a Brownian particle on a line (an input that describes the system) | Kramers' formula for the escape over a barrier, with the prefactor from the curvatures of the potential |
| The equations of Kardar, Parisi and Zhang and of Edwards and Wilkinson for a growing surface (inputs that describe the system), Langevin's equation for each mode | Relation to Burgers' equation, invariance under tilting, `α + z = 2`; without the nonlinear term, a width that grows like `t^{1/4}` and saturates like `L^{1/2}` |
| Jumps that leave thermal equilibrium unchanged | Jarzynski's equality, the second law, Landauer's principle; with detailed balance, Crooks' theorem; with a second system, the second law with information flow (Ito and Sagawa) |
| Jumps in continuous time without memory (for rates that depend on time: the master equation) | The master equation and the equations for the moments of a counted current; positive, unique solutions; entropy production, the speed limit, the thermodynamic uncertainty relation; near equilibrium, Onsager's reciprocal relations and the link between response and fluctuations; far from equilibrium, the symmetry of the current fluctuations found by Gallavotti and Cohen; mean first passage times from the backward equation, Arrhenius' law for a chain; for an engine between two baths a bound of the power that vanishes at Carnot's efficiency (Shiraishi, Saito and Tasaki) |
| Jumps in continuous time without memory, for particles that exclude each other on a lattice (an input that describes the system) | Exact stationary states with a current, Fick's law, long-range correlations out of equilibrium, the diffusion equation as the limit of many particles; for jumps in one direction, the phase diagram that the two ends of a long chain bring about |
| Jumps in continuous time without memory, for an infection that spreads between neighbours and heals (an input that describes the system) | The contact process on a finite graph dies out with certainty; more infection at the start or a larger rate gives more at all later times; if every site is a neighbour of every other, the time to extinction grows at most like the logarithm of the size below the threshold and exponentially above it |
| Jumps in continuous time without memory, for Ising spins that are reversed at Glauber's rates and for opinions that are copied from neighbours (inputs that describe the system) | Relaxation to the canonical distribution, at high temperature with a rate that does not depend on the size; for the chain, a relaxation time that grows like the square of the correlation length, after a quench to zero temperature domains of the mean size `2√(πt)` whose pattern keeps its shape, correlations that depend only on the ratio of the two times, and a ratio of response and fluctuation different from that in equilibrium; opinions on `ℤ^d` that agree in the end for `d = 1, 2` and coexist for `d ≥ 3` |
| Jumps among infinitely many traps whose depths are independent and exponentially distributed, with Arrhenius' law for the time spent in a trap (inputs that describe the system) | A glass transition: below it the mean time in a trap is infinite and there is no equilibrium; the probability to stay depends on the ratio of the observation time to the age of the system (Bouchaud's aging, with the function of Dynkin and Lamperti); subdiffusion; above the transition, and with finitely many traps at late times, there is no aging |
| A chain in which a site can change only if its left neighbour is empty (the East model), or a graph in which it needs several empty neighbours (Fredrickson and Andersen); independent sites in equilibrium (inputs that describe a model) | No transition in equilibrium, but the relaxation time of long chains grows faster than by Arrhenius' law for `T → 0`, and it stays finite for every `T > 0`, uniformly in the length; on a tree with three children per site and two empty neighbours needed, the fraction of sites that can never move jumps from `0` to `3/4` at the filling `8/9` |
| The mode-coupling equation for the correlation of the density in a dense liquid, with a kernel that is a function of the correlation (an input: an uncontrolled approximation) | Exactly one solution, positive and decreasing; its limit is the largest root of `f = (1 − f) F(f)`: for `F = v f²` it jumps from `0` to `½` at `v = 4`, and just below the relaxation time diverges at least like `(4 − v)^(−1/2)` |
| Relaxation with Arrhenius' law while the temperature falls at the rate `r` (an input that describes the system) | A positive value is left at `T = 0` for every `r > 0`, a power `r^(Δ/E)` of the rate up to logarithmic accuracy; the temperature at which the system falls out of equilibrium behaves like `E/ln(1/r)`; hysteresis on heating |
| Chemical reactions run at rates proportional to the concentrations of their reactants (mass action) | Conservation laws; if a complex balanced state exists, a free energy that does not increase, one equilibrium for given conserved quantities, and no rhythms (Horn and Jackson) |
| Jumps in continuous time without memory, for molecules that react, with every choice of the reacting molecules equally likely (an input that describes the system) | If a mass is conserved, the law of mass action as the limit of large volumes (Kurtz), with a mean square error of order one over the volume; a stationary distribution of product form for complex balanced networks, whose Poisson weights vanish at the rate given by the free energy of Horn and Jackson; for reactions of single molecules the exact mean and covariance; the mean-field equation of the contact process, and that the limits of long times and large systems do not commute; the threshold and the final size of an epidemic (Kermack and McKendrick) |
| Balance of substances that react, and Fick's law of diffusion | The reaction–diffusion equation, Turing's condition for an instability through diffusion |
| Coupled oscillators, or a fluid layer heated from below (inputs that describe the system) | Kuramoto's synchronization and its critical coupling; the critical Rayleigh number `27π⁴/4` for free boundaries |
| Unitary evolution with a heat bath in its Gibbs state, and measurements given by Kraus operators | The second law with quantum feedback (Sagawa and Ueda), the least work for measurement and erasure, no gain in a full cycle |
| The free energy of Ginzburg and Landau is stationary | The Ginzburg–Landau equations, conservation of the supercurrent, London's equation; the exponential decay of a magnetic field that obeys it (Meissner effect), quantization of the magnetic flux, the upper critical field and the two types of superconductors, the Josephson current of a short link |
| Maximum entropy for gauge fields on a lattice with Wilson's action (an input that describes the system) | A local symmetry is not broken spontaneously (Elitzur's theorem); the area law of Wilson loops at strong coupling for `SU(n)` and `U(1)`, the sign of confinement; the exact Wilson loop in two dimensions |
| Maximum entropy for electrons with the pairing Hamiltonian of Bardeen, Cooper and Schrieffer (an input that describes the system) | The mean-field free energy as an upper bound of the exact one; for the mean-field theory the quasiparticles and the energy gap, the gap equation, the critical temperature, the ratio `2Δ₀/T_c → 2π/e^γ` at weak coupling, and the coefficients of Ginzburg and Landau for a homogeneous superconductor |
| Electrons that do not interact, a unitary scattering matrix and the occupations of the incoming electrons (inputs that describe a conductor) | The current of Landauer and Büttiker and the quantum of conductance `e²/h`; the noise of the current (Büttiker), thermal noise `2TG` and shot noise; the transferred charge as a sum of independent coin tosses (Levitov, Klich) and its exact fluctuation relation; the second law; the law of Wiedemann and Franz; the scattering matrix of a chain from the Schrödinger equation, the resonance of a single level (Breit and Wigner); the thermoelectric coefficients with Onsager's symmetry and Mott's formula; as an engine at most Carnot's efficiency, which a narrow band approaches without power, and a greatest power for one channel (Whitney) |
| The semiclassical motion of the electrons of a band in constant fields, and the Boltzmann equation with a relaxation time, for the response to gradients linearized about local equilibrium (inputs that describe a metal) | One bounded stationary distribution (Chambers); Drude's law and the Hall effect for fields of any strength; in a narrow band the current falls when the field grows (Esaki, Tsu); a full band carries no current, and holes; the conductivity tensor of a band; the resistance never falls in a magnetic field, and the sign of the Hall effect with electrons and holes; the resistivity is at least the sum of its parts (Matthiessen); the ratio `π²/(3e²)` of heat and charge conductivity for `T → 0` (Wiedemann, Franz) and Mott's formula for the thermopower |
| Electrons that do not interact in a magnetic field: the semiclassical motion on closed orbits, or Landau's levels with their degeneracy (inputs that describe the system); for classical particles the canonical distribution | The period of an orbit as the derivative of its area (Shockley, Onsager); Onsager's rule, an input, gives Landau's levels for a parabolic band; classical matter has no magnetism (Bohr, van Leeuwen); the ground-state energy of a plane in a field and the jumps of its magnetization, equidistant in `1/B` (de Haas, van Alphen); Landau's diamagnetism is `−1/3` of Pauli's paramagnetism for free electrons, at every temperature |
| Electrons in two bands with a gap that do not interact, donors and acceptors with sharp levels; drift, diffusion and recombination; absorption of every photon above the gap and emission as detailed balance requires (inputs that describe a semiconductor) | The product of the densities of electrons and holes does not depend on the doping, with its error; the intrinsic density is activated with half the gap; neutrality has exactly one solution; donors as large atoms of hydrogen; the potential of an abrupt p–n junction exists and is unique, and the error of Schottky's depletion approximation; Shockley's equation of the diode, the gain of a transistor; the condition for a laser (Bernard, Duraffourg); a solar cell obeys Carnot's bound, and with one gap it converts less than 44.5 % of the light of a black body (Shockley, Queisser) |
| Models of engines that run in finite time: linear response with a symmetric matrix, a reversible engine between two heat conductors, or losses inversely proportional to the time (inputs that describe the engine) | The greatest efficiency and the efficiency at the greatest power from the figure of merit (Van den Broeck); the efficiency of Curzon and Ahlborn; its bounds for low dissipation (Esposito, Kawai, Lindenberg and Van den Broeck) |
| The canonical commutation relations and Bogoliubov's Hamiltonian for a pair of modes of a Bose gas (an input that describes the system); conservation of energy and momentum | Bogoliubov's transformation and the spectrum of the excitations; Landau's criterion: a body slower than sound moves through the gas without friction |
| The Schrödinger equation of `N` bosons on finitely many sites with a weak pair interaction of strength `1/(N-1)` (an input that describes the system) | The nonlinear equation of Hartree (discrete Gross–Pitaevskii equation) for `N → ∞`: the fraction of particles outside the condensate is of order `1/N` at every fixed time; two wells: oscillations and self-trapping |
| The equation of Gross and Pitaevskii in the continuum (an input that describes the system) | The condensate as an ideal fluid without vorticity and with a quantum potential (Madelung), quantized circulation, dark and bright solitons, Bogoliubov's spectrum from the classical field, the instability for an attraction |

1. **Postulates live in `Postulates.lean`.** Each theory states its physical assumptions there, and no other file adds new ones.
2. **Derive, then demote.** Once an assumption follows from a more basic theory, prove it as a theorem that connects the two.
3. **Show consistency.** Give a concrete example that satisfies the postulates.
4. **Show independence where possible.** An example that violates only one postulate shows that it does not follow from the others.

The description of a particular system, such as its Lagrangian, potential or Hamiltonian, is an input and not a postulate. Each file states which systems it covers.

No single set of axioms for all of physics is known. The starting points above are developed separately and connected by theorems where possible.

## Layout

Files are organized as `Field/Theory/Topic.lean`:

```
PhysicsMath/
├── Astrophysics/                    field
│   ├── RadiativeTransfer/           light in atmospheres, Milne's problem, clouds, convection, greenhouse
│   ├── RelativisticStars/           theory: equation of Tolman, Oppenheimer and Volkoff, Buchdahl's bound
│   ├── StellarStructure/            hydrostatic equilibrium, polytropes, white dwarfs, Eddington's model
│   └── StructureFormation/          Newtonian cosmology, Jeans' instability, growth of perturbations, collapse
├── ClassicalMechanics/
│   ├── Chaos/                       doubling, cat map, logistic map, equations of Lorenz, kicked rotor
│   ├── Galilean/                    theory: L = a‖v‖² + b from Galilean symmetry
│   ├── Hamiltonian/                 theory: Hamilton's equations, Poisson brackets, phase space
│   ├── Kepler/                      two-body problem, central forces, Kepler's three laws
│   ├── Lagrangian/                  theory
│   │   ├── Basic.lean               Lagrangian, action, momentum, force
│   │   ├── Postulates.lean          principle of stationary action
│   │   ├── EulerLagrange.lean       the Euler–Lagrange equation
│   │   ├── FirstVariation.lean      derivative of the action
│   │   ├── StationaryAction.lean    stationary action ↔ Euler–Lagrange equation
│   │   ├── NaturalLagrangian.lean   L = T - V
│   │   ├── Newton.lean              Newton's second law from stationary action
│   │   ├── Symmetry/                Noether's theorem and conservation laws
│   │   └── Examples/
│   ├── Newtonian/                   theory
│   │   ├── ConservativeSystem.lean  particle and conservative force
│   │   ├── Motion.lean              Newton's second law
│   │   ├── Energy.lean              conservation of mechanical energy
│   │   └── Examples/
│   ├── Oscillations/                normal modes, stability of small oscillations, the inverted pendulum
│   ├── RigidBodies/                 inertia tensor, Euler's equations, the tennis racket effect
│   │   └── HeavyTop/                precession, the sleeping top, Kovalevskaya's integral
│   └── Scattering/                  hyperbolic motions, Rutherford's formula, two bodies
├── CondensedMatter/
│   ├── BoseCondensate/              mean-field limit of N bosons, self-trapping, Gross–Pitaevskii equation, solitons
│   ├── AndersonLocalization/        random potentials, decay of the Green function, absence of diffusion
│   ├── ChargePumps/                 Thouless's quantized pump, polarization, the pump of Rice and Mele
│   ├── ChernInsulators/             Chern numbers, the quantized Hall conductance, Qi–Wu–Zhang model
│   ├── ElectronResponse/            response to a static potential, coupling of localized spins, Lindhard's function
│   ├── Electrons/                   Bloch's theorem, bands, graphene, the electron gas at low temperature, Stoner
│   ├── ElectronTransport/           Boltzmann equation, Drude, Hall, holes, Wiedemann–Franz, thermopower
│   ├── HubbardModel/                superexchange, Mott's gap, theorems of Nagaoka and of Lieb, flat bands, open chains
│   ├── KondoEffect/                 a magnetic impurity in a metal: ground state, Kondo's logarithm, resistance
│   ├── LatticeVibrations/           sound, density of modes, heat capacity of solids, Fibonacci chain
│   ├── Micromagnetism/              switching, domain walls, skyrmions, spin waves, thermal reversal
│   ├── OrbitalMagnetism/            orbits, Bohr–van Leeuwen, Landau's diamagnetism, de Haas–van Alphen
│   ├── PeierlsInstability/          why a one-dimensional metal distorts its lattice and becomes an insulator
│   ├── QuantumHall/                 Landau levels, Hall current, Hofstadter's model, Laughlin's states
│   ├── QuantumPhaseTransitions/     Ising chain in a transverse field: spectrum, order and decay, critical point
│   │   └── FiniteSpeed/             the density of defects after a change of the field at finite speed
│   ├── QuantumSpinHall/             invariant of insulators with time reversal symmetry, helical edge states
│   ├── QuantumSpins/                spin waves, Mermin–Wagner, Lieb–Schultz–Mattis, Lieb–Mattis, AKLT and Haldane's gap, ladders and dimers
│   ├── Semiconductors/              electrons and holes, doping, effective mass
│   │   ├── Junctions/               p–n junction, depletion layer, diode, transistor
│   │   └── Light/                   condition for a laser, solar cells and their limits
│   ├── Superconductivity/           Ginzburg–Landau, London, flux quantization, critical fields, Josephson
│   │   └── BCS/                     pairing Hamiltonian, quasiparticles, gap equation, critical temperature
│   ├── Superfluidity/               Bogoliubov's transformation and spectrum, Landau's criterion
│   ├── TopologicalChains/           winding number, edge states, Majorana modes of free-fermion chains
│   └── ToricCode/                   topological degeneracy, error correction, anyons, entanglement
├── ContinuumMechanics/
│   ├── Foundations/                 fields, balance laws, stress of isotropic materials
│   ├── FromParticles/               the balance laws from Newton's laws for particles
│   └── Thermodynamics/              balance of energy, second law, Fourier's law
├── Electromagnetism/
│   ├── Electrostatics/              Poisson's equation, Coulomb's and Gauss's laws, uniqueness, energy
│   ├── GaugeSymmetry/               the free Lagrangian density and the vacuum equations from symmetries
│   ├── Matter/                      polarization, macroscopic equations, dielectrics, conductors
│   ├── Maxwell/                     Maxwell's equations from stationary action, gauge invariance
│   ├── MovingCharge/                fields of a point charge in any motion, Liénard's formula, synchrotron radiation
│   └── Radiation/                   retarded potentials, Poynting's theorem, dipole radiation
├── Elasticity/
│   ├── Cracks/                      crack in shear, Rice's integral, Griffith's criterion
│   ├── Dislocations/                screw and edge dislocations, forces, moving dislocations, ideal strength
│   ├── FromLattice/                 linear elasticity as the limit of masses and springs
│   ├── Linear/                      Hooke's law, equations of motion, elastic waves, stability
│   ├── Rods/                        buckling, columns under their own weight, clamped beam
│   ├── Statics/                     point force, hollow sphere, round hole, torsion, uniqueness
│   └── SurfaceWaves/                waves of Rayleigh and Love
├── FluidDynamics/
│   ├── Convection/                  layer heated from below: stability, heat transport, equations of Lorenz
│   ├── HeatConducting/              what the second law implies for a fluid, heat equation, ideal gas
│   ├── Ideal/                       Euler's equation, Bernoulli's and Kelvin's theorems, hydrostatics
│   ├── Interfaces/                  water waves, Rayleigh–Taylor and Kelvin–Helmholtz instability
│   ├── Layers/                      viscous flow between two walls
│   ├── Rotating/                    rotating frame, geostrophic flow, Ekman's layer, waves, Eady's instability
│   ├── ShearFlows/                  bounds on dissipation, stability of parallel flows
│   ├── Shocks/                      conservation laws, Rankine–Hugoniot, Burgers' equation
│   └── Viscous/                     Navier–Stokes equations, viscous dissipation
├── GaugeTheory/
│   ├── Lattice/                     Wilson's model, Elitzur's theorem, area law, two dimensions, Ising spins
│   └── YangMills/                   gauge fields, the Yang–Mills equations from stationary action
├── Mathematics/                     partial derivatives, integration by parts, integrals over boxes
│   └── PseudoRiemannian/            metrics of any signature, covariant derivative, curvature
├── NuclearPhysics/                  alpha decay, deuteron, liquid drop, magic numbers
├── Optics/
│   ├── Interfaces/                  interface conditions, refraction, Fresnel's formulas
│   ├── Beams/                       paraxial equation and its error, Gaussian beams, lenses, resonators
│   ├── Diffraction/                 field behind a screen, patterns far away, crystals
│   ├── Interference/                two beams, gratings, partial coherence
│   ├── Lasers/                      Einstein's coefficients, threshold, photon statistics, Lorenz, superradiance
│   ├── Layers/                      thin films, mirrors and crystals made of layers
│   └── QuantumOptics/               coherent and squeezed states, photon statistics, beam splitters, Jaynes–Cummings
├── ParticlePhysics/
│   ├── Anomalies/                   hypercharges and electric charges of a generation of fermions
│   ├── DecaysAndCollisions/         decays of muons and pions, muon pairs, Compton and electron scattering, W and Z
│   ├── DiracEquation/               gamma matrices, covariance, plane waves, magnetic moment `g = 2`
│   │   └── Hydrogen/                bound states in the field of a point charge, fine structure
│   ├── ElectronSelfEnergy/          shift of the mass, propagator, Ward's identity, the logarithm of the Lamb shift
│   ├── Electroweak/                 Goldstone's theorem, Higgs potential, masses of the W, Z and Higgs bosons
│   ├── FlavourMixing/               neutrino oscillations in vacuum and matter, solar neutrinos, level crossing, mixing from mass matrices, CP violation
│   ├── InfraredPhotons/             soft photons, infrared divergence and its cancellation, coherent state of a jump
│   ├── NeutralMesons/               states that decay, mixing of a meson with its antiparticle, overlap of the states
│   ├── Partons/                     quarks and gluons in the proton: structure functions, sum rules, evolution with `Q²`
│   ├── QuarkModel/                  colour singlets, flavour multiplets, magnetic moments, mass formulas
│   ├── RadiativeCorrections/        the vertex of one loop, form factors, the anomalous magnetic moment `α/2π`
│   ├── Unification/                 running couplings, coefficients of the Standard Model, SU(5)
│   ├── VacuumPolarization/          the loop in the photon's propagator, running charge, Uehling's potential
│   └── WeakBosons/                  decays of the W, Z and Higgs bosons and the top quark, the Z resonance, limits of unitarity
├── PlasmaPhysics/
│   ├── ColdPlasma/                  plasma oscillations, light in a plasma, two-stream instability
│   ├── LandauDamping/               linearized Vlasov equation, phase mixing, damping, Penrose's criterion
│   ├── Magnetohydrodynamics/        frozen-in field, helicity, Alfvén and magnetosonic waves
│   └── Screening/                   Debye length, the screened potential
├── QuantumFieldTheory/
│   ├── Casimir/                     modes between walls, the force between two plates
│   ├── DiracField/                  the free Dirac field, locality, spin and statistics
│   ├── FermionicFock/               anticommutation relations, particles and antiparticles
│   ├── FockSpace/                   exponential vectors, Weyl operators, creation and annihilation
│   └── FreeField/                   Klein–Gordon equation, locality, positive energy, the axioms
├── QuantumMechanics/
│   ├── AdiabaticTheorem/            slowly changing Hamiltonians, Berry's phase and curvature, Wilczek–Zee matrix
│   ├── AngularMomentum/             spectrum, multiplets, rotations, addition, spin precession
│   ├── Foundations/                 states, Born rule, Schrödinger equation, uncertainty relations
│   ├── HarmonicOscillator/          ladder operators, Hermite functions, spectrum, motion of the means
│   ├── Hydrogen/                    self-adjoint Hamiltonian, ground state, energy levels, virial theorem
│   ├── Composite/                   tensor products, entanglement, no-signalling, no-cloning
│   ├── Information/                 data processing inequality, Holevo's bound
│   ├── InformationThermodynamics/   second law with quantum feedback, work of measurement and erasure
│   ├── LandauZener/                 the transition between two levels that approach each other
│   ├── ManyBody/                    local Hamiltonians, Lieb–Robinson bound, decay of correlations, a gap from short chains
│   ├── MixedStates/                 density operators, reduced states, von Neumann equation
│   ├── OpenSystems/                 Lindblad equation, entropy production, relaxation, repeated collisions
│   ├── OneDimension/                scattering, tunnelling, wells, point interactions
│   ├── PerturbationTheory/          variational principle, perturbed levels, Hellmann–Feynman
│   ├── Channels/                    general operations, Kraus form, error correction, teleportation
│   ├── DecayingStates/              levels coupled to a continuum: exponential decay, Fermi's golden rule
│   ├── DrivenSystems/               Floquet's theorem, Rabi's resonance, fast driving, slow heating
│   ├── Entropy/                     von Neumann entropy, strong subadditivity, Landauer's principle
│   ├── Spectral/                    Born rule for continuous outcomes, position, momentum, free particle
│   ├── TimeReversal/                Kramers pairs, electrons with spin, conduction without backscattering
│   ├── Unbounded/                   self-adjoint operators with a domain, time evolution, Stone's theorem
│   └── Nonlocality/                 Bell's theorem, Tsirelson's bound, Fine's theorem, contextuality
├── Relativity/
│   ├── BlackHoles/                  orbits, redshift and mass of the Schwarzschild spacetime, Birkhoff's theorem
│   │   ├── Charged/                 the Reissner–Nordström solution and its uniqueness
│   │   ├── Horizons/                regular coordinates at the horizon, nothing escapes, free fall
│   │   └── Thermodynamics/          first law, temperature, entropy, evaporation, Unruh effect
│   ├── Cosmology/                   Friedmann equations, age, redshift, horizons, flatness, inflation, neutrinos
│   │   └── HotUniverse/             recombination, last scattering, relics, helium, Sakharov's conditions
│   ├── Dynamics/                    relativistic particle, energy and momentum, Newtonian limit
│   ├── General/                     free fall, Newtonian limit, exact solutions
│   │   ├── Action/                  Einstein's equation from stationary action
│   │   └── Electromagnetism/        the electromagnetic field in curved spacetime
│   ├── GravitationalWaves/          linearized gravity, plane waves and their polarizations, exact waves
│   └── Special/                     Poincaré transformations, time dilation, twin paradox
├── SoftMatter/
│   ├── Colloids/                    attraction by excluded volume
│   ├── LiquidCrystals/              nematic order (Maier–Saupe, Onsager), the transition of Fréedericksz, defects
│   └── Polymers/                    elasticity of chains and rubber, demixing, melting of DNA
├── SpaceTime/
│   └── Minkowski/                   four-vectors, causal structure, Lorentz group
├── StatisticalMechanics/
│   ├── BrownianMotion/              Langevin equation, Einstein's relation, random walk, Fokker–Planck equation, Onsager–Machlup action
│   │   ├── ForceField/              any dimension, in a potential: strong friction, Fokker–Planck derived
│   │   └── Relaxation/              exponential relaxation to equilibrium in convex potentials
│   ├── Canonical/                   maximum entropy, canonical distribution, thermodynamics, third law
│   ├── ClosedQuantumSystems/        equilibration of isolated systems, recurrence, typicality, Mazur's bound
│   ├── ContactProcess/              spreading and extinction of an infection on a finite graph
│   ├── CurrentFluctuations/         large deviations of currents, symmetry of Gallavotti and Cohen
│   ├── EscapeRates/                 mean first passage times, Arrhenius' law, Kramers' formula
│   ├── FiniteTimeEngines/           power and efficiency of heat engines that run in finite time
│   ├── ExclusionProcesses/          particles that exclude each other: ring, reservoirs, matrix solution, phase diagram, diffusion
│   ├── FluctuationTheorems/         Jarzynski, Crooks, Landauer, entropy production, feedback
│   ├── GlassyDynamics/              trap model and aging, kinetic constraints, mode-coupling equation, finite cooling rates
│   ├── ChemicalEquilibrium/         law of mass action, van 't Hoff's and Saha's equations
│   ├── GrandCanonical/              particle exchange, maximum entropy for infinitely many microstates
│   ├── HardSpheres/                 motion of many hard spheres, Alexander's and Liouville's theorems, BBGKY
│   ├── HeatBaths/                   Langevin's equation from a particle coupled to oscillators
│   ├── IdealGases/                  Fermi and Bose gases, condensation, black-body radiation, classical ideal gas
│   ├── InformationThermodynamics/   measurement, feedback and erasure, information flow, Szilard's engine
│   ├── InterfaceGrowth/             equations of Kardar–Parisi–Zhang and Edwards–Wilkinson, roughness
│   ├── Irreversibility/             ring of Kac, baker's maps, ergodicity, Zermelo's objection
│   ├── IsingModel/                  correlation inequalities, phase transition for d ≥ 2, Lee–Yang theorem, Onsager's solution
│   │   └── Sharpness/               random currents, decay of correlations, behaviour at the critical point
│   ├── KineticTheory/               Boltzmann equation, H-theorem, Euler equations, viscosity of a gas
│   ├── LinearResponse/              Kubo's formula, fluctuation–dissipation theorem, Onsager, Kramers–Kronig
│   ├── LorentzGas/                  the linear Boltzmann equation from Newton's equations (Gallavotti)
│   ├── MeanField/                   the Vlasov equation as the limit of Newton's equations for many particles
│   ├── OrderingDynamics/            Glauber's dynamics, growth of domains, ageing, voter model
│   ├── Percolation/                 open clusters, trees, two phases on lattices, sharpness of the transition
│   ├── PopulationProcesses/         from random reactions to rate equations, fluctuations, epidemics
│   ├── QuantumTransport/            conductance, noise and counting statistics of electrons in a small conductor
│   │   └── Thermoelectric/          thermoelectric coefficients, efficiency and power
│   ├── RenormalizationGroup/        decimation, a hierarchical lattice, laws of scaling, central limit theorem, flows
│   ├── SelfOrganization/            synchronization, reaction networks, Turing patterns, convection
│   ├── SpinGlasses/                 random energy model, Sherrington–Kirkpatrick, Nishimori's line, frustration
│   ├── StochasticThermodynamics/    master equation, speed limit, uncertainty relation, Onsager's relations
│   └── VectorSpins/                 spins with N components: order in three dimensions, none in one and two
└── Thermodynamics/
    ├── AdiabaticAccessibility/      entropy from the order of states (Lieb and Yngvason)
    ├── Equilibrium/                 zeroth law, temperature, pressure, stability, ideal gas
    ├── HeatEngines/                 absolute temperature and entropy from the first and second law
    └── StateFunctions/              Maxwell relations, potentials, van der Waals gas, radiation
```

- **One topic per file.** Definitions, laws, consequences and examples go in separate files. When a file grows too long, split it into a directory of the same name.
- **Namespaces follow the theory**, e.g. `PhysicsMath.ClassicalMechanics.Newtonian`. Subdirectories of a theory, such as `Symmetry/`, may share its namespace.
- **Examples go in the `Examples/` directory** of their theory.
- **No empty directories or placeholder files.**
- **`PhysicsMath.lean` imports every file.** It is generated; do not edit it by hand.

### Fields

Planned fields are included. A directory is created when its first file is written. [`ROADMAP.md`](ROADMAP.md) describes the goals of the fields and what they need.

| Directory | Contents |
|---|---|
| `Mathematics/` | Mathematical lemmas missing from Mathlib |
| `Units/` | Units and dimensions |
| `SpaceTime/` | Space and time |
| `ClassicalMechanics/` | `Newtonian/`, `Lagrangian/`, `Hamiltonian/`, `Kepler/`, `Scattering/`, `Oscillations/`, `RigidBodies/`, `Chaos/` |
| `ContinuumMechanics/` | What elastic bodies and fluids share |
| `Elasticity/` | Elastic bodies |
| `FluidDynamics/` | Fluid dynamics |
| `Electromagnetism/` | Electromagnetism |
| `Optics/` | `Interfaces/`, `Layers/`, `Interference/`, `Diffraction/`, `Beams/`, `Lasers/`, `QuantumOptics/` |
| `Thermodynamics/` | Thermodynamics |
| `StatisticalMechanics/` | Statistical mechanics |
| `Relativity/` | `Special/`, `Dynamics/`, `General/`, `BlackHoles/`, `GravitationalWaves/`, `Cosmology/` |
| `Astrophysics/` | `StellarStructure/`, `RadiativeTransfer/`, `RelativisticStars/`, `StructureFormation/` |
| `QuantumMechanics/` | Quantum mechanics |
| `GaugeTheory/` | Gauge theories, classical and on a lattice |
| `QuantumFieldTheory/` | `FockSpace/`, `FreeField/`, `Casimir/`, `FermionicFock/`, `DiracField/` |
| `ParticlePhysics/` | `DiracEquation/`, `DecaysAndCollisions/`, `Anomalies/`, `ElectronSelfEnergy/`, `Electroweak/`, `FlavourMixing/`, `InfraredPhotons/`, `NeutralMesons/`, `Partons/`, `QuarkModel/`, `RadiativeCorrections/`, `Unification/`, `VacuumPolarization/`, `WeakBosons/` |
| `NuclearPhysics/` | Nuclear physics |
| `CondensedMatter/` | Condensed matter |
| `SoftMatter/` | `LiquidCrystals/`, `Polymers/`, `Colloids/` |
| `PlasmaPhysics/` | `Screening/`, `ColdPlasma/`, `LandauDamping/`, `Magnetohydrodynamics/` |
