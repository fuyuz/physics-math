# Roadmap

What the project aims at, from undergraduate physics to current research, and what stands in the way. `README.md` lists what is already proved and on which postulates it rests. This file is about what comes next.

"Current research" means here: results that have a precise mathematical statement. A theory that has none cannot be formalized as a whole. Its precise parts can: a theorem of the form "every theory with these properties has that property", or the rules of a calculation as algebra. Whether a postulate describes nature is decided by experiments, not by Lean.

Status: **done** (on `main`), **in progress**, **next**, **later**, **open** (not known to anyone).

## Undergraduate core

| Subject | Status |
|---|---|
| Newtonian and Lagrangian mechanics, Noether's theorem | done |
| Hamiltonian mechanics, small oscillations | done |
| Kepler problem, free rigid bodies | done |
| Rutherford scattering, the heavy top | done |
| Scattering by other central forces | later |
| Maxwell's equations, gauge invariance, plane waves | done |
| Electrostatics, reflection and refraction | done |
| Retarded potentials, energy of the field, dipole radiation | done |
| Fields and radiation of a point charge in any motion (Liénard, Wiechert), losses in a storage ring | done |
| Multipoles of charges and currents, far field and power of monochromatic sources, half-wave antenna; rectangular waveguides and cavities, transmission lines, the coaxial cable, a dielectric slab; scattering by small particles (Rayleigh, Thomson) and by a bound charge | done |
| Far field of sources that are not monochromatic, spectrum of synchrotron radiation, radiation reaction from the field of the particle, Cherenkov radiation; losses in the walls of waveguides, circular guides and fibres, completeness of the modes of a cavity, the current in an antenna as a boundary value problem | later |
| Electromagnetic fields in matter: polarization, interfaces, conductors, dispersion | done |
| Averaging of the singular fields of point charges | later |
| Quantum optics: coherent and squeezed light, photon statistics, interference of two photons, an atom in a cavity | done |
| Lasers: Einstein's coefficients, saturated amplification, the threshold with global convergence, relaxation oscillations, the photon statistics of Scully and Lamb and its limit of large systems, the field near threshold, the line of a diffusing phase, the equations of Maxwell and Bloch as those of Lorenz, superradiance of symmetric states | done |
| Lasers: the quantum master equation of the field and the noise from it, the diffusion of the phase from the noisy field, relaxation times near threshold, several modes and short pulses, detuning, superradiance of extended samples | later |
| Wave optics: films, mirrors and crystals made of layers; interference and partial coherence; the solution of Rayleigh and Sommerfeld behind a screen, Fraunhofer's limit, Airy's pattern, Poisson's spot, Laue, Bragg, Debye and Waller; paraxial beams with the error of the equation, resonators | done |
| Wave optics: absorbing layers and evanescent waves in layers, crystals for light in two and three dimensions, uniqueness of the field behind a screen (radiation condition) and the error of Kirchhoff's assumption, diffraction of vector fields, edges (Sommerfeld's exact solution), scattering by spheres (Mie), scattering of X-rays with multiple scattering | later |
| Special relativity, relativistic particles | done |
| Canonical distribution, two-level system | done |
| Thermodynamics: engines, entropy, equilibrium, potentials | done |
| Ideal gas from statistical mechanics, Bose and Fermi gases | done |
| Ideal and viscous fluids, linear elasticity | done |
| Flows between walls and layers heated from below: bounds on the dissipation and on the heat transport of turbulent flows, stability against disturbances of any size, growing modes without viscosity, the equations of Lorenz; linear waves and instabilities of interfaces | done |
| Flows between walls: the best constants of these bounds, the critical Reynolds number of Poiseuille's flow, existence of growing modes, rigid walls in the onset of convection, waves on interfaces from the nonlinear equations with a free boundary, Kolmogorov's law for the third moment | later |
| Fluids on a rotating planet: the rotating frame, geostrophic flow, Ekman's layers, waves of rotation, potential vorticity and Rossby's adjustment, Eady's instability, criteria of stability, conservation of energy and enstrophy in two dimensions | done |
| Fluids on a rotating planet: derivation of the beta plane and of the quasi-geostrophic equations, Ekman pumping, the approach to the adjusted state, Charney's problem, waves at the equator, Ertel's theorem, spectra of the energy from Fourier modes | later |
| Heat conduction, second law in continuous media | done |
| Finite-dimensional quantum mechanics | done |
| Angular momentum, perturbation theory (finite dimension) | done |
| Slowly changing Hamiltonians: adiabatic theorem, Berry's phase as a flux of the curvature, degenerate levels (Wilczek and Zee), transitions between two levels (Landau and Zener) | done |
| Slowly changing Hamiltonians: errors of higher order for smooth switching, transitions between more than two levels or for a nonlinear change, infinite-dimensional spaces | later |
| Quantum harmonic oscillator | done |
| Hydrogen atom: self-adjointness, stability, ground state, energy levels, virial theorem | done |
| Hydrogen atom: completeness of the energy levels, continuous spectrum, Runge–Lenz vector | later |
| Atoms and molecules: vector and tensor operators, theorem of Wigner and Eckart, selection rules, lifetime of `2p` in the dipole approximation; Landé's factor, levels of Breit and Rabi, Stark effect of hydrogen; London's dispersion force, trial states for `H₂⁺`, rotation of diatomic molecules, the potential of Morse | done |
| Atoms and molecules: Clebsch–Gordan coefficients, unbounded vector operators, resonances of an atom in an electric field, the exact coefficient of the attraction of two hydrogen atoms, retardation (Casimir and Polder), the approximation of Born and Oppenheimer with its error, the molecule `H₂`, completeness of the levels of the rotor and of the potential of Morse | later |
| Cold atoms and trapped ions: force of a beam of light, Doppler limit of cooling, dark states; interaction at contact, Feshbach resonances with two channels, Efimov's number for three bosons at the resonance and the geometric series of energies of the hyperradial equation; the traps of Penning and Paul, with the first boundary of stability for a square wave; ground state energy and photons of Dicke's model, the term `A²`; the lobes of the Mott insulator in Gutzwiller's approximation | done |
| Cold atoms and trapped ions: cooling with several ground states, the accumulation in a dark state as a process in time; two atoms in a trap, the Hamiltonian of three atoms as a self-adjoint operator with its eigenvalues, Efimov's effect for forces of finite range and at a finite scattering length; the full diagram of stability of Paul's trap, crystals of ions; Dicke's model at positive temperature and its excitations; the Mott insulator of the Bose–Hubbard model itself | later |
| Many electrons with repulsion: theorem of Hohenberg and Kohn, functionals of Levy and Lieb, Hartree and Fock with Koopmans' theorem and Lieb's variational principle, for finitely many one-particle states; exchange, screening and plasma oscillations of the electron gas; the atom of Thomas and Fermi; a bound for helium | done |
| Many electrons: the Hamiltonian of atoms on `L²` and the existence of ground states, existence of the atom of Thomas and Fermi, molecules (Teller's theorem), stability of matter, correlation energy, the scheme of Kohn and Sham, Wigner's crystal, the limit of heavy atoms (Lieb and Simon) | later |
| One dimension: scattering, tunnelling through any barrier, box, square well, weak binding, two attracting points | done |
| One dimension: motion of wave packets, resonances, the prefactor of the tunnelling probability, self-adjoint Hamiltonians with wells and point interactions | later |
| Scattering by a potential of finite range in space: phase shift of the s-wave, scattering length and effective range, weakly bound states, number of bound states and Levinson's theorem, Wigner's bound, resonances; equation of Lippmann and Schwinger, amplitude, optical theorem, Born's approximation | done |
| Scattering in space: higher angular momenta and the completeness of the partial waves, the amplitude at low energy from the scattering length, Coulomb scattering, existence of the scattering waves for strong potentials, wave operators and the S-matrix | later |

## Graduate level

| Subject | Status | Mathematics needed first |
|---|---|---|
| Curvature, Einstein's equation, Schwarzschild metric (in one chart) | done | |
| The same on manifolds | later | metrics of indefinite signature on manifolds |
| Cosmology and orbits around black holes | done | |
| Classical tests of general relativity: deflection of light, capture and shadow, perihelion, Shapiro's delay, geodetic precession; gravitational lenses: point mass, isothermal sphere, Fermat's principle; Sagnac's effect | done | |
| Deflection close to the photon sphere (logarithm), frame dragging, the odd number of images, wave optics of lenses, the thin lens from the geodesics of an extended mass | later | degree theory for the number of images |
| Early universe: horizons, flatness, a scalar field that drives inflation and its attractor, exact inflation, no-hair theorem for isotropic universes, temperature of the neutrino background | done | |
| Growth of structure in Newton's gravity: Jeans' instability, perturbations of spherical shells with dust, radiation or a cosmological constant, spherical collapse | done | |
| Quantum fluctuations of a free field and of gravitational waves in a given expanding universe: spectra for exponential and power-law inflation, freezing of long waves, conformal coupling, creation of particles | done | |
| The hot universe: law of mass action, recombination in equilibrium, last scattering, freeze-out of reactions and of relic particles, the neutron fraction and helium, Sakharov's conditions | done | |
| Recombination through the excited states (Peebles) and the thickness of the last scattering; the network of nuclear reactions and the time at which deuterium survives; the excited states of atoms in a plasma; baryogenesis in a field theory | later | |
| Perturbations of the density and of the curvature of an expanding universe in the longitudinal gauge, coupled to the field that drives inflation or to a fluid; their spectrum in power-law inflation and the ratio of gravitational waves; dust, radiation and the transition between them; anisotropic universes of Bianchi's type I | done | |
| Other gauges, vector perturbations, the action of the perturbations from the action of gravity, slow roll with other potentials, several fluids, the spectrum of the background light; the other Bianchi types | later | second order of the action of gravity; Boltzmann equation of the light |
| Einstein's equation from the Einstein–Hilbert action | done | |
| That this action is the only possible one (Lovelock's theorem) | later | |
| Birkhoff's theorem; gravitational waves: linearized gravity, plane waves, polarizations, effect on matter, exact waves | done | |
| Structure of stars: hydrostatic equilibrium, virial theorem, polytropes, a maximum mass of white dwarfs; relativistic stars and Buchdahl's bound | done | |
| Stars: the sharp constant of the maximum mass (Chandrasekhar), existence of stars for a given equation of state, stability, a maximum mass of neutron stars | later | comparison theorems for the equation of Lane and Emden |
| Light in atmospheres and stars: spectral lines, scattering atmospheres, Milne's problem, Eddington's approximation, clouds, the curve of growth, Eddington's limit and standard model, convection, greenhouse effect, ice and climate | done | |
| Light in atmospheres and stars: layers of finite thickness, Hopf's function in closed form, opacity that depends on the frequency, scattering that depends on the angle, diffusion of radiation from the equation of transfer, sources of the energy of stars | later | |
| Electromagnetic field in curved spacetime, charged black holes and their uniqueness, horizons, mechanics and thermodynamics of black holes, response of an accelerated detector (Unruh) | done | |
| Rotating black holes, maximal extensions, singularity theorems, Hawking's area theorem; emission of gravitational waves (quadrupole formula) and their energy | later | causal structure of Lorentzian manifolds |
| Hawking's temperature from the light of a falling body and the spectrum of a mirror in two dimensions, with inputs that are named there | done | |
| Quantum fields in curved spacetime: Hawking's radiation from the field equation, scattering outside the horizon, the generalized second law | later | quantization on globally hyperbolic spacetimes |
| Classical Yang–Mills theory with matrix gauge groups | done | |
| Kinks, instantons and monopoles as classical fields: Bogomolny's bound, the kinks of the quartic and the sine-Gordon potential, their collisions, the breather, Derrick's theorem, the zero mode of Jackiw and Rebbi; self-dual fields, the instanton, 't Hooft's solutions with many centres, the vacuum angle in the dilute gas; the monopole of Prasad and Sommerfield | done | the field equations, the energies and the dilute gas are inputs |
| Kinks, instantons and monopoles: the charge is an integer for every field of finite action, all self-dual fields (Atiyah, Drinfeld, Hitchin, Manin), the determinant of the fluctuations, vortices with gauge fields, monopoles with a Higgs potential, dyons, the fermion number of a kink, quantum corrections to masses | later | degree of maps between spheres; regularized determinants |
| Unbounded observables, existence of the time evolution (Stone's theorem) | done | |
| Continuous spectra, measurement of position and momentum, free particle on a line | done | |
| Several commuting observables, particles in three dimensions | later | joint spectral measures |
| Second quantization, the free scalar field | done | |
| The free electromagnetic field, the space of `n` particles in Fock space | later | |
| Phase transition of the Ising model in two, three and more dimensions | done | |
| Ising model: decay of correlations up to the critical temperature, lower bound for the magnetization, divergence of the susceptibility | done | |
| Ising model: continuity of the magnetization at the critical temperature in three dimensions | later | states of the infinite lattice; the infrared bound is proved on the torus |
| Ising model in two dimensions: the spontaneous magnetization sets in at Onsager's critical coupling `½ log (1 + √2)` | done | |
| Ising model in two dimensions: formula for the spontaneous magnetization (Yang) | later | determinants of Toeplitz matrices |
| Classical spins with a continuous symmetry (plane rotators, Heisenberg's magnet): Gaussian domination and the infrared bound, order and spontaneous magnetization in three and more dimensions, bound by a power for the correlations in one and two dimensions | done | |
| Classical spins with a continuous symmetry: states of the infinite lattice, exponential decay at high temperature, the phase of Kosterlitz and Thouless, spin waves at low temperature | later | |
| Renormalization group: exact decimation of the Ising chain and of a hierarchical lattice with its critical exponent, laws of scaling, Rushbrooke's inequality, the central limit theorem as a fixed point, the flows of Wilson and Fisher and of Kosterlitz and Thouless | done | |
| Renormalization group: the flow equations from the models (perturbation theory with a cutoff), the magnetic exponents and the free energy of hierarchical lattices, uniqueness of their critical point, Dyson's hierarchical model, critical exponents of the Ising model in two dimensions | later | |
| Percolation: monotonicity, zero-one law, inequality of Harris, formula of Russo, the exact solution on trees, two phases on the lattice in two and more dimensions, sharpness of the transition | done | |
| Contact process on finite graphs: certain extinction, monotonicity, the time to extinction on the complete graph below and above the threshold | done | |
| Abelian sandpiles: independence of the order of topplings, the recurrent configurations and their number, the stationary state, Dhar's formula, mean sizes of avalanches in a box, all avalanches in one dimension, the duration of avalanches in the directed model, burning test, spanning trees | done | |
| Abelian sandpiles: the distribution of the sizes of avalanches (exponent 4/3 in the directed model, the exponents in two dimensions), height probabilities, waves of topplings, the relation to the Potts model, infinite systems; sandpiles with a critical slope, forest fires | later | |
| Random reactions: the law of mass action and the mean-field equation of the contact process as limits of large systems (Kurtz), stationary distributions of complex balanced networks, exact mean and covariance for reactions of single molecules, the epidemic of Kermack and McKendrick | done | |
| Random reactions: networks without a conserved mass, the largest deviation during a time interval, the central limit theorem for the fluctuations, the time to rare events | later | infinitely many states; martingale inequalities |
| Percolation: the critical probability one half of the square lattice (Kesten), uniqueness of the infinite cluster, percolation of sites, no infinite cluster at the critical probability (in dimensions 3 to 10 this was open until OpenAI published [proofs with a Lean formalization](https://github.com/openai/math/blob/main/lean/docs/213.md) in October 2026; we have not checked them) | later | |
| Contact process on infinite graphs and its critical rate, duality; directed percolation | later | |
| Gibbs measures on the infinite lattice | later | |
| Brownian motion on a line: Langevin equation, Einstein's relation, diffusion as the limit of random walks | done | |
| Langevin's equation from a particle coupled to a bath of oscillators; exponential decay and Fermi's golden rule from the Schrödinger equation | done | |
| The same for forces that are not linear and for whole paths, quantum baths, a general system weakly coupled to a bath (Davies) | later | |
| Electrons in solids: Bloch's theorem, energy bands, graphene, the electron gas at low temperature; Peierls's instability of a chain, the response to a static potential with Lindhard's function, Stoner's criterion | done | |
| Electrons in solids: solitons of the dimerized chain, the energy of localized spins in second order and its dependence on the distance, spin waves of a metal | later | |
| Conduction in metals: the Boltzmann equation with a relaxation time, Drude's law, Hall effect, several kinds of carriers, holes, the conductivity of a band, the laws of Matthiessen and of Wiedemann and Franz, Mott's formula; magnetism of the orbital motion: theorem of Bohr and van Leeuwen, period and quantization of orbits, Landau's diamagnetism, oscillations of de Haas and van Alphen in the plane | done | |
| Conduction in metals: a collision integral with impurities and phonons (the temperature dependence of the resistance), the Hall conductivity of a general band, open orbits, magnetic breakdown; oscillations of de Haas and van Alphen in three dimensions and at finite temperature, oscillations of the resistance (Shubnikov, de Haas) | later | |
| Electrons and lattice vibrations: localized electrons and their attraction through the lattice, Franck–Condon factors, emission without recoil at zero temperature, bounds for the polarons of Fröhlich and of Holstein, Pekar's functional, loss of coherence without transitions | done | |
| Electrons and lattice vibrations: the theorem of Lieb and Thomas on strong coupling, the minimizer of Pekar's functional, the functional integrals of Feynman and of Donsker and Varadhan, infinitely many modes, spectral lines at positive temperature, the attraction between the electrons of a metal | later | |
| Semiconductors: mass action, donors and acceptors, freeze-out, effective-mass atoms; the p–n junction with existence, uniqueness and the error of the depletion approximation, Shockley's diode, the junction transistor; Planck's law with a chemical potential, the condition for a laser, the solar cell in detailed balance with the bounds of Carnot and of Shockley and Queisser | done | |
| Semiconductors: the equations of drift and diffusion with a current (existence, the error of quasi-equilibrium), recombination through defects (Shockley, Read, Hall), contacts of metal and semiconductor, field-effect transistors, quantum wells, the effective-mass equation from the Schrödinger equation of a crystal, cells with several gaps | later | |
| Density of states of a crystal from its bands, for large crystals; spectrum of Hill's operator on `L²` | later | |
| Quantum spins on a lattice: spin waves, absence of order in one and two dimensions (Mermin and Wagner), theorems of Marshall, of Lieb and Mattis, and of Lieb, Schultz and Mattis, the AKLT chain: ground states on the ring and on the open chain, gap, string order, edge spins; a criterion on short rings for a gap at every length, with spin ladders and dimerized chains for weak coupling | done | |
| Quantum spins on a lattice: sublattices of different size, order in three dimensions (Dyson, Lieb and Simon), stability of the AKLT gap and the topological phase around it, the gap of Heisenberg's chain of spin 1 (open until OpenAI published a computer-assisted proof in October 2026; [S. Lu](https://arxiv.org/abs/2611.11049) states a verification, a better bound and a Lean formalization; we have not checked it; the reduction to two short rings is proved here in `QuantumSpins/WeaklyCoupled/Ring.lean`, the numerical part is not), the same criterion in two dimensions | later | reflection positivity |
| Hubbard model: superexchange and Mott's gap with bounds, Nagaoka's theorem for one hole at infinite repulsion, Lieb's theorems on the ground state, ferromagnetism in a flat band (Mielke, Tasaki), Yang's η pairs, no ferromagnetism on an open chain (Lieb, Mattis) | done | |
| Kondo effect: spin of the ground state of a chain with a magnetic impurity (Mattis), Kondo's logarithm in second order, flow of the coupling and Kondo temperature, minimum of the resistance, exchange from Anderson's impurity | done | the flow equation and the formula for the resistance are inputs |
| Motion of the magnetization: exact solutions for one moment with field and spin torque, the astroid, Kittel's resonance; domain walls, Walker's solution and breakdown, chiral walls; skyrmions: the bound of Belavin and Polyakov, topological protection, Derrick's argument, critical coupling, Thiele's equation, motion with a current, the emergent field; linear spin waves; Brown's equation and the law of Arrhenius | done | the equation of motion, the energy, the torques and the noise are inputs |
| Motion of the magnetization: the stray field from Maxwell's equations, integer charge of every smooth field that is uniform far away, stability of skyrmions and of moving walls, existence for a general field, Brown's equation from the noise, pinning, textures that move with a current for `β ≠ α` | later | |
| Kondo effect: the limit of a long chain and the compensation below the Kondo temperature, the flow equation from the Hamiltonian, exchange from Anderson's impurity in a whole band, several impurities | later | Bethe ansatz or renormalization with control of the errors |
| Hubbard model: ferromagnetism in bands that are nearly flat, sublattices of different size, which lattices the hole connects, large finite repulsion instead of infinite, the exact solution of the chain (Lieb and Wu), d-wave superconductivity | later | Bethe ansatz for the chain; the last point is open |
| Landau levels, their number of states and Hall current, electrons on a lattice in a magnetic field (Hofstadter), the filled level and Laughlin's states | done | |
| Landau levels: completeness in `L²`, their Chern number, disorder and edges, model interactions for Laughlin's states | later | |
| Relativistic electron: Dirac equation, its plane waves, the magnetic moment `g = 2` (corrections: see Radiative corrections), bound states and fine structure of the hydrogen atom | done | |
| Dirac equation: all bound states of the hydrogen atom, self-adjointness, uniqueness of the gamma matrices (Pauli's theorem) | later | completeness of the spinor harmonics; the unbounded Dirac operator; irreducible representations of the Clifford algebra |
| Fokker–Planck equation from the Langevin equation, in a potential and in any dimension; limit of strong friction | done | |
| Exponential relaxation to equilibrium in convex potentials (strong friction); mean first passage times of jump processes, Arrhenius' law; Kramers' formula from the backward equation | done | |
| Relaxation with inertia and Kramers' turnover, the passage time of the diffusion itself, distribution of the escape time, several dimensions, forces that are not Lipschitz continuous, noise that depends on the state | later | Itô's integral, stopping times, spectral gaps |
| Active matter and molecular motors: run-and-tumble and active Brownian particles, noise with a memory, ratchets, Parrondo's games, motor cycles, the scallop theorem and the swimmer of three spheres, phase separation by motility, the critical mass in the model of Keller and Segel | done | the equations of motion are inputs |
| Active matter: equations for the density from many interacting particles, flocking, active fluids, swimmers from the Stokes equations, solutions of the Keller–Segel equations below the critical mass | later | propagation of chaos; parabolic equations |
| Linear response: Kubo formula, fluctuation–dissipation theorem, Onsager reciprocity (finite dimension) | done | |
| Linear response of infinite systems, transport coefficients | later | infinite-volume limits, KMS states |
| Periodically driven quantum systems: Floquet's theorem, Rabi's formula, the averaged Hamiltonian and its first correction, dynamical localization, exponentially small absorption of fast drives, an effective Hamiltonian for exponentially long times, no time crystal in the ground state; the inverted pendulum stabilized by shaking | done | |
| Periodically driven quantum systems: topological bands made by driving, stability of a time crystal with disorder or for exponentially long times | later | many-body localization; order of the effective Hamiltonian at positive temperature |
| Lattice vibrations and the heat capacity of solids, also without periodicity (one displacement component per site) | done | |
| Three polarizations, quantum theory of the whole crystal, anharmonic effects | later | second quantization |
| Balance laws of continuum mechanics from Newton's equations for many particles, for averaged fields | done | |
| Linear elasticity as the continuum limit of a lattice of masses and springs | done | |
| Strength of solids: surface waves, dislocations and the forces between them, ideal strength, the chain of Frenkel and Kontorova in the continuum limit, cracks in shear with the criteria of Griffith and Rice, round holes, buckling, columns and beams, point force, hollow sphere, torsion | done | |
| Strength of solids: cracks under tension, elliptic holes, barrier of Peierls and Nabarro, moving edge dislocations, Greenhill's constant from a Bessel function, uniqueness for a body with loads on its surface, plastic flow | later | |
| Nonlinear elasticity from a lattice (Cauchy–Born rule), several atoms in a cell | later | stability of lattices |
| Vlasov equation as the mean-field limit of Newton's equations, for smooth forces | done | |
| The same for the forces of Coulomb and Newton; the nonlinear Vlasov–Poisson equation | later | estimates for singular forces |
| Boltzmann equation as a postulate: collision invariants, H-theorem, Euler's equations for its moments, viscosity to first order | done | |
| Linear Boltzmann equation from Newton's equations for a particle among randomly placed fixed spheres (Lorentz gas, Gallavotti's theorem) | done | |
| Lorentz gas: convergence for almost every configuration, growth of the mean square displacement | later | |
| Boltzmann equation: existence of solutions, hydrodynamic limit, viscosity from the collision operator | later | the linearized collision operator |
| Motion of many hard spheres: existence for almost every initial state (Alexander's theorem), Liouville's theorem | done | |
| Rate of collisions of hard spheres and the hierarchy of correlation functions (BBGKY), in weak form | done | |
| Real gases and liquids in equilibrium: second virial coefficient with an error bound, hard rods, van der Waals' transition for an attraction of infinite range, correlation functions, Percus–Yevick approximation for hard spheres | done | |
| Real gases and liquids: limit of the free energy for general potentials, higher virial coefficients and convergence of the expansion, correlation functions in infinite volume, attraction of a finite range as the range grows, crystals and melting, surface tension | later | |
| Boltzmann equation from the dynamics of hard spheres for short times (Lanford's theorem) | later | bounds for the iterated hierarchy, convergence of its terms |
| Bound for the number of collisions of `N` spheres (Burago, Ferleger, Kononenko) | later | |
| Electrons in quasicrystals: the Cantor spectrum of the Fibonacci Hamiltonian | later | spectral theory of infinite systems |
| Superconductivity: Ginzburg–Landau theory, London's equation and the Meissner effect, flux quantization, upper critical field, Josephson effect | done | |
| Superconductivity: vortex lattice and lower critical field, error of the London limit, smoothness of stationary states, stability when the field varies too | later | elliptic regularity |
| BCS theory: pairing Hamiltonian, mean-field bound, gap equation, critical temperature, coefficients of Ginzburg and Landau for a homogeneous superconductor | done | |
| BCS theory: exactness of the mean-field free energy for many pairs, gradient term of Ginzburg and Landau, off-diagonal long-range order | later | |
| Reciprocal relations for classical jump processes near equilibrium; Onsager and Machlup's weight of paths, from the discretized equation of motion | done | |
| Reciprocal relations in a magnetic field (Casimir); a measure on the space of paths, small noise (Freidlin and Wentzell) | later | measures on path spaces |
| Exact solution of the Ising model in two dimensions (Onsager): free energy, duality, divergence of the specific heat | done | |
| Bose–Einstein condensation of the ideal gas in the limit of a large box, long-range order; Bogoliubov's spectrum, Landau's criterion for superfluidity | done | |
| Interacting Bose gas: the equation of Hartree from the Schrödinger equation of `N` bosons on finitely many sites, self-trapping; equation of Gross and Pitaevskii: ideal fluid, quantized circulation, solitons, small oscillations | done | |
| Interacting Bose gas: Bogoliubov's Hamiltonian from the gas, the equation of Gross and Pitaevskii from the gas in the continuum (scattering length), density in the core of a vortex, condensation in traps | later | second quantization |
| Quantum particles on a line: the Luttinger liquid (density waves as bosons, Kronig's identity, one velocity, spin and charge, power laws, a wire between leads, a weak impurity to lowest order); the gases of Girardeau, Lieb and Liniger, Sutherland and Calogero, uniqueness of the solutions of Bethe's equations | done | the linear dispersion, the Gaussian average of the phase and the formula for the one-particle function are inputs |
| Quantum particles on a line: the fermion field from the density waves (bosonization), completeness of the density waves, the lowest energy with an interaction, Kubo's formula for the wire, an impurity beyond the lowest order; completeness and norm of Bethe's states, their ground state, the thermodynamics of Yang and Yang, excited states of the gases of Sutherland and Calogero | later | operators on a Hilbert space that are not bounded |
| Other lattice models | later | infinite-volume limits |

## Current research

Finite-dimensional subjects come first, because Mathlib already has the mathematics for them.

| Subject | Goals | Status |
|---|---|---|
| Quantum foundations | Bell's theorem, Tsirelson's bound, contextuality | done |
| Quantum information | general form of quantum channels, teleportation, error correction, data processing inequality, Holevo's bound; then Naimark's theorem, channel capacities | first part done |
| Precision of measurements | Cramér–Rao bound, quantum Fisher information, separable and entangled probes, spin squeezing, two states under dephasing, energy and time, interferometers, free mass; thermometers, speed limits and thermodynamic length from the classical Fisher information | done |
| | attainability for many copies (maximum likelihood), several parameters, joint measurements of copies, the best state under dephasing, infinite-dimensional state spaces, other monotone metrics, control on curved spaces of parameters | later |
| Information thermodynamics | second law with quantum feedback, cost of measurement and erasure, information flow between two systems, thermodynamic uncertainty relation, speed limit | done |
| | general causal networks; trajectories for rates that depend on time; quantum jump processes | later |
| Fluctuation theorems | Jarzynski, Crooks, Landauer, Maxwell's demon | done |
| Quantum entropy | relative entropy, strong subadditivity, quantum Landauer principle | done |
| Equilibration of isolated quantum systems | equilibration at almost all times, also of subsystems, recurrence, typicality of pure states, thermalization of eigenstates as a condition, Mazur's bound | done |
| | how long equilibration takes, exponential concentration (Lévy), thermalization of the eigenstates of a concrete model, many-body localization | later |
| Random matrices and quantum chaos | the Gaussian ensembles with and without time reversal symmetry, the distance of two levels, no degeneracies, the semicircle law, independent levels, mean and variance of the conductance of a chaotic cavity, weak localization, shot noise, resonance widths (Porter and Thomas), matrix elements between random eigenvectors | done |
| | the joint density of the eigenvalues, the spacing of the levels of large matrices (sine kernel), the edge of the spectrum, other distributions of the entries, the symplectic ensemble, Brownian motion of the levels (Dyson), the distribution of the conductance and its variance with time reversal symmetry, the conjecture of Bohigas, Giannoni and Schmit | later |
| Chaos and the origin of irreversibility | recurrence and relaxation in the ring of Kac, diffusion from a reversible map, Birkhoff's ergodic theorem for ergodic maps, Zermelo's objection, mixing of the cat map; period doubling, the Lyapunov exponent at `r = 4`, trapping region and steady states of the equations of Lorenz, the standard map | done |
| | general initial densities for the chain of baker's maps, theorem of Li and Yorke, further period doublings and Feigenbaum's constants, the attractor of Lorenz, invariant curves (Kolmogorov, Arnold and Moser), billiards, the quantum kicked rotor | later |
| Integrable systems | Lax pairs; the open Toda chain with its scattering and conserved quantities in involution, the system of Calogero and Moser; the equation of Korteweg and de Vries: solitary waves, conservation laws, Lax pair, collision of two solitons | done |
| | theorem of Liouville and Arnold, inverse scattering, many solitons, the periodic Toda chain, quantum integrable systems, derivation of the equation of Korteweg and de Vries from the equations of a fluid | later |
| Topological phases | winding number and edge states of free-fermion chains, Majorana zero modes; Chern numbers and the quantum Hall effect in two dimensions; Thouless's charge pump and the polarization; time reversal symmetry in two dimensions: the invariant of Kane and Mele, edge states of the models of Qi, Wu and Zhang and of Bernevig, Hughes and Zhang | done |
| | Weyl points in three dimensions: magnetic charge, theorem of Nielsen and Ninomiya for two bands, a model with two nodes (Hall effect, Fermi arcs), Landau levels, chiral anomaly, chiral magnetic effect, magnetoconductance, stability | done |
| | Weyl points with more than two bands, with higher charge, with tilted cones, with interactions or disorder; pairs of nodes of electrons with spin and time reversal symmetry | later |
| | the general relation of bulk and edge, topological insulators in three dimensions, the invariant from the Chern number of one spin, disorder without crystal momentum, pumps with interactions or disorder | later |
| Disordered crystals | localization of electrons at strong disorder: fractional moments of the Green function, eigenfunctions, dynamics; Wegner's bound | done |
| | extreme energies, one dimension at any disorder, the infinite lattice, statistics of the levels (Minami), unbounded potentials | later |
| Spin glasses | random energy model with its freezing transition; model of Sherrington and Kirkpatrick: thermodynamic limit, Guerra's bound, high temperature; Nishimori's line and the decoding of messages; frustration | done |
| | the formula of Parisi and bounds with broken replica symmetry, statistics of the weights in the frozen phase, values for typical disorder instead of averages, Gaussian couplings on Nishimori's line, spin glasses with short range (whether they order in three dimensions is open) | later |
| Glassy dynamics | Bouchaud's trap model: distribution of the waiting times and glass transition, aging below it and none above it, the depth of the occupied trap, number of jumps and subdiffusion, finite systems; kinetically constrained models (the East model: slower than Arrhenius' law and yet no transition; frozen clusters on trees); the schematic mode-coupling equation; cooling at a finite rate | done |
| | the trap model as the limit of a finite system on shorter times, and from the dynamics of the random energy model (Ben Arous, Bovier and Gayrard); violation of the fluctuation–dissipation theorem; the exact asymptotics of the East model, kinetic constraints on lattices in two and three dimensions; the two power laws near the plateau of the mode-coupling equation and its derivation from a spin glass with couplings of infinite range. Whether a liquid in two or three dimensions has a glass transition in equilibrium is open; for two dimensions see the [simulations of 2026](https://doi.org/10.1073/pnas.2612355123) | later |
| Many-body systems | Lieb–Robinson bounds, decay of correlations in gapped systems; then degenerate ground states, area laws | first part done |
| Particle physics | charges of the Standard Model and the cancellation of its anomalies, masses from the Higgs field, mixing of quarks from their mass matrices and of neutrinos, CP violation, oscillations in matter, solar neutrinos and the crossing of their levels, light neutrinos; quark model of hadrons, spin forces between quarks; mixing and decay of neutral mesons; running couplings at one loop, SU(5) | done |
| | CP violation in decays, two loops and thresholds, breaking of SU(5) and the decay of the proton; the beta function of non-abelian gauge theories needs their quantization | later |
| Nuclear physics | alpha decay (exponent and law of Geiger and Nuttall), the deuteron as a square well, liquid drop, magic numbers | done |
| | the exponential law of alpha decay from the wave equation, stability of the sphere against fission (Bohr and Wheeler), pairing, deformed nuclei, chain reactions; nuclear forces from quarks | later |
| Decays and collisions of particles | lowest order: sums over spins, decay of the muon with the spectrum of the electron, decay of the pion, `e⁺e⁻ → μ⁺μ⁻`, the ratio `R` and the number of colours; Compton, Møller and Bhabha scattering, polarized muons and the violation of parity, scattering of neutrinos by electrons with W and Z bosons, the longer life of moving particles; decays of the W, Z and Higgs bosons and of the top quark, the Z resonance and the number of light neutrinos, limits from the conservation of probability | done |
| | the golden rule and the amplitudes from quantum field theory, the equivalence theorem, decays of the Higgs boson through loops, pair annihilation and bremsstrahlung, decays in flight into three particles | later |
| Chiral symmetry | the linear and the nonlinear sigma model, the scattering of two pions at low energy, masses of the light mesons and quarks, the model of Nambu and Jona-Lasinio with a quark mass and at a temperature, the relation of Goldberger and Treiman; the number of Goldstone modes without Lorentz invariance | done |
| | loops of pions and chiral perturbation theory, the anomaly and `π⁰ → γγ`, Skyrme's solitons, the mass of `η′`, Goldstone's theorem for a quantum field | later |
| Radiative corrections | the vertex of the electron with one loop, its form factors, the anomalous magnetic moment `α/2π`, contributions of heavy vector bosons; the polarization of the vacuum: renormalization and running of the charge, beta function, decoupling, Landau's scale, unitarity and the dispersion relation, Uehling's potential and its shift of the levels of hydrogen; the self-energy of the electron: shift of the mass, propagator, the identities of Ward and Takahashi; soft photons: infrared divergence and its cancellation in one order and one frame, the coherent state of a current that jumps; the coefficient of the logarithm in the Lamb shift | done |
| | the Lamb shift with Bethe's logarithm and the relativistic part, the cancellation of infrared divergences in every frame and in all orders, the self-energy above the threshold, the part of the quarks in the running of `α`, terms of order `α²` | later |
| Quarks and gluons in the proton | the two structure functions, the parton model with its cross section, Callan and Gross's relation, sum rules; the rate of `q → q g` from the amplitude; the evolution of the densities with its moments, existence and uniqueness of its solutions, the logarithmic violation of scaling, the limit of large scales | done |
| | the parton model and the evolution from quantum field theory (factorization), the branchings of the gluon from their amplitudes, higher orders, masses, transverse momenta, polarized targets, small `x` | later |
| Plasmas | Debye screening, oscillations and waves of a cold plasma, two-stream instability, Landau damping for a Lorentzian distribution, stability of distributions with one maximum; ideal magnetohydrodynamics: frozen-in field, helicity, Alfvén waves | done |
| | damping rate for Maxwell's distribution, the converse of Penrose's criterion, nonlinear Landau damping, resistance and reconnection, stability of confined plasmas (energy principle) | later |
| Open quantum systems | Lindblad equation from evolutions without memory, stationary states, entropy production, relaxation to equilibrium, repeated collisions | done |
| Magnetic resonance and the shape of spectral lines | Bloch's equations, resonance curve and saturation, pulses, echoes with diffusion, images from field gradients, motional narrowing for Gaussian and for jumping frequencies, relaxation by a fluctuating field in second order, second moment of dipolar broadening, dynamical decoupling | done |
| | linearly polarized fields (Bloch and Siegert), the relaxation theory of Wangsness, Bloch and Redfield, the fourth moment and exchange narrowing, spins larger than ½, spin diffusion, fluctuating offsets under pulses | later |
| | weak coupling to a heat bath (Davies), memory, unique stationary states for general jumps | later |
| Systems far from equilibrium | symmetry of the current fluctuations (Gallavotti and Cohen), exclusion processes with their exact stationary states and hydrodynamic limit, phase diagram of the asymmetric exclusion process with open ends | done |
| | shocks of conservation laws, Burgers' equation, growing interfaces (equations of Kardar–Parisi–Zhang and Edwards–Wilkinson) | done |
| | lower large deviation bound, large deviations of density profiles; Burgers' equation as the limit of the asymmetric exclusion process, entropy solutions and their uniqueness; growth with white noise, the exponent `z = 3/2` | later |
| Quantum transport | independent electrons: current from the transmission, thermal and shot noise, distribution of the transferred charge, fluctuation relation, scattering matrix of a chain, resonance of a single level (Breit and Wigner); thermoelectric coefficients, efficiency and greatest power of small engines, and that an engine with Carnot's efficiency has no power | done |
| | the steady state from separate leads, distribution of the net charge at long times, driven conductors, interactions (Coulomb blockade, the Kondo effect in a quantum dot) | later |
| Growth of order in time | Glauber's dynamics of Ising spins; for the chain, critical slowing down, growth of domains, ageing; the voter model on finite graphs and on `ℤ^d` | done |
| | the fraction of spins that were never reversed (Derrida, Hakim and Pasquier), ageing above zero temperature, two and more dimensions, invariant measures of the infinite voter model | later |
| Nucleation and growth of a new phase | barrier of nucleation, also on a wall; the equations of Becker and Döring with a free energy, stationary nucleation and saturation; Smoluchowski's coagulation and gelation; Avrami's law; fronts; the linear regime of spinodal decomposition; coarsening of grains in the mean-field model | done |
| | Zeldovich's factor, existence and large times for the cluster equations of all sizes, fronts of the Fisher equation for every allowed speed, the bound of Kohn and Otto for the equation of Cahn and Hilliard, the selection of the scaling solution of Lifshitz, Slyozov and Wagner, coalescence | later |
| Self-organization | synchronization of oscillators (Adler, Kuramoto), reaction networks with complex balance, Turing's instability, the onset of convection | done |
| | stability of the incoherent state, deficiency zero theorem, nonlinear patterns | later |
| Soft matter | liquid crystals (first-order transition of Maier and Saupe, Onsager's rods, transition of Fréedericksz, energy of defects), polymers (elasticity of chains and rubber, worm-like chain, Flory and Huggins, melting of DNA, the number of self-avoiding walks and Flory's estimate, Rouse's chain at rest and in a shear flow, reptation), electrolytes (Debye and Hückel, Gouy and Chapman, Manning's threshold for one counterion), colloids (depletion attraction, Hamaker's attraction, coagulation by salt), surfaces of liquids (drops, meniscus, soap film between rings, Plateau's instability) | done |
| | uniaxiality of the ordered states, the upper bound for the excluded volume of rods, coexistence of densities in Onsager's theory, smectic and crystalline order; the size of self-avoiding walks, beads that move each other through the solvent (Zimm), the tube of reptation from the motion of many chains; the error of the mean field of Poisson and Boltzmann, existence of the solution between two charged plates, the condensed fraction of many counterions, retarded van der Waals forces; drops among all shapes, the meniscus for every angle, how fast a jet breaks up | later |
| Topological order | toric code: ground states that no local measurement distinguishes, error correction, anyons, topological entanglement entropy | done |
| | combinations of entropies of several regions (Kitaev and Preskill, Levin and Wen), stability of the gap, open boundaries, quantum doubles of other groups, the honeycomb model | later |
| Quantum phase transitions | Ising chain in a transverse field: exact spectrum, gap and degeneracy, order and decay of correlations, singularity of the energy, no transition at positive temperature; the density of defects after a linear change of the field (Kibble and Zurek) | done |
| | value of the order parameter (determinants of Toeplitz matrices), critical exponents of the correlations, continuum limit, correlations after a change of the field | later |
| Lattice gauge theory | gauge invariance, Elitzur's theorem, area law at strong coupling, exact solution in two dimensions, infinite-volume limit for Ising spins | done |
| Fermions on a lattice | free fermions: doubling, Wilson's term, the relation of Ginsparg and Wilson, the overlap operator, its index | done |
| | the theorem of Nielsen and Ninomiya for general lattice actions, locality of the overlap operator, the index and the topological charge of the gauge field, staggered and domain wall fermions | later |
| | perimeter law at weak coupling and the transition without a local order parameter for Ising spins, duality in three dimensions, transfer matrix and the potential between static charges | later |
| Quantum field theory | axioms of Haag and Kastler for the translations, no signals faster than light, the free scalar field as an example; Casimir effect with an exponential cutoff | done |
| | particles from external fields: changes of the frequency of a mode, pairs in a constant electric field (fermions and scalar particles), Klein's paradox and tunnelling in graphene, radiation of moving mirrors | done |
| | oscillating electric fields, the effective Lagrangian of Heisenberg and Euler, particles in expanding universes, the reaction on the external field | later |
| Fields of fermions | anticommutation relations, the free Dirac field with particles and antiparticles, positive energy, locality; spin and statistics for the free scalar and Dirac fields | done |
| | the axioms of Haag and Kastler for the even part of the Dirac field, massless fermions, coupling to an external field, the general theorem on spin and statistics | later |
| | Lorentz covariance, fields smeared in space and time, Wightman and Osterwalder–Schrader axioms, the theorem of Reeh and Schlieder; the modes of Maxwell's equations between plates, other cutoffs | later |

### Beyond the present reach of the project

- **Interacting quantum fields in four dimensions.** In autumn 2026 a construction of pure Yang–Mills theory with a Lean proof, produced by OpenAI, was published. The working group that examined it states that it [proves existence according to the standard problem statements](https://www.kitp.ucsb.edu/sites/default/files/3rd-Statement-About-Quantum-YangMills-Theory_Nov-9.pdf). A [status report of 30 November 2026](https://ncatlab.org/nlab/files/YM-Mass-Gap-Status_2026-11-30.pdf) lists as not shown: a mass gap, uniqueness of the infinite-volume limit, and independence of the choices made in the construction. A proof of our own would be a very large project of its own.
- **The full Standard Model as a quantum theory.** Its classical Lagrangian density and the cancellation of its anomalies are within reach. We do not rely on any claim that the interacting quantum theory has been constructed.
- **An exact solution of the three-dimensional Ising model.** That it has a phase transition is proved here; a closed formula for its free energy is not known. A [preprint of 18 December 2026](https://arxiv.org/abs/2612.31314) claims a solution in a weaker sense, a convergent series whose coefficients are given by finite computations, with a Lean formalization. We have not checked it and have found no independent verification.
- **The Navier–Stokes equations from Newton's equations.** For a dilute gas of hard spheres a [proof was published in 2025](https://arxiv.org/abs/2503.01800); it combines the [Boltzmann equation for long times](https://arxiv.org/abs/2408.07818) with known limits of that equation. The authors state that the first step (Theorem 1 of that paper) has been [formalized in Lean 4](https://github.com/sairmath/boltzmann-derivation) without extra hypotheses; its description gives about 1.67 million lines. We have neither built nor read it, and we know of no formalization of the step to the fluid equations. The result does not cover dense fluids such as water. Here the form of the viscous stress stays a postulate of `FluidDynamics/Viscous/`.
- **Quantum gravity and string theory** as complete theories: open, because there is no agreed definition. Precise parts, such as the laws of black hole mechanics in classical general relativity, are possible.
- **Smooth solutions of the three-dimensional Navier–Stokes equations for all times**: nothing in this project depends on them. In September 2026 OpenAI published a [proof with a Lean formalization](https://openai.com/index/navier-stokes-solution/) that solutions can break down when a smooth external force acts. A [later paper](https://arxiv.org/abs/2610.08144) disputes that the formalization corresponds to the written proof. As of 27 December 2026 we have found neither an independent verification nor a verified answer for the case without an external force.

## Order of work

1. Fill the undergraduate core, connecting neighbouring theories by theorems wherever one follows from another.
2. In parallel, build the missing mathematics for general relativity and for quantum mechanics in infinite dimensions.
3. In parallel, prove results of current research that need only finite dimensions.
