# References

Two kinds of literature are recorded in this project.

- **What a definition or proof follows** is cited in the `## References` section at the top of the Lean file. That is the authoritative place; it is not repeated here.
- **What was consulted to choose goals and to judge the state of a question** is listed below, with how far it was read. An entry here is not an endorsement, and nothing in the Lean code depends on it: every theorem is proved from Mathlib and the postulates of its theory.

"Summary" means that only an abstract, a search result or a report about the text was read. Check the original before relying on such an entry.

## Textbooks used throughout

- L. D. Landau, E. M. Lifshitz, *Course of Theoretical Physics*: *Mechanics*, *The Classical Theory of Fields*, *Quantum Mechanics*, *Statistical Physics*, *Fluid Mechanics*, *Theory of Elasticity*
- J. D. Jackson, *Classical Electrodynamics*
- J. J. Sakurai, *Modern Quantum Mechanics*
- M. E. Peskin, D. V. Schroeder, *An Introduction to Quantum Field Theory*
- J. von Neumann, *Mathematical Foundations of Quantum Mechanics*
- M. A. Nielsen, I. L. Chuang, *Quantum Computation and Quantum Information*
- H. B. Callen, *Thermodynamics and an Introduction to Thermostatistics*
- R. M. Wald, *General Relativity*
- M. Reed, B. Simon, *Methods of Modern Mathematical Physics*
- S. Friedli, Y. Velenik, *Statistical Mechanics of Lattice Systems*

## Consulted for planning

### Ising model

| Source | Used for | Read |
|---|---|---|
| J. Li, Y. Li, Y. Qi, H.-Y. Sun, *An exact solution to the three-dimensional Ising model: the arithmetic construction*, [arXiv:2612.31314](https://arxiv.org/abs/2612.31314) (2026) | Status of exact solutions in three dimensions. Claims a convergent series, with a Lean formalization; not checked by us | in part, 27 Dec 2026 |
| H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*, [arXiv:1502.03050](https://arxiv.org/abs/1502.03050), Commun. Math. Phys. 343 (2016) | Proof of the decay of correlations up to the critical temperature and of the lower bound for the magnetization | the part on the Ising model, 28 Dec 2026 |
| H. Duminil-Copin, *Lectures on the Ising and Potts models on the hypercubic lattice*, [arXiv:1707.00520](https://arxiv.org/abs/1707.00520) | The same | summary |

Another Lean 4 project on the Ising model exists ([project page](https://phasetr.github.io/ising-model/)). Its code was neither read nor used.

### Order with a continuous symmetry

| Source | Used for | Read |
|---|---|---|
| J. Fröhlich, B. Simon, T. Spencer, *Infrared bounds, phase transitions and continuous symmetry breaking*, [Commun. Math. Phys. 50, 79 (1976)](https://doi.org/10.1007/BF01608557); J. Fröhlich, R. Israel, E. H. Lieb, B. Simon, *Phase transitions and reflection positivity. I. General theory and long range lattice models*, [Commun. Math. Phys. 62, 1 (1978)](https://doi.org/10.1007/BF01940327) | Gaussian domination, the infrared bound, order in three dimensions: `StatisticalMechanics/VectorSpins/` | bibliographic data only |
| R. B. Griffiths, *Spontaneous Magnetization in Idealized Ferromagnets*, [Phys. Rev. 152, 240 (1966)](https://doi.org/10.1103/PhysRev.152.240) | From order to a spontaneous magnetization | bibliographic data only |
| O. A. McBryan, T. Spencer, *On the decay of correlations in SO(n)-symmetric ferromagnets*, [Commun. Math. Phys. 53, 299 (1977)](https://doi.org/10.1007/BF01609854); N. D. Mermin, *Absence of Ordering in Certain Classical Systems*, [J. Math. Phys. 8, 1061 (1967)](https://doi.org/10.1063/1.1705316) | No order in one and two dimensions | bibliographic data only |
| F. J. Dyson, E. H. Lieb, B. Simon, *Phase transitions in quantum spin systems with isotropic and nonisotropic interactions*, [J. Stat. Phys. 18, 335 (1978)](https://doi.org/10.1007/BF01106729) | The quantum case, which is not covered | bibliographic data only |

### Renormalization group

| Source | Used for | Read |
|---|---|---|
| L. P. Kadanoff, *Scaling laws for Ising models near T_c*, [Physics Physique Fizika 2, 263 (1966)](https://doi.org/10.1103/PhysicsPhysiqueFizika.2.263) | Blocks of spins: `StatisticalMechanics/RenormalizationGroup/` | bibliographic data only |
| K. G. Wilson, *Renormalization group and critical phenomena. I. Renormalization group and the Kadanoff scaling picture*, [Phys. Rev. B 4, 3174 (1971)](https://doi.org/10.1103/PhysRevB.4.3174) | The idea of fixed points and their eigenvalues | bibliographic data only |
| K. G. Wilson, M. E. Fisher, *Critical exponents in 3.99 dimensions*, [Phys. Rev. Lett. 28, 240 (1972)](https://doi.org/10.1103/PhysRevLett.28.240) | The flow near four dimensions, an input | bibliographic data only |
| A. N. Berker, S. Ostlund, *Renormalisation-group calculations of finite systems: order parameter and specific heat for epitaxial ordering*, [J. Phys. C: Solid State Phys. 12, 4961 (1979)](https://doi.org/10.1088/0022-3719/12/22/035) | The hierarchical lattice | bibliographic data only |
| R. B. Griffiths, M. Kaufman, *Spin systems on hierarchical lattices. Introduction and thermodynamic limit*, [Phys. Rev. B 26, 5022 (1982)](https://doi.org/10.1103/PhysRevB.26.5022) | The same | bibliographic data only |
| B. Widom, *Equation of state in the neighborhood of the critical point*, [J. Chem. Phys. 43, 3898 (1965)](https://doi.org/10.1063/1.1696618) | Homogeneity of the free energy | bibliographic data only |
| G. S. Rushbrooke, *On the thermodynamics of the critical region for the Ising problem*, [J. Chem. Phys. 39, 842 (1963)](https://doi.org/10.1063/1.1734338) | The inequality between exponents | bibliographic data only |
| J. M. Kosterlitz, *The critical properties of the two-dimensional xy model*, [J. Phys. C: Solid State Phys. 7, 1046 (1974)](https://doi.org/10.1088/0022-3719/7/6/005) | The flow of stiffness and vortices, an input | bibliographic data only |
| D. R. Nelson, J. M. Kosterlitz, *Universal jump in the superfluid density of two-dimensional superfluids*, [Phys. Rev. Lett. 39, 1201 (1977)](https://doi.org/10.1103/PhysRevLett.39.1201) | The universal jump | bibliographic data only |

### Percolation and the contact process

| Source | Used for | Read |
|---|---|---|
| S. R. Broadbent, J. M. Hammersley, *Percolation processes. I. Crystals and mazes*, [Proc. Camb. Philos. Soc. 53, 629 (1957)](https://doi.org/10.1017/S0305004100032680) | The model: `StatisticalMechanics/Percolation/` | bibliographic data only |
| T. E. Harris, *A lower bound for the critical probability in a certain percolation process*, [Proc. Camb. Philos. Soc. 56, 13 (1960)](https://doi.org/10.1017/S0305004100034241) | Correlation of increasing events | bibliographic data only |
| H. Duminil-Copin, V. Tassion, *A new proof of the sharpness of the phase transition for Bernoulli percolation and the Ising model*, [Commun. Math. Phys. 343, 725 (2016)](https://doi.org/10.1007/s00220-015-2480-z) | Sharpness of the transition | bibliographic data only |
| H. Kesten, *The critical probability of bond percolation on the square lattice equals 1/2*, [Commun. Math. Phys. 74, 41 (1980)](https://doi.org/10.1007/BF01197577) | Named as not covered | bibliographic data only |
| T. E. Harris, *Contact interactions on a lattice*, [Ann. Probab. 2, 969 (1974)](https://doi.org/10.1214/aop/1176996493) | The contact process: `StatisticalMechanics/ContactProcess/` | bibliographic data only |

### Quasicrystals and fractal spectra

| Source | Used for | Read |
|---|---|---|
| R. O. Vallejos, R. S. Mendes, L. R. da Silva, C. Tsallis, *Connection between energy-spectrum self-similarity and specific heat log-periodicity*, [arXiv:cond-mat/9803265](https://arxiv.org/abs/cond-mat/9803265) | Heat capacity of a Cantor set spectrum | summary |
| R. O. Vallejos, C. Anteneodo, *Thermodynamical fingerprints of fractal spectra*, [arXiv:cond-mat/9803294](https://arxiv.org/abs/cond-mat/9803294) | The same; the mean over a period is the dimension of the set | summary |
| C. G. Bezerra, E. L. Albuquerque, A. M. Mariz, L. R. da Silva, C. Tsallis, *Spin wave specific heat in quasiperiodic Fibonacci structures*, [arXiv:cond-mat/0102046](https://arxiv.org/abs/cond-mat/0102046) | The same for spin waves | summary |
| M. Baggioli, M. Landry, *Effective Field Theory for Quasicrystals and Phasons Dynamics*, [arXiv:2008.05339](https://arxiv.org/abs/2008.05339), SciPost Phys. 9, 062 (2020) | What the harmonic lattice model leaves out: phasons | summary |
| A. Sütő, *Singular continuous spectrum on a Cantor set of zero Lebesgue measure for the Fibonacci Hamiltonian*, [J. Stat. Phys. 56 (1989)](https://link.springer.com/doi/10.1007/BF01044450) | Possible later goal | summary |
| D. Damanik, A. Gorodetski, W. Yessen, *The Fibonacci Hamiltonian*, [arXiv:1403.7823](https://arxiv.org/abs/1403.7823), Invent. Math. 206 (2016) | The same | summary |

### From particles to continuum equations

| Source | Used for | Read |
|---|---|---|
| G. Gallavotti, *Divergences and the approach to equilibrium in the Lorentz and the wind-tree models*, [Phys. Rev. 185, 308 (1969)](https://doi.org/10.1103/PhysRev.185.308) | Theorem proved in `StatisticalMechanics/LorentzGas/`: a linear Boltzmann equation derived from Newton's equations | bibliographic data only |
| H. Spohn, *The Lorentz process converges to a random flight process*, [Commun. Math. Phys. 60, 277 (1978)](https://doi.org/10.1007/BF01612893) | The same | bibliographic data only |
| C. Boldrighini, L. A. Bunimovich, Y. G. Sinai, *On the Boltzmann equation for the Lorentz gas*, [J. Stat. Phys. 32, 477 (1983)](https://doi.org/10.1007/BF01008951) | The same for almost every configuration of the scatterers | bibliographic data only |
| J. Marklof, A. Strömbergsson, *The Boltzmann–Grad limit of the periodic Lorentz gas*, [Ann. of Math. 174, 225 (2011)](https://doi.org/10.4007/annals.2011.174.1.7) | For periodically placed scatterers the limit is not the linear Boltzmann equation | bibliographic data only |
| R. K. Alexander, *Time evolution for infinitely many hard spheres*, [Commun. Math. Phys. 49, 217 (1976)](https://doi.org/10.1007/BF01608728) | Theorem proved in `StatisticalMechanics/HardSpheres/`, for finitely many spheres: the motion exists for almost all initial states | bibliographic data only |
| D. Burago, S. Ferleger, A. Kononenko, *Uniform estimates on the number of collisions in semi-dispersing billiards*, [Ann. of Math. 147, 695 (1998)](https://doi.org/10.2307/120962) | Bounds for the number of collisions, not formalized | bibliographic data only |
| I. Gallagher, L. Saint-Raymond, B. Texier, *From Newton to Boltzmann: hard spheres and short-range potentials*, [arXiv:1208.5753](https://arxiv.org/abs/1208.5753) | Lanford's theorem: the Boltzmann equation for short times | summary |
| Y. Deng, Z. Hani, X. Ma, *Long time derivation of the Boltzmann equation from hard sphere dynamics*, [arXiv:2408.07818](https://arxiv.org/abs/2408.07818) | The same for as long as the Boltzmann equation has a regular solution. According to its acknowledgements, refereed and accepted in October 2025, and Theorem 1 formalized in Lean 4 | in part (version 4), 28 Dec 2026 |
| Lean 4 formalization of Theorem 1 of that paper, [sairmath/boltzmann-derivation](https://github.com/sairmath/boltzmann-derivation) | Status only. Its description claims no `sorry` and only the standard axioms; not built or read by us, and none of its code is used here | description only |
| Y. Deng, Z. Hani, X. Ma, *Hilbert's sixth problem: derivation of fluid equations via Boltzmann's kinetic theory*, [arXiv:2503.01800](https://arxiv.org/abs/2503.01800) | Compressible Euler and incompressible Navier–Stokes–Fourier equations from hard spheres, on the torus in two and three dimensions | in part, 28 Dec 2026 |
| T. Bodineau, I. Gallagher, L. Saint-Raymond, S. Simonella, *Derivation of the Boltzmann equation from hard-sphere dynamics (after Y. Deng, Z. Hani, and X. Ma)*, [arXiv:2602.04407](https://arxiv.org/abs/2602.04407), Séminaire Bourbaki, exposé 1247 (January 2026) | Exact assumptions of Lanford's theorem and an account of the long-time result | in part, 28 Dec 2026 |
| S. Gao, *Comment on "Hilbert's Sixth Problem: Derivation of Fluid Equations via Boltzmann's Kinetic Theory" by Deng, Hani, and Ma*, [arXiv:2504.06297](https://arxiv.org/abs/2504.06297) | Objection: the dilute limit does not describe dense fluids | summary |
| W. E, P. Ming, *Cauchy–Born rule and the stability of crystalline solids: dynamic problems*, [Acta Math. Appl. Sin. 23 (2007)](https://doi.org/10.1007/s10255-007-0393) | Nonlinear elastic waves from the dynamics of a lattice | summary |
| J. Braun, *Connecting atomistic and continuous models of elastodynamics*, [arXiv:1606.01723](https://arxiv.org/abs/1606.01723) | The same with boundary values and for long times | summary |

### Mixtures and phase equilibrium

| Source | Used for | Read |
|---|---|---|
| J. W. Gibbs, *On the Equilibrium of Heterogeneous Substances*, Trans. Conn. Acad. Arts Sci. 3, 108 and 343 (1875–1878); [abstract, Am. J. Sci. s3-16, 441 (1878)](https://doi.org/10.2475/ajs.s3-16.96.441) | `Thermodynamics/PhaseRule/`, `Thermodynamics/Surfaces/Adsorption.lean` | bibliographic data only |
| J. H. van 't Hoff, *Die Rolle des osmotischen Druckes in der Analogie zwischen Lösungen und Gasen*, [Z. Phys. Chem. 1U, 481 (1887)](https://doi.org/10.1515/zpch-1887-0151) | `Thermodynamics/Mixtures/{Freezing,Osmosis}.lean` | bibliographic data only |
| D. Konowalow, *Ueber die Dampfspannungen der Flüssigkeitsgemische*, [Ann. Phys. 250, 34 (1881)](https://doi.org/10.1002/andp.18812500905) | `Thermodynamics/Mixtures/Azeotrope.lean` | bibliographic data only |
| Lord Rayleigh, *On the distillation of binary mixtures*, [Phil. Mag. 4, 521 (1902)](https://doi.org/10.1080/14786440209462876); M. R. Fenske, *Fractionation of Straight-Run Pennsylvania Gasoline*, [Ind. Eng. Chem. 24, 482 (1932)](https://doi.org/10.1021/ie50269a003) | `Thermodynamics/Mixtures/Distillation.lean` | bibliographic data only |
| J. H. Hildebrand, *Solubility. XII. Regular Solutions*, [J. Am. Chem. Soc. 51, 66 (1929)](https://doi.org/10.1021/ja01376a009) | `Thermodynamics/Mixtures/{RegularSolution,Raoult,Counting}.lean` | bibliographic data only |
| W. Thomson, *On the Equilibrium of Vapour at a Curved Surface of Liquid*, [Proc. R. Soc. Edinb. 7, 63 (1872)](https://doi.org/10.1017/S0370164600041729) | `Thermodynamics/Surfaces/SmallDrops.lean` | bibliographic data only |
| B. v. Szyszkowski, *Experimentelle Studien über kapillare Eigenschaften der wässerigen Lösungen von Fettsäuren*, [Z. Phys. Chem. 64U, 385 (1908)](https://doi.org/10.1515/zpch-1908-6425); I. Langmuir, *The Adsorption of Gases on Plane Surfaces of Glass, Mica and Platinum*, [J. Am. Chem. Soc. 40, 1361 (1918)](https://doi.org/10.1021/ja02242a004) | `Thermodynamics/Surfaces/Adsorption.lean` | bibliographic data only |
| S. Brunauer, P. H. Emmett, E. Teller, *Adsorption of Gases in Multimolecular Layers*, [J. Am. Chem. Soc. 60, 309 (1938)](https://doi.org/10.1021/ja01269a023) | `Thermodynamics/Surfaces/MultilayerAdsorption.lean` | bibliographic data only |

### Real gases and liquids

| Source | Used for | Read |
|---|---|---|
| J. E. Mayer, *The Statistical Mechanics of Condensing Systems. I*, [J. Chem. Phys. 5, 67 (1937)](https://doi.org/10.1063/1.1749933) | Expansion in the density: `StatisticalMechanics/Fluids/` | bibliographic data only |
| L. Tonks, *The Complete Equation of State of One, Two and Three-Dimensional Gases of Hard Elastic Spheres*, [Phys. Rev. 50, 955 (1936)](https://doi.org/10.1103/PhysRev.50.955) | Hard rods | bibliographic data only |
| L. van Hove, *Sur l'intégrale de configuration pour les systèmes de particules à une dimension*, [Physica 16, 137 (1950)](https://doi.org/10.1016/0031-8914%2850%2990072-3) | No transition on a line for forces of finite range, of which only the case of nearest neighbours is proved here | bibliographic data only |
| J. Groeneveld, *Two theorems on classical many-particle systems*, [Phys. Lett. 3, 50 (1962)](https://doi.org/10.1016/0031-9163%2862%2990198-1); D. Ruelle, *Correlation functions of classical gases*, [Ann. Phys. 25, 109 (1963)](https://doi.org/10.1016/0003-4916%2863%2990336-1) | Bounds for repulsive gases, the equations of Kirkwood and Salsburg | bibliographic data only |
| M. Kac, G. E. Uhlenbeck, P. C. Hemmer, *On the van der Waals Theory of the Vapor-Liquid Equilibrium. I*, [J. Math. Phys. 4, 216 (1963)](https://doi.org/10.1063/1.1703946); J. L. Lebowitz, O. Penrose, *Rigorous Treatment of the Van Der Waals-Maxwell Theory of the Liquid-Vapor Transition*, [J. Math. Phys. 7, 98 (1966)](https://doi.org/10.1063/1.1704821) | Van der Waals' equation with Maxwell's rule; the limit of a growing range is not proved here | bibliographic data only |
| J. K. Percus, G. J. Yevick, *Analysis of Classical Statistical Mechanics by Means of Collective Coordinates*, [Phys. Rev. 110, 1 (1958)](https://doi.org/10.1103/PhysRev.110.1); M. S. Wertheim, *Exact Solution of the Percus-Yevick Integral Equation for Hard Spheres*, [Phys. Rev. Lett. 10, 321 (1963)](https://doi.org/10.1103/PhysRevLett.10.321); E. Thiele, *Equation of State for Hard Spheres*, [J. Chem. Phys. 39, 474 (1963)](https://doi.org/10.1063/1.1734272); R. J. Baxter, *Ornstein–Zernike Relation for a Disordered Fluid*, [Aust. J. Phys. 21, 563 (1968)](https://doi.org/10.1071/PH680563) | Hard spheres in the approximation of Percus and Yevick | bibliographic data only |
| N. F. Carnahan, K. E. Starling, *Equation of State for Nonattracting Rigid Spheres*, [J. Chem. Phys. 51, 635 (1969)](https://doi.org/10.1063/1.1672048) | Interpolation between the two equations of state | bibliographic data only |
| R. L. Henderson, *A uniqueness theorem for fluid pair correlation functions*, [Phys. Lett. A 49, 197 (1974)](https://doi.org/10.1016/0375-9601%2874%2990847-0) | The pair density determines the pair potential | bibliographic data only |

### Strength of solids

| Source | Used for | Read |
|---|---|---|
| Lord Rayleigh, *On Waves Propagated along the Plane Surface of an Elastic Solid*, [Proc. Lond. Math. Soc. s1-17, 4 (1885)](https://doi.org/10.1112/plms/s1-17.1.4); A. E. H. Love, *Some Problems of Geodynamics*, Cambridge University Press (1911) | `Elasticity/SurfaceWaves/` | bibliographic data only |
| V. Volterra, *Sur l'équilibre des corps élastiques multiplement connexes*, [Ann. Sci. Éc. Norm. Supér. 24, 401 (1907)](https://doi.org/10.24033/asens.583) | Dislocations: `Elasticity/Dislocations/` | bibliographic data only |
| J. Frenkel, *Zur Theorie der Elastizitätsgrenze und der Festigkeit kristallinischer Körper*, [Z. Phys. 37, 572 (1926)](https://doi.org/10.1007/BF01397292) | The ideal strength | bibliographic data only |
| G. I. Taylor, *The Mechanism of Plastic Deformation of Crystals. Part I. Theoretical*, [Proc. R. Soc. Lond. A 145, 362 (1934)](https://doi.org/10.1098/rspa.1934.0106); E. Orowan, *Zur Kristallplastizität. III*, [Z. Phys. 89, 634 (1934)](https://doi.org/10.1007/BF01341480); M. Polanyi, *Über eine Art Gitterstörung, die einen Kristall plastisch machen könnte*, [Z. Phys. 89, 660 (1934)](https://doi.org/10.1007/BF01341481) | Slip by dislocations | bibliographic data only |
| F. C. Frank, *On the Equations of Motion of Crystal Dislocations*, [Proc. Phys. Soc. A 62, 131 (1949)](https://doi.org/10.1088/0370-1298/62/2/307); J. D. Eshelby, *Uniformly Moving Dislocations*, [Proc. Phys. Soc. A 62, 307 (1949)](https://doi.org/10.1088/0370-1298/62/5/307) | Moving dislocations | bibliographic data only |
| M. Peach, J. S. Koehler, *The Forces Exerted on Dislocations and the Stress Fields Produced by Them*, [Phys. Rev. 80, 436 (1950)](https://doi.org/10.1103/PhysRev.80.436) | Forces on dislocations | bibliographic data only |
| A. A. Griffith, *The Phenomena of Rupture and Flow in Solids*, [Philos. Trans. R. Soc. Lond. A 221, 163 (1921)](https://doi.org/10.1098/rsta.1921.0006); G. R. Irwin, *Analysis of Stresses and Strains Near the End of a Crack Traversing a Plate*, [J. Appl. Mech. 24, 361 (1957)](https://doi.org/10.1115/1.4011547); J. R. Rice, *A Path Independent Integral and the Approximate Analysis of Strain Concentration by Notches and Cracks*, [J. Appl. Mech. 35, 379 (1968)](https://doi.org/10.1115/1.3601206) | `Elasticity/Cracks/` | bibliographic data only |
| G. Kirsch, *Die Theorie der Elastizität und die Bedürfnisse der Festigkeitslehre*, Z. Ver. Dtsch. Ing. 42, 797 (1898) | The round hole | bibliographic data only |
| L. Euler, *Methodus inveniendi lineas curvas*, Additamentum I, De curvis elasticis (1744); A. G. Greenhill, *Determination of the greatest height consistent with stability that a vertical pole or mast can be made*, Proc. Camb. Philos. Soc. 4, 65 (1881) | Buckling: `Elasticity/Rods/` | bibliographic data only |

### Information thermodynamics

| Source | Used for | Read |
|---|---|---|
| T. Sagawa, M. Ueda, *Second law of thermodynamics with discrete quantum feedback control*, [Phys. Rev. Lett. 100, 080403 (2008)](https://doi.org/10.1103/PhysRevLett.100.080403) | Theorem proved in `QuantumMechanics/InformationThermodynamics/Feedback.lean` | bibliographic data only |
| T. Sagawa, M. Ueda, *Minimal energy cost for thermodynamic information processing: measurement and information erasure*, [Phys. Rev. Lett. 102, 250602 (2009)](https://doi.org/10.1103/PhysRevLett.102.250602) | Theorems proved in `QuantumMechanics/InformationThermodynamics/MeasurementErasure.lean` | bibliographic data only |
| J. M. R. Parrondo, J. M. Horowitz, T. Sagawa, *Thermodynamics of information*, [Nature Phys. 11, 131 (2015)](https://doi.org/10.1038/nphys3230) | The same with the nonequilibrium free energy | bibliographic data only |
| S. Ito, T. Sagawa, *Information thermodynamics on causal networks*, [Phys. Rev. Lett. 111, 180603 (2013)](https://doi.org/10.1103/PhysRevLett.111.180603) | Theorem proved in `StatisticalMechanics/InformationThermodynamics/InformationFlow.lean`, for two systems | bibliographic data only |
| A. C. Barato, U. Seifert, *Thermodynamic uncertainty relation for biomolecular processes*, [Phys. Rev. Lett. 114, 158101 (2015)](https://doi.org/10.1103/PhysRevLett.114.158101) | Relation proved in `StatisticalMechanics/StochasticThermodynamics/Uncertainty.lean` | bibliographic data only |
| T. R. Gingrich, J. M. Horowitz, N. Perunov, J. L. England, *Dissipation bounds all steady-state current fluctuations*, [Phys. Rev. Lett. 116, 120601 (2016)](https://doi.org/10.1103/PhysRevLett.116.120601) | The same in general | bibliographic data only |
| N. Shiraishi, K. Funo, K. Saito, *Speed limit for classical stochastic processes*, [Phys. Rev. Lett. 121, 070601 (2018)](https://doi.org/10.1103/PhysRevLett.121.070601) | Theorem proved in `StatisticalMechanics/StochasticThermodynamics/SpeedLimit.lean` | bibliographic data only |

### The cost of coherent oscillations

The inequality proved in `DissipationCoherence.lean` was conjectured for all networks in 2022 and refuted for networks with several cycles in 2026. For a single cycle with arbitrary rates no proof and no counterexample was found in searches on 1 January 2027.

| Source | Used for | Read |
|---|---|---|
| L. Oberreiter, U. Seifert, A. C. Barato, *Universal minimal cost of coherent biochemical oscillations*, [Phys. Rev. E 106, 014106 (2022)](https://doi.org/10.1103/PhysRevE.106.014106) | The conjecture; `StatisticalMechanics/StochasticThermodynamics/CoherentOscillations/DissipationCoherence.lean` | abstract only |
| A. Kolchinsky, *Elementary derivation of the dissipation-coherence bound for stochastic oscillators*, [Phys. Rev. E 114, L012104 (2026)](https://doi.org/10.1103/yj2t-frgz) | The form of the conjecture with the condition `λ_I ≥ λ_R`, and that it was unproven | arXiv version 2510.14101 |
| J. Gu, *Dissipation-coherence tradeoff for stochastic oscillations*, [Phys. Rev. E 113, 064130 (2026)](https://doi.org/10.1103/zxw1-zdb7) | That a weaker inequality holds for every finite network | abstract only |
| N. Shiraishi, *Second largest eigenvalue does not bound stationary entropy production*, [arXiv:2609.34352 (2026)](https://arxiv.org/abs/2609.34352) | That the conjecture is false for networks with several cycles | abstract only |
| A. C. Barato, U. Seifert, *Coherence of biochemical oscillations is bounded by driving force and network topology*, [Phys. Rev. E 95, 062409 (2017)](https://doi.org/10.1103/PhysRevE.95.062409); N. Ohga, S. Ito, A. Kolchinsky, *Thermodynamic bound on the asymmetry of cross-correlations*, [Phys. Rev. Lett. 131, 077101 (2023)](https://doi.org/10.1103/PhysRevLett.131.077101) | The bound by the affinity, of which `StatisticalMechanics/StochasticThermodynamics/CoherentOscillations/AffinityBound.lean` proves a weaker form | bibliographic data only |
| A. Kolchinsky, N. Ohga, S. Ito, *Cycle affinity and winding localize eigenvalues of Markov generators*, [arXiv:2605.15884 (2026)](https://arxiv.org/abs/2605.15884) | Winding numbers of the modes, proved in another way in `StatisticalMechanics/StochasticThermodynamics/CoherentOscillations/Winding.lean` | main text |
| R. Xu, C. Meng, *Kinetic heterogeneity tightens thermodynamic bounds on spectra of Markov cycles*, [arXiv:2608.22934 (2026)](https://arxiv.org/abs/2608.22934); C. Zheng, *Spectral-Current Bounds on Dissipation in Stochastic Oscillations*, [arXiv:2612.03519 (2026)](https://arxiv.org/abs/2612.03519) | Checked for a proof of the inequality for a single cycle; they contain other bounds | main text |
| J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation systems*, [Rev. Mod. Phys. 48, 571 (1976)](https://doi.org/10.1103/RevModPhys.48.571) | Current and affinity of a cycle; `StatisticalMechanics/StochasticThermodynamics/CoherentOscillations/Ring.lean` | bibliographic data only |

### Superconductivity and Onsager's work

| Source | Used for | Read |
|---|---|---|
| J. Bardeen, L. N. Cooper, J. R. Schrieffer, *Theory of superconductivity*, [Phys. Rev. 108, 1175 (1957)](https://doi.org/10.1103/PhysRev.108.1175) | Pairing Hamiltonian, gap equation, critical temperature: `CondensedMatter/Superconductivity/BCS/` | bibliographic data only |
| R. L. Frank, C. Hainzl, R. Seiringer, J. P. Solovej, *Microscopic derivation of Ginzburg–Landau theory*, [J. Amer. Math. Soc. 25, 667 (2012)](https://doi.org/10.1090/S0894-0347-2012-00735-8) | Ginzburg–Landau theory as a limit of BCS theory | bibliographic data only |
| C. N. Yang, *Concept of off-diagonal long-range order and the quantum phases of liquid He and of superconductors*, [Rev. Mod. Phys. 34, 694 (1962)](https://doi.org/10.1103/RevModPhys.34.694) | Later goal | bibliographic data only |
| L. Onsager, S. Machlup, *Fluctuations and irreversible processes*, [Phys. Rev. 91, 1505 (1953)](https://doi.org/10.1103/PhysRev.91.1505) | Weight of paths near equilibrium | bibliographic data only |
| L. Onsager, *Crystal statistics. I. A two-dimensional model with an order-disorder transition*, [Phys. Rev. 65, 117 (1944)](https://doi.org/10.1103/PhysRev.65.117) | Exact solution of the Ising model: `StatisticalMechanics/IsingModel/Onsager/` | bibliographic data only |
| T. D. Schultz, D. C. Mattis, E. H. Lieb, *Two-dimensional Ising model as a soluble problem of many fermions*, [Rev. Mod. Phys. 36, 856 (1964)](https://doi.org/10.1103/RevModPhys.36.856) | The method used there: transfer matrix and free fermions | bibliographic data only |
| H. A. Kramers, G. H. Wannier, *Statistics of the two-dimensional ferromagnet. Part I*, [Phys. Rev. 60, 252 (1941)](https://doi.org/10.1103/PhysRev.60.252) | Duality of the Ising model | bibliographic data only |
| B. Kaufman, L. Onsager, *Crystal statistics. III. Short-range order in a binary Ising lattice*, [Phys. Rev. 76, 1244 (1949)](https://doi.org/10.1103/PhysRev.76.1244) | Correlations of the Ising model in two dimensions | bibliographic data only |
| C. N. Yang, *The spontaneous magnetization of a two-dimensional Ising model*, [Phys. Rev. 85, 808 (1952)](https://doi.org/10.1103/PhysRev.85.808) | The value of the magnetization, not formalized | bibliographic data only |
| J. L. Lebowitz, *GHS and other inequalities*, [Commun. Math. Phys. 35, 87 (1974)](https://doi.org/10.1007/BF01646608) | Bound for the four-point function of ferromagnets | bibliographic data only |
| M. Aizenman, *Geometric analysis of φ⁴ fields and Ising models*, [Commun. Math. Phys. 86, 1 (1982)](https://doi.org/10.1007/BF01205659) | Its proof with random currents | bibliographic data only |

### Bose gas and superfluidity

| Source | Used for | Read |
|---|---|---|
| O. Penrose, L. Onsager, *Bose–Einstein condensation and liquid helium*, [Phys. Rev. 104, 576 (1956)](https://doi.org/10.1103/PhysRev.104.576) | Long-range order of the condensate: `StatisticalMechanics/IdealGases/BoseCondensation/` | bibliographic data only |
| N. N. Bogoliubov, *On the theory of superfluidity*, J. Phys. (USSR) 11, 23 (1947) | Transformation and spectrum: `CondensedMatter/Superfluidity/` | bibliographic data only |
| L. Landau, *Theory of the superfluidity of helium II*, [Phys. Rev. 60, 356 (1941)](https://doi.org/10.1103/PhysRev.60.356) | The criterion for superfluidity | bibliographic data only |
| R. P. Feynman, *Atomic Theory of the Two-Fluid Model of Liquid Helium*, [Phys. Rev. 94, 262 (1954)](https://doi.org/10.1103/PhysRev.94.262); R. P. Feynman, M. Cohen, *Energy Spectrum of the Excitations in Liquid Helium*, [Phys. Rev. 102, 1189 (1956)](https://doi.org/10.1103/PhysRev.102.1189) | `CondensedMatter/Superfluidity/Excitations/`, the density of vortices | bibliographic data only |
| L. Tisza, *Transport Phenomena in Helium II*, [Nature 141, 913 (1938)](https://doi.org/10.1038/141913a0) | `CondensedMatter/Superfluidity/TwoFluids/` | bibliographic data only |
| J. F. Allen, H. Jones, *New Phenomena Connected with Heat Flow in Helium II*, [Nature 141, 243 (1938)](https://doi.org/10.1038/141243a0); H. London, *Thermodynamics of the thermomechanical effect of liquid He II*, [Proc. R. Soc. Lond. A 171, 484 (1939)](https://doi.org/10.1098/rspa.1939.0079) | `CondensedMatter/Superfluidity/TwoFluids/Fountain.lean` | bibliographic data only |
| G. B. Hess, W. M. Fairbank, *Measurements of Angular Momentum in Superfluid Helium*, [Phys. Rev. Lett. 19, 216 (1967)](https://doi.org/10.1103/PhysRevLett.19.216); W. F. Vinen, *The detection of single quanta of circulation in liquid helium II*, [Proc. R. Soc. Lond. A 260, 218 (1961)](https://doi.org/10.1098/rspa.1961.0029) | `CondensedMatter/Superfluidity/Rotation/` | bibliographic data only |
| E. M. Lifshitz, L. P. Pitaevskii, *Statistical Physics*, Part 2 (1980) | §25, the almost ideal Bose gas | bibliographic data only |
| E. H. Lieb, R. Seiringer, J. P. Solovej, J. Yngvason, *The Mathematics of the Bose Gas and its Condensation*, [Birkhäuser (2005)](https://doi.org/10.1007/b137508) | Overview; interacting gases, a later goal | bibliographic data only |
| P. Pickl, *A simple derivation of mean field limits for quantum systems*, [Lett. Math. Phys. 97, 151 (2011)](https://doi.org/10.1007/s11005-011-0470-4) | The method of the proof of the mean-field limit: `CondensedMatter/BoseCondensate/MeanField/` | bibliographic data only |
| A. Knowles, P. Pickl, *Mean-field dynamics: singular potentials and rate of convergence*, [Commun. Math. Phys. 298, 101 (2010)](https://doi.org/10.1007/s00220-010-1010-2) | The same with rates | bibliographic data only |
| K. Hepp, *The classical limit for quantum mechanical correlation functions*, [Commun. Math. Phys. 35, 265 (1974)](https://doi.org/10.1007/BF01646348) | Earlier derivation of the mean-field limit | bibliographic data only |
| H. Spohn, *Kinetic equations from Hamiltonian dynamics: Markovian limits*, [Rev. Mod. Phys. 52, 569 (1980)](https://doi.org/10.1103/RevModPhys.52.569) | Overview; the mean-field limit of quantum particles | bibliographic data only |
| L. Erdős, B. Schlein, H.-T. Yau, *Derivation of the Gross–Pitaevskii equation for the dynamics of Bose–Einstein condensate*, [Ann. Math. 172, 291 (2010)](https://doi.org/10.4007/annals.2010.172.291) | The limit in the continuum, which is not covered | bibliographic data only |
| E. P. Gross, *Structure of a quantized vortex in boson systems*, [Nuovo Cimento 20, 454 (1961)](https://doi.org/10.1007/BF02731494) | The equation: `CondensedMatter/BoseCondensate/GrossPitaevskii/` | bibliographic data only |
| E. Madelung, *Quantentheorie in hydrodynamischer Form*, [Z. Phys. 40, 322 (1927)](https://doi.org/10.1007/BF01400372) | The wave function as a fluid | bibliographic data only |
| L. Onsager, *Statistical hydrodynamics*, [Nuovo Cimento 6 (Suppl. 2), 279 (1949)](https://doi.org/10.1007/BF02780991) | Quantized circulation | bibliographic data only |
| T. Tsuzuki, *Nonlinear waves in the Pitaevskii–Gross equation*, [J. Low Temp. Phys. 4, 441 (1971)](https://doi.org/10.1007/BF00628744) | Solitons | bibliographic data only |
| A. Smerzi, S. Fantoni, S. Giovanazzi, S. R. Shenoy, *Quantum coherent atomic tunneling between two trapped Bose–Einstein condensates*, [Phys. Rev. Lett. 79, 4950 (1997)](https://doi.org/10.1103/PhysRevLett.79.4950) | Self-trapping: `CondensedMatter/BoseCondensate/TwoSites/` | bibliographic data only |
| G. J. Milburn, J. Corney, E. M. Wright, D. F. Walls, *Quantum dynamics of an atomic Bose–Einstein condensate in a double-well potential*, [Phys. Rev. A 55, 4318 (1997)](https://doi.org/10.1103/PhysRevA.55.4318) | The same for the system of `N` bosons | bibliographic data only |

### Electrons in solids

| Source | Used for | Read |
|---|---|---|
| F. Bloch, *Über die Quantenmechanik der Elektronen in Kristallgittern*, [Z. Phys. 52, 555 (1929)](https://doi.org/10.1007/BF01339455) | Bloch's theorem, Bloch oscillations: `CondensedMatter/Electrons/` | bibliographic data only |
| A. Sommerfeld, *Zur Elektronentheorie der Metalle auf Grund der Fermischen Statistik*, [Z. Phys. 47, 1 (1928)](https://doi.org/10.1007/BF01391052) | The electron gas at low temperature | bibliographic data only |
| W. Pauli, *Über Gasentartung und Paramagnetismus*, [Z. Phys. 41, 81 (1927)](https://doi.org/10.1007/BF01391920) | Paramagnetism of the electron gas | bibliographic data only |
| P. R. Wallace, *The band theory of graphite*, [Phys. Rev. 71, 622 (1947)](https://doi.org/10.1103/PhysRev.71.622) | Bands of graphene | bibliographic data only |
| G. W. Semenoff, *Condensed-matter simulation of a three-dimensional anomaly*, [Phys. Rev. Lett. 53, 2449 (1984)](https://doi.org/10.1103/PhysRevLett.53.2449) | Massless Dirac fermions in graphene | bibliographic data only |
| Y. Hasegawa, R. Konno, H. Nakano, M. Kohmoto, *Zero modes of tight-binding electrons on the honeycomb lattice*, [Phys. Rev. B 74, 033413 (2006)](https://doi.org/10.1103/PhysRevB.74.033413) | `CondensedMatter/GrapheneLayers/{Strain,Merging}.lean` | bibliographic data only |
| M. Fujita, K. Wakabayashi, K. Nakada, K. Kusakabe, *Peculiar Localized State at Zigzag Graphite Edge*, [J. Phys. Soc. Jpn. 65, 1920 (1996)](https://doi.org/10.1143/JPSJ.65.1920) | `CondensedMatter/GrapheneLayers/Edges.lean` | bibliographic data only |
| E. McCann, V. I. Fal'ko, *Landau-Level Degeneracy and Quantum Hall Effect in a Graphite Bilayer*, [Phys. Rev. Lett. 96, 086805 (2006)](https://doi.org/10.1103/PhysRevLett.96.086805); H. Min, B. Sahu, S. K. Banerjee, A. H. MacDonald, *Ab initio theory of gate induced gaps in graphene bilayers*, [Phys. Rev. B 75, 155115 (2007)](https://doi.org/10.1103/PhysRevB.75.155115) | `CondensedMatter/GrapheneLayers/{Bilayer,LowEnergy,RhombohedralStack,LandauLevels}.lean` | bibliographic data only |
| J. M. B. Lopes dos Santos, N. M. R. Peres, A. H. Castro Neto, *Graphene Bilayer with a Twist: Electronic Structure*, [Phys. Rev. Lett. 99, 256802 (2007)](https://doi.org/10.1103/PhysRevLett.99.256802); S. Shallcross, S. Sharma, E. Kandelaki, O. A. Pankratov, *Electronic structure of turbostratic graphene*, [Phys. Rev. B 81, 165105 (2010)](https://doi.org/10.1103/PhysRevB.81.165105) | `CondensedMatter/TwistedBilayer/Commensurate.lean` | bibliographic data only |
| R. Bistritzer, A. H. MacDonald, *Moiré bands in twisted double-layer graphene*, [Proc. Natl. Acad. Sci. USA 108, 12233 (2011)](https://doi.org/10.1073/pnas.1108174108) | The model as an input: `CondensedMatter/TwistedBilayer/{Basic,FirstShell,FirstShellVelocity,MomentumLattice}.lean` | bibliographic data only |
| G. Tarnopolsky, A. J. Kruchkov, A. Vishwanath, *Origin of Magic Angles in Twisted Bilayer Graphene*, [Phys. Rev. Lett. 122, 106405 (2019)](https://doi.org/10.1103/PhysRevLett.122.106405); S. Becker, M. Embree, J. Wittsten, M. Zworski, *Mathematics of magic angles in a model of twisted bilayer graphene*, [Probab. Math. Phys. 3, 69 (2022)](https://doi.org/10.2140/pmp.2022.3.69) | The chiral model; its magic angles are not proved | bibliographic data only |
| B. Sutherland, *Localization of electronic wave functions due to local topology*, [Phys. Rev. B 34, 5208 (1986)](https://doi.org/10.1103/PhysRevB.34.5208) | `CondensedMatter/BandGeometry/Sublattices.lean` | bibliographic data only |
| J. P. Provost, G. Vallee, *Riemannian structure on manifolds of quantum states*, [Commun. Math. Phys. 76, 289 (1980)](https://doi.org/10.1007/BF02193559); R. Roy, *Band geometry of fractional topological insulators*, [Phys. Rev. B 90, 165139 (2014)](https://doi.org/10.1103/PhysRevB.90.165139); S. Peotta, P. Törmä, *Superfluidity in topologically nontrivial flat bands*, [Nat. Commun. 6, 8944 (2015)](https://doi.org/10.1038/ncomms9944) | `CondensedMatter/BandGeometry/{QuantumMetric,Roy}.lean` | bibliographic data only |
| W. P. Su, J. R. Schrieffer, A. J. Heeger, *Solitons in polyacetylene*, [Phys. Rev. Lett. 42, 1698 (1979)](https://doi.org/10.1103/PhysRevLett.42.1698) | The chain with alternating hoppings, the model of Peierls's instability | bibliographic data only |
| T. Kennedy, E. H. Lieb, *Proof of the Peierls instability in one dimension*, [Phys. Rev. Lett. 59, 1309 (1987)](https://doi.org/10.1103/PhysRevLett.59.1309) | The ground state has period two: `CondensedMatter/PeierlsInstability/` | bibliographic data only |
| J. Lindhard, *On the properties of a gas of charged particles*, Mat. Fys. Medd. Dan. Vid. Selsk. 28, no. 8 (1954) | The response of free electrons: `CondensedMatter/ElectronResponse/` | bibliographic data only |
| M. A. Ruderman, C. Kittel, *Indirect Exchange Coupling of Nuclear Magnetic Moments by Conduction Electrons*, [Phys. Rev. 96, 99 (1954)](https://doi.org/10.1103/PhysRev.96.99); T. Kasuya, [Prog. Theor. Phys. 16, 45 (1956)](https://doi.org/10.1143/PTP.16.45); K. Yosida, [Phys. Rev. 106, 893 (1957)](https://doi.org/10.1103/PhysRev.106.893) | The coupling of localized spins through electrons | bibliographic data only |
| W. Kohn, *Image of the Fermi Surface in the Vibration Spectrum of a Metal*, [Phys. Rev. Lett. 2, 393 (1959)](https://doi.org/10.1103/PhysRevLett.2.393) | The anomaly at `2k_F` | bibliographic data only |
| E. C. Stoner, *Collective electron ferromagnetism*, [Proc. R. Soc. Lond. A 165, 372 (1938)](https://doi.org/10.1098/rspa.1938.0066) | Stoner's criterion: `CondensedMatter/Electrons/{StonerCriterion,Stoner}.lean` | bibliographic data only |
| R. Franz, G. Wiedemann, *Ueber die Wärme-Leitungsfähigkeit der Metalle*, [Ann. Phys. 165, 497 (1853)](https://doi.org/10.1002/andp.18531650802) | The ratio of the conductivities of heat and charge: `CondensedMatter/ElectronTransport/` | bibliographic data only |
| E. H. Hall, *On a New Action of the Magnet on Electric Currents*, [Am. J. Math. 2, 287 (1879)](https://doi.org/10.2307/2369245) | The Hall effect | bibliographic data only |
| P. Drude, *Zur Elektronentheorie der Metalle*, [Ann. Phys. 306, 566 (1900)](https://doi.org/10.1002/andp.19003060312) | Drude's law | bibliographic data only |
| R. G. Chambers, *The Kinetic Formulation of Conduction Problems*, [Proc. Phys. Soc. A 65, 458 (1952)](https://doi.org/10.1088/0370-1298/65/6/114) | The stationary solution of the Boltzmann equation | bibliographic data only |
| L. Esaki, R. Tsu, *Superlattice and Negative Differential Conductivity in Semiconductors*, [IBM J. Res. Dev. 14, 61 (1970)](https://doi.org/10.1147/rd.141.0061) | The current of a narrow band | bibliographic data only |
| H.-J. van Leeuwen, *Problèmes de la théorie électronique du magnétisme*, [J. Phys. Radium 2, 361 (1921)](https://doi.org/10.1051/jphysrad:01921002012036100) | Classical matter has no magnetism: `CondensedMatter/OrbitalMagnetism/` | bibliographic data only |
| W. Shockley, *Effect of Magnetic Fields on Conduction—"Tube Integrals"*, [Phys. Rev. 79, 191 (1950)](https://doi.org/10.1103/PhysRev.79.191.2) | The period of an orbit | bibliographic data only |
| L. Onsager, *Interpretation of the de Haas-van Alphen effect*, [Philos. Mag. 43, 1006 (1952)](https://doi.org/10.1080/14786440908521019) | Area and quantization of the orbits | bibliographic data only |

### Many electrons

| Source | Used for | Read |
|---|---|---|
| L. H. Thomas, *The calculation of atomic fields*, [Proc. Camb. Philos. Soc. 23, 542 (1927)](https://doi.org/10.1017/S0305004100011683); E. Fermi, *Eine statistische Methode zur Bestimmung einiger Eigenschaften des Atoms und ihre Anwendung auf die Theorie des periodischen Systems der Elemente*, [Z. Phys. 48, 73 (1928)](https://doi.org/10.1007/BF01351576) | The atom of Thomas and Fermi: `QuantumMechanics/ManyElectrons/` | bibliographic data only |
| V. Fock, *Näherungsmethode zur Lösung des quantenmechanischen Mehrkörperproblems*, [Z. Phys. 61, 126 (1930)](https://doi.org/10.1007/BF01340294); T. Koopmans, *Über die Zuordnung von Wellenfunktionen und Eigenwerten zu den einzelnen Elektronen eines Atoms*, [Physica 1, 104 (1934)](https://doi.org/10.1016/S0031-8914%2834%2990011-2) | Hartree–Fock | bibliographic data only |
| F. Bloch, *Bemerkung zur Elektronentheorie des Ferromagnetismus und der elektrischen Leitfähigkeit*, [Z. Phys. 57, 545 (1929)](https://doi.org/10.1007/BF01340281); P. A. M. Dirac, *Note on Exchange Phenomena in the Thomas Atom*, [Proc. Camb. Philos. Soc. 26, 376 (1930)](https://doi.org/10.1017/S0305004100016108) | Exchange in the electron gas: `CondensedMatter/InteractingElectrons/` | bibliographic data only |
| D. Bohm, D. Pines, *A Collective Description of Electron Interactions: III. Coulomb Interactions in a Degenerate Electron Gas*, [Phys. Rev. 92, 609 (1953)](https://doi.org/10.1103/PhysRev.92.609) | Plasma oscillations | bibliographic data only |
| P. Hohenberg, W. Kohn, *Inhomogeneous Electron Gas*, [Phys. Rev. 136, B864 (1964)](https://doi.org/10.1103/PhysRev.136.B864); W. Kohn, L. J. Sham, *Self-Consistent Equations Including Exchange and Correlation Effects*, [Phys. Rev. 140, A1133 (1965)](https://doi.org/10.1103/PhysRev.140.A1133) | The density as the basic variable | bibliographic data only |
| M. Levy, *Universal variational functionals of electron densities, first-order density matrices, and natural spin-orbitals and solution of the v-representability problem*, [Proc. Natl. Acad. Sci. USA 76, 6062 (1979)](https://doi.org/10.1073/pnas.76.12.6062); E. H. Lieb, *Density functionals for Coulomb systems*, [Int. J. Quantum Chem. 24, 243 (1983)](https://doi.org/10.1002/qua.560240302) | The two functionals | bibliographic data only |
| E. H. Lieb, *Variational Principle for Many-Fermion Systems*, [Phys. Rev. Lett. 46, 457 (1981)](https://doi.org/10.1103/PhysRevLett.46.457); V. Bach, E. H. Lieb, M. Loss, J. P. Solovej, *There are no unfilled shells in unrestricted Hartree-Fock theory*, [Phys. Rev. Lett. 72, 2981 (1994)](https://doi.org/10.1103/PhysRevLett.72.2981) | Properties of the minimum of Hartree and Fock | bibliographic data only |
| E. H. Lieb, B. Simon, *The Thomas-Fermi theory of atoms, molecules and solids*, [Adv. Math. 23, 22 (1977)](https://doi.org/10.1016/0001-8708%2877%2990108-6); E. H. Lieb, *Thomas-Fermi and related theories of atoms and molecules*, [Rev. Mod. Phys. 53, 603 (1981)](https://doi.org/10.1103/RevModPhys.53.603) | Convexity, uniqueness and scaling | bibliographic data only |

### Atoms and molecules

| Source | Used for | Read |
|---|---|---|
| E. Wigner, *Einige Folgerungen aus der Schrödingerschen Theorie für die Termstrukturen*, [Z. Phys. 43, 624 (1927)](https://doi.org/10.1007/BF01397327); C. Eckart, *The Application of Group theory to the Quantum Dynamics of Monatomic Systems*, [Rev. Mod. Phys. 2, 305 (1930)](https://doi.org/10.1103/RevModPhys.2.305) | `AtomicPhysics/Transitions/WignerEckart.lean` | bibliographic data only |
| P. A. M. Dirac, *The quantum theory of the emission and absorption of radiation*, [Proc. R. Soc. Lond. A 114, 243 (1927)](https://doi.org/10.1098/rspa.1927.0039) | The rate of emission, here an input: `AtomicPhysics/Transitions/LightEmission.lean` | bibliographic data only |
| G. Breit, I. I. Rabi, *Measurement of Nuclear Spin*, [Phys. Rev. 38, 2082 (1931)](https://doi.org/10.1103/PhysRev.38.2082.2) | `AtomicPhysics/AtomsInFields/BreitRabi.lean` | bibliographic data only |
| P. S. Epstein, *The Stark Effect from the Point of View of Schroedinger's Quantum Theory*, [Phys. Rev. 28, 695 (1926)](https://doi.org/10.1103/PhysRev.28.695) | `AtomicPhysics/AtomsInFields/StarkLinear.lean`, `StarkQuadratic.lean` | bibliographic data only |
| A. Dalgarno, J. T. Lewis, *The exact calculation of long-range forces between atoms by perturbation theory*, [Proc. R. Soc. Lond. A 233, 70 (1955)](https://doi.org/10.1098/rspa.1955.0246) | The solution of the equation of first order in closed form | bibliographic data only |
| R. Eisenschitz, F. London, *Über das Verhältnis der van der Waalsschen Kräfte zu den homöopolaren Bindungskräften*, [Z. Phys. 60, 491 (1930)](https://doi.org/10.1007/BF01341258); F. London, *Zur Theorie und Systematik der Molekularkräfte*, [Z. Phys. 63, 245 (1930)](https://doi.org/10.1007/BF01421741); J. C. Slater, J. G. Kirkwood, *The Van Der Waals Forces in Gases*, [Phys. Rev. 37, 682 (1931)](https://doi.org/10.1103/PhysRev.37.682) | `AtomicPhysics/Molecules/London.lean`, `HydrogenDispersion.lean` | bibliographic data only |
| M. Born, R. Oppenheimer, *Zur Quantentheorie der Molekeln*, [Ann. Phys. 389, 457 (1927)](https://doi.org/10.1002/andp.19273892002) | Nuclei at rest, here an input: `AtomicPhysics/Molecules/HydrogenMoleculeIon.lean` | bibliographic data only |
| D. M. Dennison, *A note on the specific heat of the hydrogen molecule*, [Proc. R. Soc. Lond. A 115, 483 (1927)](https://doi.org/10.1098/rspa.1927.0105) | Ortho- and parahydrogen: `AtomicPhysics/Molecules/Rotation.lean` | bibliographic data only |
| P. M. Morse, *Diatomic Molecules According to the Wave Mechanics. II. Vibrational Levels*, [Phys. Rev. 34, 57 (1929)](https://doi.org/10.1103/PhysRev.34.57) | `AtomicPhysics/Molecules/Morse.lean` | bibliographic data only |

### Cold atoms and trapped ions

| Source | Used for | Read |
|---|---|---|
| T. W. Hänsch, A. L. Schawlow, *Cooling of gases by laser radiation*, [Opt. Commun. 13, 68 (1975)](https://doi.org/10.1016/0030-4018%2875%2990159-5); D. J. Wineland, W. M. Itano, *Laser cooling of atoms*, [Phys. Rev. A 20, 1521 (1979)](https://doi.org/10.1103/PhysRevA.20.1521); S. Chu, L. Hollberg, J. E. Bjorkholm, A. Cable, A. Ashkin, *Three-dimensional viscous confinement and cooling of atoms by resonance radiation pressure*, [Phys. Rev. Lett. 55, 48 (1985)](https://doi.org/10.1103/PhysRevLett.55.48) | `AtomicPhysics/LaserCooling/ScatteringForce.lean`, `Doppler.lean`, `DopplerLimit.lean` | bibliographic data only |
| P. D. Lett et al., *Observation of Atoms Laser Cooled below the Doppler Limit*, [Phys. Rev. Lett. 61, 169 (1988)](https://doi.org/10.1103/PhysRevLett.61.169) | Named as not covered | bibliographic data only |
| A. Aspect, E. Arimondo, R. Kaiser, N. Vansteenkiste, C. Cohen-Tannoudji, *Laser Cooling below the One-Photon Recoil Energy by Velocity-Selective Coherent Population Trapping*, [Phys. Rev. Lett. 61, 826 (1988)](https://doi.org/10.1103/PhysRevLett.61.826) | `AtomicPhysics/LaserCooling/DarkState.lean` | bibliographic data only |
| H. Bethe, R. Peierls, *Quantum theory of the diplon*, [Proc. R. Soc. Lond. A 148, 146 (1935)](https://doi.org/10.1098/rspa.1935.0010) | The condition at contact: `AtomicPhysics/ResonantCollisions/ContactInteraction.lean` | bibliographic data only |
| H. Feshbach, *Unified theory of nuclear reactions*, [Ann. Phys. 5, 357 (1958)](https://doi.org/10.1016/0003-4916%2858%2990007-1); A. J. Moerdijk, B. J. Verhaar, A. Axelsson, *Resonances in ultracold collisions of ⁶Li, ⁷Li, and ²³Na*, [Phys. Rev. A 51, 4852 (1995)](https://doi.org/10.1103/PhysRevA.51.4852); C. Chin, R. Grimm, P. Julienne, E. Tiesinga, *Feshbach resonances in ultracold gases*, [Rev. Mod. Phys. 82, 1225 (2010)](https://doi.org/10.1103/RevModPhys.82.1225) | `AtomicPhysics/ResonantCollisions/Feshbach.lean` | bibliographic data only |
| V. Efimov, *Energy levels arising from resonant two-body forces in a three-body system*, [Phys. Lett. B 33, 563 (1970)](https://doi.org/10.1016/0370-2693%2870%2990349-7); E. Braaten, H.-W. Hammer, *Universality in few-body systems with large scattering length*, [Phys. Rep. 428, 259 (2006)](https://doi.org/10.1016/j.physrep.2006.03.001); P. Naidon, S. Endo, *Efimov physics: a review*, [Rep. Prog. Phys. 80, 056001 (2017)](https://doi.org/10.1088/1361-6633/aa50e8) | `AtomicPhysics/ResonantCollisions/EfimovExponent.lean`, `EfimovRadial.lean`, `EfimovSpectrum.lean`, `FaddeevContact.lean` | bibliographic data only |
| L. D. Faddeev, *Scattering theory for a three-particle system*, Sov. Phys. JETP 12, 1014 (1961) | The ansatz: `AtomicPhysics/ResonantCollisions/FaddeevAnsatz.lean` | bibliographic data only |
| L. H. Thomas, *The Interaction Between a Neutron and a Proton and the Structure of H³*, [Phys. Rev. 47, 903 (1935)](https://doi.org/10.1103/PhysRev.47.903) | No lower bound of the energies, in `EfimovSpectrum.lean` | bibliographic data only |
| D. R. Jafaev, *On the theory of the discrete spectrum of the three-particle Schrödinger operator*, [Math. USSR-Sb. 23, 535 (1974)](https://doi.org/10.1070/SM1974v023n04ABEH001730); T. Kraemer et al., *Evidence for Efimov quantum states in an ultracold gas of caesium atoms*, [Nature 440, 315 (2006)](https://doi.org/10.1038/nature04626) | First proof for forces of finite range, named as not covered; the observation | bibliographic data only |
| L. S. Brown, G. Gabrielse, *Precision spectroscopy of a charged particle in an imperfect Penning trap*, [Phys. Rev. A 25, 2423 (1982)](https://doi.org/10.1103/PhysRevA.25.2423); the same, *Geonium theory: Physics of a single electron or ion in a Penning trap*, [Rev. Mod. Phys. 58, 233 (1986)](https://doi.org/10.1103/RevModPhys.58.233) | `AtomicPhysics/IonTraps/PenningTrap.lean`, `IdealPenningTrap.lean` | bibliographic data only |
| W. Paul, *Electromagnetic traps for charged and neutral particles*, [Rev. Mod. Phys. 62, 531 (1990)](https://doi.org/10.1103/RevModPhys.62.531) | `AtomicPhysics/IonTraps/PaulTrap.lean`, `SquareWaveTrap.lean` | bibliographic data only |
| K. Hepp, E. H. Lieb, *On the superradiant phase transition for molecules in a quantized radiation field: the Dicke maser model*, [Ann. Phys. 76, 360 (1973)](https://doi.org/10.1016/0003-4916%2873%2990039-0); the same, *Equilibrium Statistical Mechanics of Matter Interacting with the Quantized Radiation Field*, [Phys. Rev. A 8, 2517 (1973)](https://doi.org/10.1103/PhysRevA.8.2517) | `Optics/DickeModel/{Hamiltonian,GroundState}.lean` | bibliographic data only |
| Y. K. Wang, F. T. Hioe, *Phase Transition in the Dicke Model of Superradiance*, [Phys. Rev. A 7, 831 (1973)](https://doi.org/10.1103/PhysRevA.7.831) | Positive temperature, named as not covered | bibliographic data only |
| K. Rzażewski, K. Wódkiewicz, W. Żakowicz, *Phase Transitions, Two-Level Atoms, and the A² Term*, [Phys. Rev. Lett. 35, 432 (1975)](https://doi.org/10.1103/PhysRevLett.35.432); K. Baumann, C. Guerlin, F. Brennecke, T. Esslinger, *Dicke quantum phase transition with a superfluid gas in an optical cavity*, [Nature 464, 1301 (2010)](https://doi.org/10.1038/nature09009) | `Optics/DickeModel/PhotonNumber.lean`; the observation with driven atoms | bibliographic data only |
| M. P. A. Fisher, P. B. Weichman, G. Grinstein, D. S. Fisher, *Boson localization and the superfluid-insulator transition*, [Phys. Rev. B 40, 546 (1989)](https://doi.org/10.1103/PhysRevB.40.546); D. Jaksch, C. Bruder, J. I. Cirac, C. W. Gardiner, P. Zoller, *Cold Bosonic Atoms in Optical Lattices*, [Phys. Rev. Lett. 81, 3108 (1998)](https://doi.org/10.1103/PhysRevLett.81.3108); M. Greiner, O. Mandel, T. Esslinger, T. W. Hänsch, I. Bloch, *Quantum phase transition from a superfluid to a Mott insulator in a gas of ultracold atoms*, [Nature 415, 39 (2002)](https://doi.org/10.1038/415039a) | `CondensedMatter/OpticalLattices/`; the observation | bibliographic data only |

### Electrons and lattice vibrations

| Source | Used for | Read |
|---|---|---|
| H. Fröhlich, *Electrons in lattice fields*, [Adv. Phys. 3, 325 (1954)](https://doi.org/10.1080/00018735400101213); T. D. Lee, F. E. Low, D. Pines, *The Motion of Slow Electrons in a Polar Crystal*, [Phys. Rev. 90, 297 (1953)](https://doi.org/10.1103/PhysRev.90.297); E. H. Lieb, K. Yamazaki, *Ground-State Energy and Effective Mass of the Polaron*, [Phys. Rev. 111, 728 (1958)](https://doi.org/10.1103/PhysRev.111.728) | Bounds for a moving electron: `CondensedMatter/ElectronPhonon/` | bibliographic data only |
| T. Holstein, *Studies of polaron motion*, [Ann. Phys. 8, 325 (1959)](https://doi.org/10.1016/0003-4916%2859%2990002-8) and [343 (1959)](https://doi.org/10.1016/0003-4916%2859%2990003-X); I. G. Lang, Yu. A. Firsov, *Kinetic theory of semiconductors with low mobility*, Sov. Phys. JETP 16, 1301 (1963) | Electrons that hop between sites | bibliographic data only |
| E. H. Lieb, *Existence and Uniqueness of the Minimizing Solution of Choquard's Nonlinear Equation*, [Stud. Appl. Math. 57, 93 (1977)](https://doi.org/10.1002/sapm197757293); M. D. Donsker, S. R. S. Varadhan, *Asymptotics for the polaron*, [Commun. Pure Appl. Math. 36, 505 (1983)](https://doi.org/10.1002/cpa.3160360408); E. H. Lieb, L. E. Thomas, *Exact Ground State Energy of the Strong-Coupling Polaron*, [Commun. Math. Phys. 183, 511 (1997)](https://doi.org/10.1007/s002200050040) | Strong coupling; the uniqueness and the limit are not formalized | bibliographic data only |
| K. Huang, A. Rhys, *Theory of light absorption and non-radiative transitions in F-centres*, [Proc. R. Soc. Lond. A 204, 406 (1950)](https://doi.org/10.1098/rspa.1950.0184) | Weights of the lines of a displaced oscillator | bibliographic data only |
| W. E. Lamb, *Capture of Neutrons by Atoms in a Crystal*, [Phys. Rev. 55, 190 (1939)](https://doi.org/10.1103/PhysRev.55.190); R. L. Mössbauer, *Kernresonanzfluoreszenz von Gammastrahlung in Ir191*, [Z. Phys. 151, 124 (1958)](https://doi.org/10.1007/BF01344210); H. J. Lipkin, *Some simple features of the Mössbauer effect*, [Ann. Phys. 9, 332 (1960)](https://doi.org/10.1016/0003-4916%2860%2990035-X) | Emission without recoil: `CondensedMatter/LatticeVibrations/RecoilFreeEmission.lean` | bibliographic data only |
| G. M. Palma, K.-A. Suominen, A. K. Ekert, *Quantum computers and dissipation*, [Proc. R. Soc. Lond. A 452, 567 (1996)](https://doi.org/10.1098/rspa.1996.0029) | Loss of coherence: `QuantumMechanics/OpenSystems/PureDephasing.lean` | bibliographic data only |

### Scattering of neutrons

| Source | Used for | Read |
|---|---|---|
| L. Van Hove, *Correlations in Space and Time and Born Approximation Scattering in Systems of Interacting Particles*, [Phys. Rev. 95, 249 (1954)](https://doi.org/10.1103/PhysRev.95.249); G. Placzek, *The Scattering of Neutrons by Systems of Heavy Nuclei*, [Phys. Rev. 86, 377 (1952)](https://doi.org/10.1103/PhysRev.86.377) | `CondensedMatter/NeutronScattering/VanHove.lean`, `IdealGas.lean`, the sum rule in `Superfluidity/Excitations/Feynman.lean` | bibliographic data only |
| C. T. Chudley, R. J. Elliott, *Neutron Scattering from a Liquid on a Jump Diffusion Model*, [Proc. Phys. Soc. 77, 353 (1961)](https://doi.org/10.1088/0370-1328/77/2/319) | `CondensedMatter/NeutronScattering/JumpDiffusion.lean` | bibliographic data only |

### Ferroelectrics, density waves and surface plasmons

| Source | Used for | Read |
|---|---|---|
| R. H. Lyddane, R. G. Sachs, E. Teller, *On the Polar Vibrations of Alkali Halides*, [Phys. Rev. 59, 673 (1941)](https://doi.org/10.1103/PhysRev.59.673); K. Huang, *Lattice Vibrations and Optical Waves in Ionic Crystals*, [Nature 167, 779 (1951)](https://doi.org/10.1038/167779b0) | `CondensedMatter/Ferroelectrics/{IonicCrystal,CrystalWaves,Polaritons,SeveralModes}.lean` | bibliographic data only |
| A. F. Devonshire, *Theory of barium titanate*, [Phil. Mag. 40, 1040 (1949)](https://doi.org/10.1080/14786444908561372); V. L. Ginzburg, *Phase transitions in ferroelectrics: some historical remarks*, [Phys. Usp. 44, 1037 (2001)](https://doi.org/10.1070/PU2001v044n10ABEH001021) | Landau's theory of ferroelectrics | bibliographic data only |
| W. Cochran, *Crystal Stability and the Theory of Ferroelectricity*, [Phys. Rev. Lett. 3, 412 (1959)](https://doi.org/10.1103/PhysRevLett.3.412) | The soft mode | bibliographic data only |
| P. G. de Gennes, *Collective motions of hydrogen bonds*, [Solid State Commun. 1, 132 (1963)](https://doi.org/10.1016/0038-1098%2863%2990212-6) | `CondensedMatter/Ferroelectrics/HydrogenBonds.lean` | bibliographic data only |
| W. Kohn, *Image of the Fermi Surface in the Vibration Spectrum of a Metal*, [Phys. Rev. Lett. 2, 393 (1959)](https://doi.org/10.1103/PhysRevLett.2.393) | The response of electrons on a line at `2k_F` | bibliographic data only |
| G. Grüner, A. Zawadowski, P. M. Chaikin, *Nonlinear Conductivity and Noise due to Charge-Density-Wave Depinning in NbSe₃*, [Phys. Rev. Lett. 46, 511 (1981)](https://doi.org/10.1103/PhysRevLett.46.511) | `CondensedMatter/ChargeDensityWaves/OnePhase.lean` | bibliographic data only |
| D. S. Fisher, *Sliding charge-density waves as a dynamic critical phenomenon*, [Phys. Rev. B 31, 1396 (1985)](https://doi.org/10.1103/PhysRevB.31.1396); A. A. Middleton, *Asymptotic uniqueness of the sliding state for charge-density waves*, [Phys. Rev. Lett. 68, 670 (1992)](https://doi.org/10.1103/PhysRevLett.68.670) | Pinned phases: no passing, threshold, sliding velocity | bibliographic data only |
| F. C. Frank, J. H. van der Merwe, *One-dimensional dislocations. II. Misfitting monolayers and oriented overgrowth*, [Proc. R. Soc. Lond. A 198, 216 (1949)](https://doi.org/10.1098/rspa.1949.0096) | `CondensedMatter/ChargeDensityWaves/Commensurability.lean` | bibliographic data only |
| R. H. Ritchie, *Plasma Losses by Fast Electrons in Thin Films*, [Phys. Rev. 106, 874 (1957)](https://doi.org/10.1103/PhysRev.106.874) | `Optics/SurfaceWaves/` | bibliographic data only |

### Semiconductors, emission of electrons and tunnel junctions

| Source | Used for | Read |
|---|---|---|
| A. H. Wilson, *The theory of electronic semi-conductors*, [Proc. R. Soc. Lond. A 133, 458 (1931)](https://doi.org/10.1098/rspa.1931.0162) | Electrons and holes, donors: `CondensedMatter/Semiconductors/` | bibliographic data only |
| G. H. Wannier, *The Structure of Electronic Excitation Levels in Insulating Crystals*, [Phys. Rev. 52, 191 (1937)](https://doi.org/10.1103/PhysRev.52.191); W. Kohn, J. M. Luttinger, *Theory of Donor States in Silicon*, [Phys. Rev. 98, 915 (1955)](https://doi.org/10.1103/PhysRev.98.915) | Excitons and donors as atoms of hydrogen | bibliographic data only |
| W. Schottky, *Zur Halbleitertheorie der Sperrschicht- und Spitzengleichrichter*, [Z. Phys. 113, 367 (1939)](https://doi.org/10.1007/BF01340116) | The depletion approximation | bibliographic data only |
| W. Shockley, *The Theory of p-n Junctions in Semiconductors and p-n Junction Transistors*, [Bell Syst. Tech. J. 28, 435 (1949)](https://doi.org/10.1002/j.1538-7305.1949.tb03645.x) | Junction, diode, transistor: `CondensedMatter/Semiconductors/Junctions/` | bibliographic data only |
| W. van Roosbroeck, *Theory of the Flow of Electrons and Holes in Germanium and Other Semiconductors*, [Bell Syst. Tech. J. 29, 560 (1950)](https://doi.org/10.1002/j.1538-7305.1950.tb03653.x) | The equations of drift and diffusion | bibliographic data only |
| W. van Roosbroeck, W. Shockley, *Photon-Radiative Recombination of Electrons and Holes in Germanium*, [Phys. Rev. 94, 1558 (1954)](https://doi.org/10.1103/PhysRev.94.1558) | Emission from detailed balance, for planning | bibliographic data only |
| M. G. A. Bernard, G. Duraffourg, *Laser Conditions in Semiconductors*, [Phys. Status Solidi 1, 699 (1961)](https://doi.org/10.1002/pssb.19610010703) | The condition for a laser: `CondensedMatter/Semiconductors/Light/` | bibliographic data only |
| W. Shockley, H. J. Queisser, *Detailed Balance Limit of Efficiency of p-n Junction Solar Cells*, [J. Appl. Phys. 32, 510 (1961)](https://doi.org/10.1063/1.1736034) | The limit of the solar cell | bibliographic data only |
| P. Würfel, *The chemical potential of radiation*, [J. Phys. C 15, 3967 (1982)](https://doi.org/10.1088/0022-3719/15/18/012) | Light with a chemical potential | bibliographic data only |
| S. Dushman, *Electron Emission from Metals as a Function of Temperature*, [Phys. Rev. 21, 623 (1923)](https://doi.org/10.1103/PhysRev.21.623); W. Schottky, *Über kalte und warme Elektronenentladungen*, [Z. Phys. 14, 63 (1923)](https://doi.org/10.1007/BF01340034) | Emission by heat, the image force: `CondensedMatter/ElectronEmission/` | bibliographic data only |
| R. H. Fowler, L. Nordheim, *Electron emission in intense electric fields*, [Proc. R. Soc. Lond. A 119, 173 (1928)](https://doi.org/10.1098/rspa.1928.0091); E. L. Murphy, R. H. Good, *Thermionic Emission, Field Emission, and the Transition Region*, [Phys. Rev. 102, 1464 (1956)](https://doi.org/10.1103/PhysRev.102.1464) | Emission by a field | bibliographic data only |
| C. D. Child, *Discharge From Hot CaO*, [Phys. Rev. (Series I) 32, 492 (1911)](https://doi.org/10.1103/PhysRevSeriesI.32.492); I. Langmuir, *The Effect of Space Charge and Residual Gases on Thermionic Currents in High Vacuum*, [Phys. Rev. 2, 450 (1913)](https://doi.org/10.1103/PhysRev.2.450) | The current limited by space charge: `CondensedMatter/ElectronEmission/SpaceCharge.lean` | bibliographic data only |
| W. Schottky, *Zur Halbleitertheorie der Sperrschicht- und Spitzengleichrichter*, [Z. Phys. 113, 367 (1939)](https://doi.org/10.1007/BF01340116); C. R. Crowell, S. M. Sze, *Current transport in metal-semiconductor barriers*, [Solid-State Electron. 9, 1035 (1966)](https://doi.org/10.1016/0038-1101%2866%2990127-4) | The contact of a metal and a semiconductor: `CondensedMatter/Semiconductors/Contacts/` | bibliographic data only |
| C. T. Sah, *Characteristics of the metal-oxide-semiconductor transistors*, [IEEE Trans. Electron Devices 11, 324 (1964)](https://doi.org/10.1109/T-ED.1964.15336) | `CondensedMatter/Semiconductors/FieldEffect/` | bibliographic data only |
| W. Shockley, W. T. Read, *Statistics of the Recombinations of Holes and Electrons*, [Phys. Rev. 87, 835 (1952)](https://doi.org/10.1103/PhysRev.87.835); R. N. Hall, *Electron-Hole Recombination in Germanium*, [Phys. Rev. 87, 387 (1952)](https://doi.org/10.1103/PhysRev.87.387) | `CondensedMatter/Semiconductors/Contacts/Recombination.lean` | bibliographic data only |
| J. Bardeen, *Tunnelling from a Many-Particle Point of View*, [Phys. Rev. Lett. 6, 57 (1961)](https://doi.org/10.1103/PhysRevLett.6.57); L. Esaki, *New Phenomenon in Narrow Germanium p-n Junctions*, [Phys. Rev. 109, 603 (1958)](https://doi.org/10.1103/PhysRev.109.603) | `CondensedMatter/TunnelJunctions/` | bibliographic data only |

### Disordered crystals

| Source | Used for | Read |
|---|---|---|
| P. W. Anderson, *Absence of diffusion in certain random lattices*, [Phys. Rev. 109, 1492 (1958)](https://doi.org/10.1103/PhysRev.109.1492) | The model and the claim: `CondensedMatter/AndersonLocalization/` | bibliographic data only |
| J. Fröhlich, T. Spencer, *Absence of diffusion in the Anderson tight binding model for large disorder or low energy*, [Commun. Math. Phys. 88, 151 (1983)](https://doi.org/10.1007/BF01209475) | The first proof in all dimensions; not the one used here | bibliographic data only |
| M. Aizenman, S. Molchanov, *Localization at large disorder and at extreme energies: an elementary derivation*, [Commun. Math. Phys. 157, 245 (1993)](https://doi.org/10.1007/BF02099760) | Decay of the fractional moments of the Green function | bibliographic data only |
| M. Aizenman, *Localization at weak disorder: some elementary bounds*, [Rev. Math. Phys. 6, 1163 (1994)](https://doi.org/10.1142/S0129055X94000419) | From the Green function to the eigenfunctions and the dynamics | bibliographic data only |
| G. M. Graf, *Anderson localization and the space-time characteristic of continuum states*, [J. Stat. Phys. 75, 337 (1994)](https://doi.org/10.1007/BF02186292) | The same | bibliographic data only |
| F. Wegner, *Bounds on the density of states in disordered systems*, [Z. Phys. B 44, 9 (1981)](https://doi.org/10.1007/BF01292646) | The bound for the density of states | bibliographic data only |
| M. Aizenman, S. Warzel, *Random Operators: Disorder Effects on Quantum Spectra and Dynamics* (2015), [doi:10.1090/gsm/168](https://doi.org/10.1090/gsm/168) | Overview | bibliographic data only |

### Spin glasses

| Source | Used for | Read |
|---|---|---|
| S. F. Edwards, P. W. Anderson, *Theory of spin glasses*, [J. Phys. F: Met. Phys. 5, 965 (1975)](https://doi.org/10.1088/0305-4608/5/5/017) | Random couplings: `StatisticalMechanics/SpinGlasses/` | bibliographic data only |
| D. Sherrington, S. Kirkpatrick, *Solvable model of a spin-glass*, [Phys. Rev. Lett. 35, 1792 (1975)](https://doi.org/10.1103/PhysRevLett.35.1792) | The model with couplings between all spins | bibliographic data only |
| G. Parisi, *Infinite number of order parameters for spin-glasses*, [Phys. Rev. Lett. 43, 1754 (1979)](https://doi.org/10.1103/PhysRevLett.43.1754) | The true free energy, which is not proved here | bibliographic data only |
| G. Parisi, *A sequence of approximated solutions to the S-K model for spin glasses*, [J. Phys. A: Math. Gen. 13, L115 (1980)](https://doi.org/10.1088/0305-4470/13/4/009) | The same, for planning | bibliographic data only |
| B. Derrida, *Random-energy model: limit of a family of disordered models*, [Phys. Rev. Lett. 45, 79 (1980)](https://doi.org/10.1103/PhysRevLett.45.79) | The random energy model | bibliographic data only |
| B. Derrida, *Random-energy model: an exactly solvable model of disordered systems*, [Phys. Rev. B 24, 2613 (1981)](https://doi.org/10.1103/PhysRevB.24.2613) | The same | bibliographic data only |
| H. Nishimori, *Internal energy, specific heat and correlation function of the bond-random Ising model*, [Prog. Theor. Phys. 66, 1169 (1981)](https://doi.org/10.1143/PTP.66.1169) | Exact results on a line | bibliographic data only |
| M. Aizenman, J. L. Lebowitz, D. Ruelle, *Some rigorous results on the Sherrington–Kirkpatrick spin glass model*, [Commun. Math. Phys. 112, 3 (1987)](https://doi.org/10.1007/BF01217677) | High temperature | bibliographic data only |
| F. Guerra, F. L. Toninelli, *The thermodynamic limit in mean field spin glass models*, [Commun. Math. Phys. 230, 71 (2002)](https://doi.org/10.1007/s00220-002-0699-y) | Existence of the limit | bibliographic data only |
| F. Guerra, *Broken replica symmetry bounds in the mean field spin glass model*, [Commun. Math. Phys. 233, 1 (2003)](https://doi.org/10.1007/s00220-002-0773-5) | The bound by interpolation | bibliographic data only |
| M. Talagrand, *The Parisi formula*, [Ann. Math. 163, 221 (2006)](https://doi.org/10.4007/annals.2006.163.221) | Proof of Parisi's formula, which is not treated here | bibliographic data only |

### Quantum Hall effect

| Source | Used for | Read |
|---|---|---|
| L. Landau, *Diamagnetismus der Metalle*, [Z. Phys. 64, 629 (1930)](https://doi.org/10.1007/BF01397213) | Landau levels: `CondensedMatter/QuantumHall/`; diamagnetism: `CondensedMatter/OrbitalMagnetism/` | bibliographic data only |
| K. v. Klitzing, G. Dorda, M. Pepper, *New method for high-accuracy determination of the fine-structure constant based on quantized Hall resistance*, [Phys. Rev. Lett. 45, 494 (1980)](https://doi.org/10.1103/PhysRevLett.45.494) | The quantized Hall conductance | bibliographic data only |
| R. B. Laughlin, *Quantized Hall conductivity in two dimensions*, [Phys. Rev. B 23, 5632 (1981)](https://doi.org/10.1103/PhysRevB.23.5632) | The argument with a flux through a cylinder | bibliographic data only |
| D. J. Thouless, M. Kohmoto, M. P. Nightingale, M. den Nijs, *Quantized Hall conductance in a two-dimensional periodic potential*, [Phys. Rev. Lett. 49, 405 (1982)](https://doi.org/10.1103/PhysRevLett.49.405) | The Diophantine equation for the gaps | bibliographic data only |
| I. Dana, J. E. Avron, J. Zak, *Quantised Hall conductance in a perfect crystal*, [J. Phys. C 18, L679 (1985)](https://doi.org/10.1088/0022-3719/18/22/004) | The same from magnetic translations | bibliographic data only |
| D. R. Hofstadter, *Energy levels and wave functions of Bloch electrons in rational and irrational magnetic fields*, [Phys. Rev. B 14, 2239 (1976)](https://doi.org/10.1103/PhysRevB.14.2239) | Electrons on a lattice in a magnetic field | bibliographic data only |
| J. Zak, *Magnetic translation group*, [Phys. Rev. 134, A1602 (1964)](https://doi.org/10.1103/PhysRev.134.A1602) | Magnetic translations | bibliographic data only |
| F. D. M. Haldane, E. H. Rezayi, *Periodic Laughlin–Jastrow wave functions for the fractional quantized Hall effect*, [Phys. Rev. B 31, 2529 (1985)](https://doi.org/10.1103/PhysRevB.31.2529) | The states on a torus | bibliographic data only |
| R. B. Laughlin, *Anomalous quantum Hall effect: An incompressible quantum fluid with fractionally charged excitations*, [Phys. Rev. Lett. 50, 1395 (1983)](https://doi.org/10.1103/PhysRevLett.50.1395) | Laughlin's states | bibliographic data only |
| F. D. M. Haldane, *Fractional quantization of the Hall effect: A hierarchy of incompressible quantum fluid states*, [Phys. Rev. Lett. 51, 605 (1983)](https://doi.org/10.1103/PhysRevLett.51.605) | Model interactions for these states | bibliographic data only |
| S. A. Trugman, S. Kivelson, *Exact results for the fractional quantum Hall effect with general interactions*, [Phys. Rev. B 31, 5280 (1985)](https://doi.org/10.1103/PhysRevB.31.5280) | The same | bibliographic data only |
| J. Ginibre, *Statistical ensembles of complex, quaternion, and real matrices*, [J. Math. Phys. 6, 440 (1965)](https://doi.org/10.1063/1.1704292) | The density of the filled level | bibliographic data only |

### Time reversal symmetry

| Source | Used for | Read |
|---|---|---|
| C. L. Kane, E. J. Mele, *Z₂ topological order and the quantum spin Hall effect*, [Phys. Rev. Lett. 95, 146802 (2005)](https://doi.org/10.1103/PhysRevLett.95.146802) | The invariant: `CondensedMatter/QuantumSpinHall/` | bibliographic data only |
| C. L. Kane, E. J. Mele, *Quantum spin Hall effect in graphene*, [Phys. Rev. Lett. 95, 226801 (2005)](https://doi.org/10.1103/PhysRevLett.95.226801) | Edge states without backscattering | bibliographic data only |
| L. Fu, C. L. Kane, *Time reversal polarization and a Z₂ adiabatic spin pump*, [Phys. Rev. B 74, 195312 (2006)](https://doi.org/10.1103/PhysRevB.74.195312) | The definition of the invariant that is used | bibliographic data only |
| L. Fu, C. L. Kane, *Topological insulators with inversion symmetry*, [Phys. Rev. B 76, 045302 (2007)](https://doi.org/10.1103/PhysRevB.76.045302) | The formula with the parities | bibliographic data only |
| J. E. Moore, L. Balents, *Topological invariants of time-reversal-invariant band structures*, [Phys. Rev. B 75, 121306 (2007)](https://doi.org/10.1103/PhysRevB.75.121306) | The invariant on half of the zone | bibliographic data only |
| B. A. Bernevig, T. L. Hughes, S.-C. Zhang, *Quantum spin Hall effect and topological phase transition in HgTe quantum wells*, [Science 314, 1757 (2006)](https://doi.org/10.1126/science.1133734) | The model | bibliographic data only |
| M. König et al., *Quantum spin Hall insulator state in HgTe quantum wells*, [Science 318, 766 (2007)](https://doi.org/10.1126/science.1148047) | The observation | bibliographic data only |
| C. Wu, B. A. Bernevig, S.-C. Zhang, *Helical liquid and the edge of quantum spin Hall systems*, [Phys. Rev. Lett. 96, 106401 (2006)](https://doi.org/10.1103/PhysRevLett.96.106401) | The edge states | bibliographic data only |
| T. Ando, H. Suzuura, *Presence of perfectly conducting channel in metallic carbon nanotubes*, [J. Phys. Soc. Jpn. 71, 2753 (2002)](https://doi.org/10.1143/JPSJ.71.2753) | Perfect transmission: `QuantumMechanics/TimeReversal/Scattering.lean` | bibliographic data only |

### Weyl fermions in crystals and on lattices

| Source | Used for | Read |
|---|---|---|
| H. Weyl, *Elektron und Gravitation. I*, [Z. Phys. 56, 330 (1929)](https://doi.org/10.1007/BF01339504) | The equation of massless particles of one chirality: `CondensedMatter/WeylSemimetals/Node.lean` | bibliographic data only |
| N. P. Armitage, E. J. Mele, A. Vishwanath, *Weyl and Dirac semimetals in three-dimensional solids*, [Rev. Mod. Phys. 90, 015001 (2018)](https://doi.org/10.1103/RevModPhys.90.015001) | Overview: `CondensedMatter/WeylSemimetals/` | bibliographic data only |
| H. B. Nielsen, M. Ninomiya, *Absence of neutrinos on a lattice*, [Nucl. Phys. B 185, 20 (1981)](https://doi.org/10.1016/0550-3213%2881%2990361-8) and [193, 173 (1981)](https://doi.org/10.1016/0550-3213%2881%2990524-1); *A no-go theorem for regularizing chiral fermions*, [Phys. Lett. B 105, 219 (1981)](https://doi.org/10.1016/0370-2693%2881%2991026-1) | The theorem, here for two bands with another proof: `CondensedMatter/WeylSemimetals/NielsenNinomiya.lean` | bibliographic data only |
| X. Wan, A. M. Turner, A. Vishwanath, S. Y. Savrasov, *Topological semimetal and Fermi-arc surface states in the electronic structure of pyrochlore iridates*, [Phys. Rev. B 83, 205101 (2011)](https://doi.org/10.1103/PhysRevB.83.205101); A. A. Burkov, L. Balents, *Weyl Semimetal in a Topological Insulator Multilayer*, [Phys. Rev. Lett. 107, 127205 (2011)](https://doi.org/10.1103/PhysRevLett.107.127205) | Fermi arcs, the Hall conductance: `CondensedMatter/WeylSemimetals/{FermiArcs,AnomalousHall}.lean` | bibliographic data only |
| H. B. Nielsen, M. Ninomiya, *The Adler–Bell–Jackiw anomaly and Weyl fermions in a crystal*, [Phys. Lett. B 130, 389 (1983)](https://doi.org/10.1016/0370-2693%2883%2991529-0); S. L. Adler, *Axial-Vector Vertex in Spinor Electrodynamics*, [Phys. Rev. 177, 2426 (1969)](https://doi.org/10.1103/PhysRev.177.2426); J. S. Bell, R. Jackiw, *A PCAC puzzle: π⁰→γγ in the σ-model*, [Nuovo Cimento A 60, 47 (1969)](https://doi.org/10.1007/BF02823296) | Landau levels and the anomaly: `CondensedMatter/WeylSemimetals/{LandauLevels,ChiralAnomaly}.lean` | bibliographic data only |
| A. Vilenkin, *Equilibrium parity-violating current in a magnetic field*, [Phys. Rev. D 22, 3080 (1980)](https://doi.org/10.1103/PhysRevD.22.3080); K. Fukushima, D. E. Kharzeev, H. J. Warringa, *Chiral magnetic effect*, [Phys. Rev. D 78, 074033 (2008)](https://doi.org/10.1103/PhysRevD.78.074033) | The current along a magnetic field: `CondensedMatter/WeylSemimetals/ChiralMagneticEffect.lean` | bibliographic data only |
| D. T. Son, B. Z. Spivak, *Chiral anomaly and classical negative magnetoresistance of Weyl metals*, [Phys. Rev. B 88, 104412 (2013)](https://doi.org/10.1103/PhysRevB.88.104412) | `CondensedMatter/WeylSemimetals/Magnetoconductance.lean` | bibliographic data only |
| D. Xiao, M.-C. Chang, Q. Niu, *Berry phase effects on electronic properties*, [Rev. Mod. Phys. 82, 1959 (2010)](https://doi.org/10.1103/RevModPhys.82.1959); D. T. Son, N. Yamamoto, *Berry Curvature, Triangle Anomalies, and the Chiral Magnetic Effect in Fermi Liquids*, [Phys. Rev. Lett. 109, 181602 (2012)](https://doi.org/10.1103/PhysRevLett.109.181602) | `CondensedMatter/WeylSemimetals/Semiclassical.lean` | bibliographic data only |
| K. G. Wilson, *Confinement of quarks*, [Phys. Rev. D 10, 2445 (1974)](https://doi.org/10.1103/PhysRevD.10.2445); L. H. Karsten, J. Smit, *Lattice fermions: Species doubling, chiral invariance and the triangle anomaly*, [Nucl. Phys. B 183, 103 (1981)](https://doi.org/10.1016/0550-3213%2881%2990549-6) | `ParticlePhysics/LatticeFermions/{Doubling,Wilson}.lean` | bibliographic data only |
| P. H. Ginsparg, K. G. Wilson, *A remnant of chiral symmetry on the lattice*, [Phys. Rev. D 25, 2649 (1982)](https://doi.org/10.1103/PhysRevD.25.2649); H. Neuberger, *Exactly massless quarks on the lattice*, [Phys. Lett. B 417, 141 (1998)](https://doi.org/10.1016/S0370-2693%2897%2901368-3); P. Hasenfratz, V. Laliena, F. Niedermayer, *The index theorem in QCD with a finite cut-off*, [Phys. Lett. B 427, 125 (1998)](https://doi.org/10.1016/S0370-2693%2898%2900315-3); M. Lüscher, *Exact chiral symmetry on the lattice and the Ginsparg–Wilson relation*, [Phys. Lett. B 428, 342 (1998)](https://doi.org/10.1016/S0370-2693%2898%2900423-7) | `ParticlePhysics/LatticeFermions/GinspargWilson.lean` | bibliographic data only |

### Slowly changing Hamiltonians

| Source | Used for | Read |
|---|---|---|
| M. Born, V. Fock, *Beweis des Adiabatensatzes*, [Z. Phys. 51, 165 (1928)](https://doi.org/10.1007/BF01343193) | The adiabatic theorem: `QuantumMechanics/AdiabaticTheorem/` | bibliographic data only |
| T. Kato, *On the adiabatic theorem of quantum mechanics*, [J. Phys. Soc. Jpn. 5, 435 (1950)](https://doi.org/10.1143/JPSJ.5.435) | The proof with the reduced resolvent, for levels of any multiplicity | bibliographic data only |
| M. V. Berry, *Quantal phase factors accompanying adiabatic changes*, [Proc. R. Soc. Lond. A 392, 45 (1984)](https://doi.org/10.1098/rspa.1984.0023) | Berry's phase, the spin in a rotating field | bibliographic data only |
| B. Simon, *Holonomy, the quantum adiabatic theorem, and Berry's phase*, [Phys. Rev. Lett. 51, 2167 (1983)](https://doi.org/10.1103/PhysRevLett.51.2167) | Berry's phase as a property of the loop | bibliographic data only |
| J. E. Avron, R. Seiler, L. G. Yaffe, *Adiabatic theorems and applications to the quantum Hall effect*, [Commun. Math. Phys. 110, 33 (1987)](https://doi.org/10.1007/BF01209015) | The adiabatic theorem for a group of levels: `QuantumMechanics/AdiabaticTheorem/Bands.lean` | bibliographic data only |
| F. Wilczek, A. Zee, *Appearance of gauge structure in simple dynamical systems*, [Phys. Rev. Lett. 52, 2111 (1984)](https://doi.org/10.1103/PhysRevLett.52.2111) | Degenerate levels: `QuantumMechanics/AdiabaticTheorem/WilczekZee.lean` | bibliographic data only |
| D. J. Thouless, *Quantization of particle transport*, [Phys. Rev. B 27, 6083 (1983)](https://doi.org/10.1103/PhysRevB.27.6083) | The quantized pump: `CondensedMatter/ChargePumps/` | bibliographic data only |
| R. D. King-Smith, D. Vanderbilt, *Theory of polarization of crystalline solids*, [Phys. Rev. B 47, 1651 (1993)](https://doi.org/10.1103/PhysRevB.47.1651) | The transported charge as a change of the polarization | bibliographic data only |
| J. Zak, *Berry's phase for energy bands in solids*, [Phys. Rev. Lett. 62, 2747 (1989)](https://doi.org/10.1103/PhysRevLett.62.2747) | The phase of a band behind the polarization | bibliographic data only |
| M. J. Rice, E. J. Mele, *Elementary excitations of a linearly conjugated diatomic polymer*, [Phys. Rev. Lett. 49, 1455 (1982)](https://doi.org/10.1103/PhysRevLett.49.1455) | The model of the example `ChargePumps/Examples/RiceMele.lean` | bibliographic data only |
| L. D. Landau, *Zur Theorie der Energieübertragung. II*, Phys. Z. Sowjetunion 2, 46 (1932) | The transition between two levels: `QuantumMechanics/LandauZener/` | bibliographic data only |
| C. Zener, *Non-adiabatic crossing of energy levels*, [Proc. R. Soc. Lond. A 137, 696 (1932)](https://doi.org/10.1098/rspa.1932.0165) | The same. The proof there compares two exact solutions at the time `0` instead of the asymptotic forms of parabolic cylinder functions | bibliographic data only |
| E. Majorana, *Atomi orientati in campo magnetico variabile*, [Nuovo Cimento 9, 43 (1932)](https://doi.org/10.1007/BF02960953) | The same | bibliographic data only |

### Conduction of heat in chains of oscillators

| Source | Used for | Read |
|---|---|---|
| Z. Rieder, J. L. Lebowitz, E. Lieb, *Properties of a Harmonic Crystal in a Stationary Nonequilibrium State*, [J. Math. Phys. 8, 1073 (1967)](https://doi.org/10.1063/1.1705319) | `StatisticalMechanics/HeatConduction/{ExactMoments,ExactSolution,RiederLebowitzLieb}.lean` | bibliographic data only |
| C. Bernardin, S. Olla, *Fourier's Law for a Microscopic Model of Heat Conduction*, [J. Stat. Phys. 121, 271 (2005)](https://doi.org/10.1007/s10955-005-7578-9); A. Dhar, K. Venkateshan, J. L. Lebowitz, *Heat conduction in disordered harmonic lattices with energy-conserving noise*, [Phys. Rev. E 83, 021108 (2011)](https://doi.org/10.1103/PhysRevE.83.021108) | `StatisticalMechanics/HeatConduction/{SmallCorrelations,FouriersLaw}.lean` | bibliographic data only |
| M. Bolsterli, M. Rich, W. M. Visscher, *Simulation of Nonharmonic Interactions in a Crystal by Self-Consistent Reservoirs*, [Phys. Rev. A 1, 1086 (1970)](https://doi.org/10.1103/PhysRevA.1.1086); F. Bonetto, J. L. Lebowitz, J. Lukkarinen, *Fourier's Law for a Harmonic Crystal with Self-Consistent Stochastic Reservoirs*, [J. Stat. Phys. 116, 783 (2004)](https://doi.org/10.1023/B:JOSS.0000037232.14365.10) | `StatisticalMechanics/HeatConduction/{MaximumPrinciple,GaussianStates}.lean` | bibliographic data only |
| A. Dhar, *Heat transport in low-dimensional systems*, [Adv. Phys. 57, 457 (2008)](https://doi.org/10.1080/00018730802538522); S. Lepri, R. Livi, A. Politi, *Thermal conduction in classical low-dimensional lattices*, [Phys. Rep. 377, 1 (2003)](https://doi.org/10.1016/S0370-1573%2802%2900558-6) | Overview; what is open | bibliographic data only |

### Periodically driven systems

| Source | Used for | Read |
|---|---|---|
| G. Floquet, *Sur les équations différentielles linéaires à coefficients périodiques*, [Ann. Sci. Éc. Norm. Supér. 12, 47 (1883)](https://doi.org/10.24033/asens.220) | Floquet's theorem: `QuantumMechanics/DrivenSystems/` | bibliographic data only |
| J. H. Shirley, *Solution of the Schrödinger Equation with a Hamiltonian Periodic in Time*, [Phys. Rev. 138, B979 (1965)](https://doi.org/10.1103/PhysRev.138.B979) | The same for quantum systems, quasi-energies | bibliographic data only |
| I. I. Rabi, *Space Quantization in a Gyrating Magnetic Field*, [Phys. Rev. 51, 652 (1937)](https://doi.org/10.1103/PhysRev.51.652) | The spin in a rotating field | bibliographic data only |
| W. Magnus, *On the exponential solution of differential equations for a linear operator*, [Commun. Pure Appl. Math. 7, 649 (1954)](https://doi.org/10.1002/cpa.3160070404) | The correction to the averaged Hamiltonian | bibliographic data only |
| D. H. Dunlap, V. M. Kenkre, *Dynamic localization of a charged particle moving under the influence of an electric field*, [Phys. Rev. B 34, 3625 (1986)](https://doi.org/10.1103/PhysRevB.34.3625) | Dynamical localization | bibliographic data only |
| D. A. Abanin, W. De Roeck, F. Huveneers, *Exponentially Slow Heating in Periodically Driven Many-Body Systems*, [Phys. Rev. Lett. 115, 256803 (2015)](https://doi.org/10.1103/PhysRevLett.115.256803) | The bounds for matrix elements and absorption | bibliographic data only |
| D. A. Abanin, W. De Roeck, W. W. Ho, F. Huveneers, *A Rigorous Theory of Many-Body Prethermalization for Periodically Driven and Closed Quantum Systems*, [Commun. Math. Phys. 354, 809 (2017)](https://doi.org/10.1007/s00220-017-2930-x) | Effective Hamiltonians by repeated rotating frames: `DrivenSystems/Prethermalization/` | bibliographic data only |
| D. A. Abanin, W. De Roeck, W. W. Ho, F. Huveneers, *Effective Hamiltonians, prethermalization, and slow energy absorption in periodically driven many-body systems*, [Phys. Rev. B 95, 014112 (2017)](https://doi.org/10.1103/PhysRevB.95.014112) | The same | bibliographic data only |
| T. Mori, T. Kuwahara, K. Saito, *Rigorous Bound on Energy Absorption and Generic Relaxation in Periodically Driven Quantum Systems*, [Phys. Rev. Lett. 116, 120401 (2016)](https://doi.org/10.1103/PhysRevLett.116.120401) | The bound of the heating | bibliographic data only |
| T. Kuwahara, T. Mori, K. Saito, *Floquet–Magnus theory and generic transient dynamics in periodically driven many-body quantum systems*, [Ann. Phys. 367, 96 (2016)](https://doi.org/10.1016/j.aop.2016.01.012) | The same | bibliographic data only |
| H. Watanabe, M. Oshikawa, *Absence of Quantum Time Crystals*, [Phys. Rev. Lett. 114, 251603 (2015)](https://doi.org/10.1103/PhysRevLett.114.251603) | No time crystal in the ground state | bibliographic data only |
| D. V. Else, B. Bauer, C. Nayak, *Floquet Time Crystals*, [Phys. Rev. Lett. 117, 090402 (2016)](https://doi.org/10.1103/PhysRevLett.117.090402) | The kicked Ising spins; the stability of the phase is not proved here | bibliographic data only |
| D. V. Else, B. Bauer, C. Nayak, *Prethermal Phases of Matter Protected by Time-Translation Symmetry*, [Phys. Rev. X 7, 011026 (2017)](https://doi.org/10.1103/PhysRevX.7.011026) | The emergent symmetry; the ordered phase is not proved here | bibliographic data only |
| V. Khemani, A. Lazarides, R. Moessner, S. L. Sondhi, *Phase Structure of Driven Quantum Systems*, [Phys. Rev. Lett. 116, 250401 (2016)](https://doi.org/10.1103/PhysRevLett.116.250401) | The same | bibliographic data only |

### Precision of measurements

| Source | Used for | Read |
|---|---|---|
| R. A. Fisher, *On the mathematical foundations of theoretical statistics*, [Phil. Trans. R. Soc. A 222, 309 (1922)](https://doi.org/10.1098/rsta.1922.0009) | The Fisher information: `Mathematics/FisherInformation.lean` | bibliographic data only |
| C. W. Helstrom, *Minimum mean-squared error of estimates in quantum statistics*, [Phys. Lett. A 25, 101 (1967)](https://doi.org/10.1016/0375-9601%2867%2990366-0); *Quantum detection and estimation theory*, [J. Stat. Phys. 1, 231 (1969)](https://doi.org/10.1007/BF01007479) | The bound for every measurement: `QuantumMechanics/Metrology/QuantumFisher.lean` | bibliographic data only |
| S. L. Braunstein, C. M. Caves, *Statistical distance and the geometry of quantum states*, [Phys. Rev. Lett. 72, 3439 (1994)](https://doi.org/10.1103/PhysRevLett.72.3439) | The measurement that reaches it: `QuantumMechanics/Metrology/QuantumFisher.lean` | bibliographic data only |
| V. Giovannetti, S. Lloyd, L. Maccone, *Quantum-Enhanced Measurements: Beating the Standard Quantum Limit*, [Science 306, 1330 (2004)](https://doi.org/10.1126/science.1104149); *Quantum Metrology*, [Phys. Rev. Lett. 96, 010401 (2006)](https://doi.org/10.1103/PhysRevLett.96.010401); L. Pezzé, A. Smerzi, *Entanglement, Nonlinear Dynamics, and the Heisenberg Limit*, [Phys. Rev. Lett. 102, 100401 (2009)](https://doi.org/10.1103/PhysRevLett.102.100401) | Separable and entangled probes: `QuantumMechanics/Metrology/Probes.lean`, `SpinProbes.lean` | bibliographic data only |
| D. J. Wineland, J. J. Bollinger, W. M. Itano, F. L. Moore, D. J. Heinzen, *Spin squeezing and reduced quantum noise in spectroscopy*, [Phys. Rev. A 46, R6797 (1992)](https://doi.org/10.1103/PhysRevA.46.R6797); A. Sørensen, L.-M. Duan, J. I. Cirac, P. Zoller, *Many-particle entanglement with Bose–Einstein condensates*, [Nature 409, 63 (2001)](https://doi.org/10.1038/35051038) | Spin squeezing: `QuantumMechanics/Metrology/SpinProbes.lean` | bibliographic data only |
| S. F. Huelga, C. Macchiavello, T. Pellizzari, A. K. Ekert, M. B. Plenio, J. I. Cirac, *Improvement of Frequency Standards with Quantum Entanglement*, [Phys. Rev. Lett. 79, 3865 (1997)](https://doi.org/10.1103/PhysRevLett.79.3865) | `QuantumMechanics/Metrology/DephasingPrecision.lean` | bibliographic data only |
| L. Mandelstam, I. Tamm, *The Uncertainty Relation Between Energy and Time in Non-relativistic Quantum Mechanics* (1945), [reprint](https://doi.org/10.1007/978-3-642-74626-0_8); J. Anandan, Y. Aharonov, *Geometry of quantum evolution*, [Phys. Rev. Lett. 65, 1697 (1990)](https://doi.org/10.1103/PhysRevLett.65.1697) | `QuantumMechanics/Metrology/TimeEnergy.lean` | bibliographic data only |
| C. M. Caves, *Quantum-mechanical noise in an interferometer*, [Phys. Rev. D 23, 1693 (1981)](https://doi.org/10.1103/PhysRevD.23.1693); C. M. Caves, K. S. Thorne, R. W. P. Drever, V. D. Sandberg, M. Zimmermann, *On the measurement of a weak classical force coupled to a quantum-mechanical oscillator. I*, [Rev. Mod. Phys. 52, 341 (1980)](https://doi.org/10.1103/RevModPhys.52.341) | `QuantumMechanics/Metrology/Interferometry.lean`, `FreeMass.lean` | bibliographic data only |
| L. Pezzè, A. Smerzi, M. K. Oberthaler, R. Schmied, P. Treutlein, *Quantum metrology with nonclassical states of atomic ensembles*, [Rev. Mod. Phys. 90, 035005 (2018)](https://doi.org/10.1103/RevModPhys.90.035005); G. Tóth, I. Apellaniz, *Quantum metrology from a quantum information science perspective*, [J. Phys. A 47, 424006 (2014)](https://doi.org/10.1088/1751-8113/47/42/424006) | Overview | bibliographic data only |
| P. Salamon, R. S. Berry, *Thermodynamic Length and Dissipated Availability*, [Phys. Rev. Lett. 51, 1127 (1983)](https://doi.org/10.1103/PhysRevLett.51.1127); G. E. Crooks, *Measuring Thermodynamic Length*, [Phys. Rev. Lett. 99, 100602 (2007)](https://doi.org/10.1103/PhysRevLett.99.100602) | `StatisticalMechanics/InformationGeometry/Relaxation.lean` | bibliographic data only |
| S. Ito, *Stochastic Thermodynamic Interpretation of Information Geometry*, [Phys. Rev. Lett. 121, 030605 (2018)](https://doi.org/10.1103/PhysRevLett.121.030605); S. Ito, A. Dechant, *Stochastic Time Evolution, Information Geometry, and the Cramér-Rao Bound*, [Phys. Rev. X 10, 021056 (2020)](https://doi.org/10.1103/PhysRevX.10.021056); S. B. Nicholson, L. P. García-Pintos, A. del Campo, J. R. Green, *Time–information uncertainty relations in thermodynamics*, [Nature Phys. 16, 1211 (2020)](https://doi.org/10.1038/s41567-020-0981-y) | `StatisticalMechanics/InformationGeometry/SpeedLimit.lean` | bibliographic data only |

### Quantum computation, entanglement and cryptography

| Source | Used for | Read |
|---|---|---|
| D. Deutsch, R. Jozsa, *Rapid solution of problems by quantum computation*, [Proc. R. Soc. Lond. A 439, 553 (1992)](https://doi.org/10.1098/rspa.1992.0167); E. Bernstein, U. Vazirani, *Quantum Complexity Theory*, [SIAM J. Comput. 26, 1411 (1997)](https://doi.org/10.1137/S0097539796300921) | `QuantumMechanics/Computation/BernsteinVazirani.lean` | bibliographic data only |
| L. K. Grover, *Quantum Mechanics Helps in Searching for a Needle in a Haystack*, [Phys. Rev. Lett. 79, 325 (1997)](https://doi.org/10.1103/PhysRevLett.79.325); C. H. Bennett, E. Bernstein, G. Brassard, U. Vazirani, *Strengths and Weaknesses of Quantum Computing*, [SIAM J. Comput. 26, 1510 (1997)](https://doi.org/10.1137/S0097539796300933) | `QuantumMechanics/Computation/Grover.lean`, `SearchOptimality.lean` | bibliographic data only |
| P. W. Shor, *Polynomial-Time Algorithms for Prime Factorization and Discrete Logarithms on a Quantum Computer*, [SIAM J. Comput. 26, 1484 (1997)](https://doi.org/10.1137/S0097539795293172); R. Cleve, A. Ekert, C. Macchiavello, M. Mosca, *Quantum algorithms revisited*, [Proc. R. Soc. Lond. A 454, 339 (1998)](https://doi.org/10.1098/rspa.1998.0164) | `QuantumMechanics/Computation/{Fourier,PhaseEstimation,PeriodFinding}.lean`, `Mathematics/PeriodFactors.lean` | bibliographic data only |
| R. F. Werner, *Quantum states with Einstein-Podolsky-Rosen correlations admitting a hidden-variable model*, [Phys. Rev. A 40, 4277 (1989)](https://doi.org/10.1103/PhysRevA.40.4277); A. Peres, *Separability Criterion for Density Matrices*, [Phys. Rev. Lett. 77, 1413 (1996)](https://doi.org/10.1103/PhysRevLett.77.1413) | `QuantumMechanics/Entanglement/{Separable,Werner}.lean` | bibliographic data only |
| C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin, B. M. Terhal, *Unextendible Product Bases and Bound Entanglement*, [Phys. Rev. Lett. 82, 5385 (1999)](https://doi.org/10.1103/PhysRevLett.82.5385); P. Horodecki, *Separability criterion and inseparable mixed states with positive partial transposition*, [Phys. Lett. A 232, 333 (1997)](https://doi.org/10.1016/S0375-9601%2897%2900416-7) | `QuantumMechanics/Entanglement/Tiles.lean` | bibliographic data only |
| B. Toner, *Monogamy of non-local quantum correlations*, [Proc. R. Soc. A 465, 59 (2009)](https://doi.org/10.1098/rspa.2008.0149); C. H. Bennett, S. J. Wiesner, *Communication via one- and two-particle operators on Einstein-Podolsky-Rosen states*, [Phys. Rev. Lett. 69, 2881 (1992)](https://doi.org/10.1103/PhysRevLett.69.2881) | `QuantumMechanics/Entanglement/{Monogamy,DenseCoding}.lean` | bibliographic data only |
| C. H. Bennett, G. Brassard, *Quantum cryptography: Public key distribution and coin tossing*, [Theor. Comput. Sci. 560, 7 (2014), reprint of the paper of 1984](https://doi.org/10.1016/j.tcs.2014.05.025); C. H. Bennett, G. Brassard, N. D. Mermin, *Quantum cryptography without Bell's theorem*, [Phys. Rev. Lett. 68, 557 (1992)](https://doi.org/10.1103/PhysRevLett.68.557) | `QuantumMechanics/Cryptography/` | bibliographic data only |

### Quantum codes

| Source | Used for | Read |
|---|---|---|
| P. W. Shor, *Scheme for reducing decoherence in quantum computer memory*, [Phys. Rev. A 52, R2493 (1995)](https://doi.org/10.1103/PhysRevA.52.R2493); E. Knill, R. Laflamme, *Theory of quantum error-correcting codes*, [Phys. Rev. A 55, 900 (1997)](https://doi.org/10.1103/PhysRevA.55.900) | `QuantumMechanics/QuantumCodes/{Basic,Recovery,Shor}.lean` | bibliographic data only |
| A. R. Calderbank, P. W. Shor, *Good quantum error-correcting codes exist*, [Phys. Rev. A 54, 1098 (1996)](https://doi.org/10.1103/PhysRevA.54.1098); A. M. Steane, *Error Correcting Codes in Quantum Theory*, [Phys. Rev. Lett. 77, 793 (1996)](https://doi.org/10.1103/PhysRevLett.77.793) | `QuantumMechanics/QuantumCodes/{CalderbankShorSteane,Steane}.lean` | bibliographic data only |
| D. Gottesman, *Class of quantum error-correcting codes saturating the quantum Hamming bound*, [Phys. Rev. A 54, 1862 (1996)](https://doi.org/10.1103/PhysRevA.54.1862); R. Laflamme, C. Miquel, J. P. Paz, W. H. Zurek, *Perfect Quantum Error Correcting Code*, [Phys. Rev. Lett. 77, 198 (1996)](https://doi.org/10.1103/PhysRevLett.77.198) | `QuantumMechanics/QuantumCodes/{Stabilizer,FiveQubit}.lean`, `QuantumMechanics/QuantumCodes/Bounds/Hamming.lean` | bibliographic data only |
| N. J. Cerf, R. Cleve, *Information-theoretic interpretation of quantum error-correcting codes*, [Phys. Rev. A 56, 1721 (1997)](https://doi.org/10.1103/PhysRevA.56.1721) | `QuantumMechanics/QuantumCodes/Bounds/{Decoupling,Singleton}.lean` | bibliographic data only |
| B. Eastin, E. Knill, *Restrictions on Transversal Encoded Quantum Gate Sets*, [Phys. Rev. Lett. 102, 110502 (2009)](https://doi.org/10.1103/PhysRevLett.102.110502) | `QuantumMechanics/QuantumCodes/Bounds/EastinKnill.lean` | bibliographic data only |
| E. Knill, R. Laflamme, W. H. Zurek, *Resilient Quantum Computation*, [Science 279, 342 (1998)](https://doi.org/10.1126/science.279.5349.342) | `QuantumMechanics/QuantumCodes/Concatenation.lean` | bibliographic data only |
| E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, [J. Math. Phys. 43, 4452 (2002)](https://doi.org/10.1063/1.1499754); A. G. Fowler, *Proof of Finite Surface Code Threshold for Matching*, [Phys. Rev. Lett. 109, 180502 (2012)](https://doi.org/10.1103/PhysRevLett.109.180502) | `CondensedMatter/ToricCode/RandomErrors/` | bibliographic data only |

### Phase space, gauge potentials and contextuality

| Source | Used for | Read |
|---|---|---|
| E. Wigner, *On the Quantum Correction For Thermodynamic Equilibrium*, [Phys. Rev. 40, 749 (1932)](https://doi.org/10.1103/PhysRev.40.749); J. E. Moyal, *Quantum mechanics as a statistical theory*, [Math. Proc. Camb. Philos. Soc. 45, 99 (1949)](https://doi.org/10.1017/S0305004100000487); A. Royer, *Wigner function as the expectation value of a parity operator*, [Phys. Rev. A 15, 449 (1977)](https://doi.org/10.1103/PhysRevA.15.449) | `QuantumMechanics/PhaseSpace/` | bibliographic data only |
| Y. Aharonov, D. Bohm, *Significance of Electromagnetic Potentials in the Quantum Theory*, [Phys. Rev. 115, 485 (1959)](https://doi.org/10.1103/PhysRev.115.485); N. Byers, C. N. Yang, *Theoretical Considerations Concerning Quantized Magnetic Flux in Superconducting Cylinders*, [Phys. Rev. Lett. 7, 46 (1961)](https://doi.org/10.1103/PhysRevLett.7.46); M. Büttiker, Y. Imry, R. Landauer, *Josephson behavior in small normal one-dimensional rings*, [Phys. Lett. A 96, 365 (1983)](https://doi.org/10.1016/0375-9601%2883%2990011-7) | `QuantumMechanics/GaugePotentials/{Ring,Solenoid}.lean` | bibliographic data only |
| P. A. M. Dirac, *Quantised singularities in the electromagnetic field*, [Proc. R. Soc. Lond. A 133, 60 (1931)](https://doi.org/10.1098/rspa.1931.0130); T. T. Wu, C. N. Yang, *Concept of nonintegrable phase factors and global formulation of gauge fields*, [Phys. Rev. D 12, 3845 (1975)](https://doi.org/10.1103/PhysRevD.12.3845) | `QuantumMechanics/GaugePotentials/{Monopole,Solenoid}.lean` | bibliographic data only |
| S. Kochen, E. P. Specker, *The Problem of Hidden Variables in Quantum Mechanics*, [Indiana Univ. Math. J. 17, 59 (1967)](https://doi.org/10.1512/iumj.1968.17.17004); A. Cabello, J. M. Estebaranz, G. García-Alcaine, *Bell-Kochen-Specker theorem: A proof with 18 vectors*, [Phys. Lett. A 212, 183 (1996)](https://doi.org/10.1016/0375-9601%2896%2900134-X) | `QuantumMechanics/Contextuality/KochenSpecker.lean` | bibliographic data only |
| A. A. Klyachko, M. A. Can, S. Binicioğlu, A. S. Shumovsky, *Simple Test for Hidden Variables in Spin-1 Systems*, [Phys. Rev. Lett. 101, 020403 (2008)](https://doi.org/10.1103/PhysRevLett.101.020403); B.-G. Englert, *Fringe Visibility and Which-Way Information: An Inequality*, [Phys. Rev. Lett. 77, 2154 (1996)](https://doi.org/10.1103/PhysRevLett.77.2154) | `QuantumMechanics/Contextuality/{Pentagon,PathInterference}.lean` | bibliographic data only |

### Open quantum systems

| Source | Used for | Read |
|---|---|---|
| G. Lindblad, *On the generators of quantum dynamical semigroups*, [Commun. Math. Phys. 48, 119 (1976)](https://doi.org/10.1007/BF01608499) | The Lindblad equation: `QuantumMechanics/OpenSystems/` | bibliographic data only |
| V. Gorini, A. Kossakowski, E. C. G. Sudarshan, *Completely positive dynamical semigroups of N-level systems*, [J. Math. Phys. 17, 821 (1976)](https://doi.org/10.1063/1.522979) | The same, and the bounds on relaxation times | bibliographic data only |
| E. B. Davies, *Markovian master equations*, [Commun. Math. Phys. 39, 91 (1974)](https://doi.org/10.1007/BF01608389) | Relaxation to equilibrium | bibliographic data only |
| H. Spohn, *Entropy production for quantum dynamical semigroups*, [J. Math. Phys. 19, 1227 (1978)](https://doi.org/10.1063/1.523789) | Entropy production | bibliographic data only |
| J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation systems*, [Rev. Mod. Phys. 48, 571 (1976)](https://doi.org/10.1103/RevModPhys.48.571) | Relaxation of the classical master equation | bibliographic data only |
| S. Attal, Y. Pautrat, *From repeated to continuous quantum interactions*, [Ann. Henri Poincaré 7, 59 (2006)](https://doi.org/10.1007/s00023-005-0242-8) | Repeated collisions | bibliographic data only |
| B. Misra, E. C. G. Sudarshan, *The Zeno's paradox in quantum theory*, [J. Math. Phys. 18, 756 (1977)](https://doi.org/10.1063/1.523304) | Frequent measurements | bibliographic data only |
| F. Bloch, *Nuclear induction*, [Phys. Rev. 70, 460 (1946)](https://doi.org/10.1103/PhysRev.70.460) | The two relaxation times | bibliographic data only |
| H.-P. Breuer, F. Petruccione, *The Theory of Open Quantum Systems* (2002), [doi:10.1093/acprof:oso/9780199213900.001.0001](https://doi.org/10.1093/acprof:oso/9780199213900.001.0001) | Overview | bibliographic data only |

### Magnetic resonance

| Source | Used for | Read |
|---|---|---|
| F. Bloch, *Nuclear Induction*, [Phys. Rev. 70, 460 (1946)](https://doi.org/10.1103/PhysRev.70.460); R. R. Ernst, W. A. Anderson, *Application of Fourier Transform Spectroscopy to Magnetic Resonance*, [Rev. Sci. Instrum. 37, 93 (1966)](https://doi.org/10.1063/1.1719961) | Bloch's equations and pulses: `QuantumMechanics/MagneticResonance/{Bloch,Stationary,Pulses}.lean` | bibliographic data only |
| E. L. Hahn, *Spin Echoes*, [Phys. Rev. 80, 580 (1950)](https://doi.org/10.1103/PhysRev.80.580); H. Y. Carr, E. M. Purcell, *Effects of Diffusion on Free Precession in Nuclear Magnetic Resonance Experiments*, [Phys. Rev. 94, 630 (1954)](https://doi.org/10.1103/PhysRev.94.630) | Echoes: `QuantumMechanics/MagneticResonance/{Echoes,SpinDiffusionEcho}.lean` | bibliographic data only |
| P. C. Lauterbur, *Image Formation by Induced Local Interactions: Examples Employing Nuclear Magnetic Resonance*, [Nature 242, 190 (1973)](https://doi.org/10.1038/242190a0) | Images: `QuantumMechanics/MagneticResonance/Imaging.lean` | bibliographic data only |
| P. W. Anderson, *A Mathematical Model for the Narrowing of Spectral Lines by Exchange or Motion*, [J. Phys. Soc. Jpn. 9, 316 (1954)](https://doi.org/10.1143/JPSJ.9.316); R. Kubo, *Note on the Stochastic Theory of Resonance Absorption*, [J. Phys. Soc. Jpn. 9, 935 (1954)](https://doi.org/10.1143/JPSJ.9.935) | Narrowing by motion: `QuantumMechanics/MagneticResonance/{GaussianNarrowing,MotionalNarrowing,ExchangeNarrowing,ExchangeLineShape}.lean` | bibliographic data only |
| N. Bloembergen, E. M. Purcell, R. V. Pound, *Relaxation Effects in Nuclear Magnetic Resonance Absorption*, [Phys. Rev. 73, 679 (1948)](https://doi.org/10.1103/PhysRev.73.679) | Relaxation by a fluctuating field: `QuantumMechanics/MagneticResonance/FluctuatingField.lean` | bibliographic data only |
| J. H. Van Vleck, *The Dipolar Broadening of Magnetic Resonance Lines in Crystals*, [Phys. Rev. 74, 1168 (1948)](https://doi.org/10.1103/PhysRev.74.1168) | The second moment: `QuantumMechanics/MagneticResonance/{InductionSignal,VanVleck,IsingSolid}.lean` | bibliographic data only |
| L. Viola, E. Knill, S. Lloyd, *Dynamical Decoupling of Open Quantum Systems*, [Phys. Rev. Lett. 82, 2417 (1999)](https://doi.org/10.1103/PhysRevLett.82.2417); G. S. Uhrig, *Keeping a Quantum Bit Alive by Optimized π-Pulse Sequences*, [Phys. Rev. Lett. 98, 100504 (2007)](https://doi.org/10.1103/PhysRevLett.98.100504) | Pulses that protect a spin: `QuantumMechanics/MagneticResonance/DynamicalDecoupling.lean` | bibliographic data only |
| F. Bloch, A. Siegert, *Magnetic Resonance for Nonrotating Fields*, [Phys. Rev. 57, 522 (1940)](https://doi.org/10.1103/PhysRev.57.522); R. K. Wangsness, F. Bloch, *The Dynamical Theory of Nuclear Induction*, [Phys. Rev. 89, 728 (1953)](https://doi.org/10.1103/PhysRev.89.728) | Not formalized; cited as the next steps | bibliographic data only |

### Friction, noise and decay from reversible motion

| Source | Used for | Read |
|---|---|---|
| G. W. Ford, M. Kac, P. Mazur, *Statistical mechanics of assemblies of coupled oscillators*, [J. Math. Phys. 6, 504 (1965)](https://doi.org/10.1063/1.1704304) | A particle in a bath of oscillators: `StatisticalMechanics/HeatBaths/` | bibliographic data only |
| R. Zwanzig, *Nonlinear generalized Langevin equations*, [J. Stat. Phys. 9, 215 (1973)](https://doi.org/10.1007/BF01008729) | The exact elimination of the bath | bibliographic data only |
| R. Kubo, *The fluctuation-dissipation theorem*, [Rep. Prog. Phys. 29, 255 (1966)](https://doi.org/10.1088/0034-4885/29/1/306) | The relation between the random force and the friction | bibliographic data only |
| P. A. M. Dirac, *The quantum theory of the emission and absorption of radiation*, [Proc. R. Soc. Lond. A 114, 243 (1927)](https://doi.org/10.1098/rspa.1927.0039) | The rate of transitions into a continuum: `QuantumMechanics/DecayingStates/` | bibliographic data only |
| V. Weisskopf, E. Wigner, *Berechnung der natürlichen Linienbreite auf Grund der Diracschen Lichttheorie*, [Z. Phys. 63, 54 (1930)](https://doi.org/10.1007/BF01336768) | Exponential decay | bibliographic data only |
| K. O. Friedrichs, *On the perturbation of continuous spectra*, [Commun. Pure Appl. Math. 1, 361 (1948)](https://doi.org/10.1002/cpa.3160010404) | The model of levels and a continuum | bibliographic data only |
| L. van Hove, *Quantum-mechanical perturbations giving rise to a statistical transport equation*, [Physica 21, 517 (1954)](https://doi.org/10.1016/S0031-8914(54)92646-4) | The limit of weak coupling and long times | bibliographic data only |

### Equilibration of isolated quantum systems

| Source | Used for | Read |
|---|---|---|
| P. Reimann, *Foundation of statistical mechanics under experimentally realistic conditions*, [Phys. Rev. Lett. 101, 190403 (2008)](https://doi.org/10.1103/PhysRevLett.101.190403) | Equilibration on average: `StatisticalMechanics/ClosedQuantumSystems/Equilibration.lean` | bibliographic data only |
| N. Linden, S. Popescu, A. J. Short, A. Winter, *Quantum mechanical evolution towards thermal equilibrium*, [Phys. Rev. E 79, 061103 (2009)](https://doi.org/10.1103/PhysRevE.79.061103) | Subsystems | bibliographic data only |
| A. J. Short, *Equilibration of quantum systems and subsystems*, [New J. Phys. 13, 053009 (2011)](https://doi.org/10.1088/1367-2630/13/5/053009) | The bounds for observables and subsystems | bibliographic data only |
| A. J. Short, T. C. Farrelly, *Quantum equilibration in finite time*, [New J. Phys. 14, 013063 (2012)](https://doi.org/10.1088/1367-2630/14/1/013063) | Degenerate energies and gaps, finite times | bibliographic data only |
| S. Popescu, A. J. Short, A. Winter, *Entanglement and the foundations of statistical mechanics*, [Nat. Phys. 2, 754 (2006)](https://doi.org/10.1038/nphys444) | Typicality of the reduced state: `StatisticalMechanics/ClosedQuantumSystems/Typicality.lean` | bibliographic data only |
| S. Goldstein, J. L. Lebowitz, R. Tumulka, N. Zanghì, *Canonical typicality*, [Phys. Rev. Lett. 96, 050403 (2006)](https://doi.org/10.1103/PhysRevLett.96.050403) | The same | bibliographic data only |
| E. Lubkin, *Entropy of an n-system from its correlation with a k-reservoir*, [J. Math. Phys. 19, 1028 (1978)](https://doi.org/10.1063/1.523763) | The mean purity of a part of a random state | bibliographic data only |
| P. Bocchieri, A. Loinger, *Quantum recurrence theorem*, [Phys. Rev. 107, 337 (1957)](https://doi.org/10.1103/PhysRev.107.337) | Recurrence | bibliographic data only |
| J. M. Deutsch, *Quantum statistical mechanics in a closed system*, [Phys. Rev. A 43, 2046 (1991)](https://doi.org/10.1103/PhysRevA.43.2046) | Thermalization of eigenstates: `StatisticalMechanics/ClosedQuantumSystems/Thermalization.lean` | bibliographic data only |
| M. Srednicki, *Chaos and quantum thermalization*, [Phys. Rev. E 50, 888 (1994)](https://doi.org/10.1103/PhysRevE.50.888) | The same | bibliographic data only |
| P. Mazur, *Non-ergodicity of phase functions in certain systems*, [Physica 43, 533 (1969)](https://doi.org/10.1016/0031-8914(69)90185-2) | Conserved quantities: `StatisticalMechanics/ClosedQuantumSystems/Mazur.lean` | bibliographic data only |

### Random matrices and quantum chaos

| Source | Used for | Read |
|---|---|---|
| E. P. Wigner, *Characteristic Vectors of Bordered Matrices With Infinite Dimensions*, [Ann. Math. 62, 548 (1955)](https://doi.org/10.2307/1970079); *On the Distribution of the Roots of Certain Symmetric Matrices*, [Ann. Math. 67, 325 (1958)](https://doi.org/10.2307/1970008); L. A. Pastur, *On the spectrum of random matrices*, [Theor. Math. Phys. 10, 67 (1972)](https://doi.org/10.1007/BF01035768) | The semicircle law: `QuantumMechanics/QuantumChaos/SemicircleLaw.lean` | bibliographic data only |
| F. J. Dyson, *Statistical Theory of the Energy Levels of Complex Systems. I*, [J. Math. Phys. 3, 140 (1962)](https://doi.org/10.1063/1.1703773); *The Threefold Way*, [J. Math. Phys. 3, 1199 (1962)](https://doi.org/10.1063/1.1703863) | The ensembles and their symmetry | bibliographic data only |
| C. E. Porter, N. Rosenzweig, *Statistical properties of atomic and nuclear spectra*, Ann. Acad. Sci. Fenn. A VI 44 (1960) | Independent entries: `QuantumMechanics/QuantumChaos/IndependentEntries.lean` | bibliographic data only |
| C. E. Porter, R. G. Thomas, *Fluctuations of Nuclear Reaction Widths*, [Phys. Rev. 104, 483 (1956)](https://doi.org/10.1103/PhysRev.104.483) | Resonance widths: `QuantumMechanics/QuantumChaos/PorterThomas.lean` | bibliographic data only |
| M. V. Berry, M. Tabor, *Level clustering in the regular spectrum*, [Proc. R. Soc. Lond. A 356, 375 (1977)](https://doi.org/10.1098/rspa.1977.0140); O. Bohigas, M. J. Giannoni, C. Schmit, *Characterization of Chaotic Quantum Spectra and Universality of Level Fluctuation Laws*, [Phys. Rev. Lett. 52, 1 (1984)](https://doi.org/10.1103/PhysRevLett.52.1) | The conjectures for regular and for chaotic systems; not formalized | bibliographic data only |
| H. U. Baranger, P. A. Mello, *Mesoscopic transport through chaotic cavities: A random S-matrix theory approach*, [Phys. Rev. Lett. 73, 142 (1994)](https://doi.org/10.1103/PhysRevLett.73.142); R. A. Jalabert, J.-L. Pichard, C. W. J. Beenakker, *Universal Quantum Signatures of Chaos in Ballistic Transport*, [Europhys. Lett. 27, 255 (1994)](https://doi.org/10.1209/0295-5075/27/4/001); C. W. J. Beenakker, *Random-matrix theory of quantum transport*, [Rev. Mod. Phys. 69, 731 (1997)](https://doi.org/10.1103/RevModPhys.69.731) | Conductance and noise of a cavity: `QuantumMechanics/QuantumChaos/ChaoticCavity.lean`, `CavityNoise.lean` | bibliographic data only |
| L. D'Alessio, Y. Kafri, A. Polkovnikov, M. Rigol, *From quantum chaos and eigenstate thermalization to statistical mechanics and thermodynamics*, [Adv. Phys. 65, 239 (2016)](https://doi.org/10.1080/00018732.2016.1198134) | Random eigenvectors: `QuantumMechanics/QuantumChaos/EigenvectorThermalization.lean` (with the article of Deutsch cited above) | bibliographic data only |

### Pendulum, three bodies and slow changes

| Source | Used for | Read |
|---|---|---|
| G. Almkvist, B. Berndt, *Gauss, Landen, Ramanujan, the Arithmetic-Geometric Mean, Ellipses, π, and the Ladies Diary*, [Am. Math. Mon. 95, 585 (1988)](https://doi.org/10.2307/2323302) | The period of the pendulum: `ClassicalMechanics/Pendulum/Period.lean`, `Mathematics/GaussAGM.lean` | bibliographic data only |
| L. Foucault, *Démonstration physique du mouvement de rotation de la Terre au moyen du pendule*, C. R. Acad. Sci. Paris 32, 135 (1851) | `ClassicalMechanics/RotatingFrames/Foucault.lean` | bibliographic data only |
| G. W. Hill, *Researches in the Lunar Theory*, [Am. J. Math. 1, 5 (1878)](https://doi.org/10.2307/2369430) | `ClassicalMechanics/ThreeBodies/Restricted.lean` | bibliographic data only |
| E. J. Routh, *On Laplace's Three Particles, with a Supplement on the Stability of Steady Motion*, [Proc. Lond. Math. Soc. s1-6, 86 (1874)](https://doi.org/10.1112/plms/s1-6.1.86) | `ClassicalMechanics/ThreeBodies/Stability.lean` | bibliographic data only |
| Lord Rayleigh, *On the pressure of vibrations*, [Philos. Mag. 3, 338 (1902)](https://doi.org/10.1080/14786440209462769); M. Kruskal, *Asymptotic Theory of Hamiltonian and other Systems with all Solutions Nearly Periodic*, [J. Math. Phys. 3, 806 (1962)](https://doi.org/10.1063/1.1724285) | `ClassicalMechanics/SlowChanges/Adiabatic.lean` | bibliographic data only |

### Currents, circuits and charges in fields

| Source | Used for | Read |
|---|---|---|
| F. E. Neumann, *Allgemeine Gesetze der inducirten elektrischen Ströme*, [Ann. Phys. 143, 31 (1846)](https://doi.org/10.1002/andp.18461430103) | `Electromagnetism/Magnetostatics/{ClosedWires,Inductance}.lean` | bibliographic data only |
| G. Kirchhoff, *Ueber den Durchgang eines elektrischen Stromes durch eine Ebene, insbesondere durch eine kreisförmige*, [Ann. Phys. 140, 497 (1845)](https://doi.org/10.1002/andp.18451400402); *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der linearen Vertheilung galvanischer Ströme geführt wird*, [Ann. Phys. 148, 497 (1847)](https://doi.org/10.1002/andp.18471481202) | `Electromagnetism/Circuits/{Kirchhoff,Network}.lean` | bibliographic data only |
| J. B. Johnson, *Thermal Agitation of Electricity in Conductors*, [Phys. Rev. 32, 97 (1928)](https://doi.org/10.1103/PhysRev.32.97); H. Nyquist, *Thermal Agitation of Electric Charge in Conductors*, [Phys. Rev. 32, 110 (1928)](https://doi.org/10.1103/PhysRev.32.110) | `Electromagnetism/Circuits/Noise.lean` | bibliographic data only |
| E. Fermi, *On the Origin of the Cosmic Radiation*, [Phys. Rev. 75, 1169 (1949)](https://doi.org/10.1103/PhysRev.75.1169); T. G. Northrop, E. Teller, *Stability of the Adiabatic Motion of Charged Particles in the Earth's Field*, [Phys. Rev. 117, 215 (1960)](https://doi.org/10.1103/PhysRev.117.215) | `Electromagnetism/ChargesInFields/{GradientDrift,AdiabaticInvariant,Mirror}.lean` | bibliographic data only |
| P. A. Čerenkov, *Visible Radiation Produced by Electrons Moving in a Medium with Velocities Exceeding that of Light*, [Phys. Rev. 52, 378 (1937)](https://doi.org/10.1103/PhysRev.52.378); I. M. Frank, I. E. Tamm, *Coherent Visible Radiation of Fast Electrons Passing Through Matter*, C. R. Acad. Sci. URSS 14, 109 (1937) | `Electromagnetism/Cherenkov/` | bibliographic data only |

### Accelerators and particle beams

| Source | Used for | Read |
|---|---|---|
| D. W. Kerst, R. Serber, *Electronic Orbits in the Induction Accelerator*, [Phys. Rev. 60, 53 (1941)](https://doi.org/10.1103/PhysRev.60.53) | `Electromagnetism/ParticleBeams/Focusing/WeakFocusing.lean`, `Acceleration/Betatron.lean` | bibliographic data only |
| E. D. Courant, M. S. Livingston, H. S. Snyder, *The Strong-Focusing Synchroton—A New High Energy Accelerator*, [Phys. Rev. 88, 1190 (1952)](https://doi.org/10.1103/PhysRev.88.1190); E. D. Courant, H. S. Snyder, *Theory of the alternating-gradient synchrotron*, [Ann. Phys. 3, 1 (1958)](https://doi.org/10.1016/0003-4916%2858%2990012-5) | `Electromagnetism/ParticleBeams/Focusing/` | bibliographic data only |
| H. A. Bethe, M. E. Rose, *The Maximum Energy Obtainable from the Cyclotron*, [Phys. Rev. 52, 1254 (1937)](https://doi.org/10.1103/PhysRev.52.1254.2) | `Electromagnetism/ParticleBeams/Acceleration/Cyclotron.lean` | bibliographic data only |
| E. M. McMillan, *The Synchrotron—A Proposed High Energy Particle Accelerator*, [Phys. Rev. 68, 143 (1945)](https://doi.org/10.1103/PhysRev.68.143) | `Electromagnetism/ParticleBeams/Acceleration/PhaseStability.lean`, `Bucket.lean` | bibliographic data only |
| K. W. Robinson, *Radiation effects in circular electron accelerators*, [Phys. Rev. 111, 373 (1958)](https://doi.org/10.1103/PhysRev.111.373) | `Electromagnetism/ParticleBeams/RadiationSources/RadiationDamping.lean` | bibliographic data only |
| H. Motz, *Applications of the radiation from fast electron beams*, [J. Appl. Phys. 22, 527 (1951)](https://doi.org/10.1063/1.1700002) | `Electromagnetism/ParticleBeams/RadiationSources/Undulator.lean`, `UndulatorSpectrum.lean` | bibliographic data only |
| J. M. J. Madey, *Stimulated emission of bremsstrahlung in a periodic magnetic field*, [J. Appl. Phys. 42, 1906 (1971)](https://doi.org/10.1063/1.1660466); J. M. J. Madey, *Relationship between mean radiated energy, mean squared radiated energy and spontaneous power spectrum in a power series expansion of the equations of motion in a free-electron laser*, [Nuovo Cimento B 50, 64 (1979)](https://doi.org/10.1007/BF02737622) | `Electromagnetism/ParticleBeams/RadiationSources/SmallGain.lean`, `Pendulum.lean` | bibliographic data only |
| R. Bonifacio, C. Pellegrini, L. M. Narducci, *Collective instabilities and high-gain regime in a free electron laser*, [Opt. Commun. 50, 373 (1984)](https://doi.org/10.1016/0030-4018%2884%2990105-6) | `Electromagnetism/ParticleBeams/RadiationSources/HighGain.lean` | bibliographic data only |
| F. J. Sacherer, *RMS Envelope Equations with Space Charge*, [IEEE Trans. Nucl. Sci. 18, 1105 (1971)](https://doi.org/10.1109/TNS.1971.4326293) | `Electromagnetism/ParticleBeams/ManyParticles/SpaceCharge.lean`, `Envelope.lean` | bibliographic data only |
| S. van der Meer, *Stochastic cooling and the accumulation of antiprotons*, [Rev. Mod. Phys. 57, 689 (1985)](https://doi.org/10.1103/RevModPhys.57.689) | `Electromagnetism/ParticleBeams/ManyParticles/StochasticCooling.lean`, `Luminosity.lean` | bibliographic data only |

### Radiation of moving charges

| Source | Used for | Read |
|---|---|---|
| A. Liénard, *Champ électrique et magnétique produit par une charge électrique concentrée en un point et animée d'un mouvement quelconque*, L'Éclairage Électrique 16, 5 (1898) | Potentials, fields and radiated power: `Electromagnetism/MovingCharge/` | bibliographic data only |
| E. Wiechert, *Elektrodynamische Elementargesetze*, [Ann. Phys. 309, 667 (1901)](https://doi.org/10.1002/andp.19013090403) | The potentials | bibliographic data only |
| J. Schwinger, *On the Classical Radiation of Accelerated Electrons*, [Phys. Rev. 75, 1912 (1949)](https://doi.org/10.1103/PhysRev.75.1912) | Losses in a ring, the cone of the radiation | bibliographic data only |

### Guided waves and light scattered by small particles

| Source | Used for | Read |
|---|---|---|
| Lord Rayleigh, *On the passage of electric waves through tubes, or the vibrations of dielectric cylinders*, [Philos. Mag. 43, 125 (1897)](https://doi.org/10.1080/14786449708620969) | Modes and cutoff: `Electromagnetism/GuidedWaves/Tube.lean`, `Rectangle.lean` | bibliographic data only |
| D. Hondros, P. Debye, *Elektromagnetische Wellen an dielektrischen Drähten*, [Ann. Phys. 337, 465 (1910)](https://doi.org/10.1002/andp.19103370802); K. C. Kao, G. A. Hockham, *Dielectric-fibre surface waveguides for optical frequencies*, [Proc. IEE 113, 1151 (1966)](https://doi.org/10.1049/piee.1966.0189) | Waves guided by a dielectric; here a slab: `Electromagnetism/GuidedWaves/Slab.lean` | bibliographic data only |
| J. W. Strutt (Lord Rayleigh), *On the light from the sky, its polarization and colour*, [Philos. Mag. 41, 107 (1871)](https://doi.org/10.1080/14786447108640452) | `Optics/SmallParticles/Scattering.lean` | bibliographic data only |
| Lord Rayleigh, *On the transmission of light through an atmosphere containing small particles in suspension, and on the origin of the blue of the sky*, [Philos. Mag. 47, 375 (1899)](https://doi.org/10.1080/14786449908621276) | The number of molecules: `Optics/SmallParticles/Gas.lean` | bibliographic data only |

### Wave optics

| Source | Used for | Read |
|---|---|---|
| Lord Rayleigh, *On the passage of waves through apertures in plane screens, and allied problems*, [Philos. Mag. 43, 259 (1897)](https://doi.org/10.1080/14786449708620990) | The field behind a screen: `Optics/Diffraction/` | bibliographic data only |
| A. Sommerfeld, *Mathematische Theorie der Diffraction*, [Math. Ann. 47, 317 (1896)](https://doi.org/10.1007/BF01447273) | The same | bibliographic data only |
| A. A. Michelson, F. G. Pease, *Measurement of the diameter of alpha Orionis with the interferometer*, [Astrophys. J. 53, 249 (1921)](https://doi.org/10.1086/142603) | Visibility of fringes: `Optics/Interference/Coherence.lean` | bibliographic data only |
| W. H. Bragg, W. L. Bragg, *The reflection of X-rays by crystals*, [Proc. R. Soc. Lond. A 88, 428 (1913)](https://doi.org/10.1098/rspa.1913.0040) | Bragg's law | bibliographic data only |
| I. Waller, *Zur Frage der Einwirkung der Wärmebewegung auf die Interferenz von Röntgenstrahlen*, [Z. Phys. 17, 398 (1923)](https://doi.org/10.1007/BF01328696) | Peaks weakened by thermal motion | bibliographic data only |
| H. Kogelnik, T. Li, *Laser Beams and Resonators*, [Appl. Opt. 5, 1550 (1966)](https://doi.org/10.1364/AO.5.001550) | Gaussian beams and resonators: `Optics/Beams/` | bibliographic data only |
| M. Lax, W. H. Louisell, W. B. McKnight, *From Maxwell to paraxial wave optics*, [Phys. Rev. A 11, 1365 (1975)](https://doi.org/10.1103/PhysRevA.11.1365) | The paraxial equation as an approximation; the bound here is proved separately | bibliographic data only |
| E. Yablonovitch, *Inhibited Spontaneous Emission in Solid-State Physics and Electronics*, [Phys. Rev. Lett. 58, 2059 (1987)](https://doi.org/10.1103/PhysRevLett.58.2059) | Crystals for light; here in one dimension: `Optics/Layers/` | bibliographic data only |
| Y. Fink, J. N. Winn, S. Fan, C. Chen, J. Michel, J. D. Joannopoulos, E. L. Thomas, *A Dielectric Omnidirectional Reflector*, [Science 282, 1679 (1998)](https://doi.org/10.1126/science.282.5394.1679) | Mirrors from layers | bibliographic data only |

### Light in crystals and nonlinear media

| Source | Used for | Read |
|---|---|---|
| R. C. Jones, *A New Calculus for the Treatment of Optical Systems I*, [J. Opt. Soc. Am. 31, 488 (1941)](https://doi.org/10.1364/JOSA.31.000488) | `Optics/Polarization/{Stokes,WavePlates}.lean` | bibliographic data only |
| S. Pancharatnam, *Generalized theory of interference, and its applications*, [Proc. Indian Acad. Sci. A 44, 247 (1956)](https://doi.org/10.1007/BF03046050); M. V. Berry, *The Adiabatic Phase and Pancharatnam's Phase for Polarized Light*, [J. Mod. Opt. 34, 1401 (1987)](https://doi.org/10.1080/09500348714551321) | `Optics/Polarization/Pancharatnam.lean` | bibliographic data only |
| M. V. Berry, M. R. Jeffrey, J. G. Lunney, *Conical diffraction: observations and theory*, [Proc. R. Soc. A 462, 1629 (2006)](https://doi.org/10.1098/rspa.2006.1680) | `Optics/Crystals/Conical.lean`; only the plane waves are treated | bibliographic data only |
| A. Fletcher, T. Murphy, A. Young, *Solutions of two optical problems*, [Proc. R. Soc. Lond. A 223, 216 (1954)](https://doi.org/10.1098/rspa.1954.0110) | `Optics/Rays/Fibre.lean` | bibliographic data only |
| P. A. Franken, A. E. Hill, C. W. Peters, G. Weinreich, *Generation of Optical Harmonics*, [Phys. Rev. Lett. 7, 118 (1961)](https://doi.org/10.1103/PhysRevLett.7.118); J. A. Armstrong, N. Bloembergen, J. Ducuing, P. S. Pershan, *Interactions between Light Waves in a Nonlinear Dielectric*, [Phys. Rev. 127, 1918 (1962)](https://doi.org/10.1103/PhysRev.127.1918) | `Optics/NonlinearOptics/{Kerr,SecondHarmonic,ThreeWaves}.lean` | bibliographic data only |
| J. A. Giordmaine, *Mixing of Light Beams in Crystals*, [Phys. Rev. Lett. 8, 19 (1962)](https://doi.org/10.1103/PhysRevLett.8.19) | `Optics/NonlinearOptics/PhaseMatching.lean` | bibliographic data only |
| J. M. Manley, H. E. Rowe, *Some General Properties of Nonlinear Elements—Part I. General Energy Relations*, [Proc. IRE 44, 904 (1956)](https://doi.org/10.1109/JRPROC.1956.275145) | `Optics/NonlinearOptics/ThreeWaves.lean` | bibliographic data only |
| A. Hasegawa, F. Tappert, *Transmission of stationary nonlinear optical pulses in dispersive dielectric fibers. I. Anomalous dispersion*, [Appl. Phys. Lett. 23, 142 (1973)](https://doi.org/10.1063/1.1654836); D. H. Peregrine, *Water waves, nonlinear Schrödinger equations and their solutions*, [J. Aust. Math. Soc. B 25, 16 (1983)](https://doi.org/10.1017/S0334270000003891) | `Optics/NonlinearOptics/{Schrodinger,Modulation}.lean` | bibliographic data only |
| P. L. Kelley, *Self-Focusing of Optical Beams*, [Phys. Rev. Lett. 15, 1005 (1965)](https://doi.org/10.1103/PhysRevLett.15.1005); S. N. Vlasov, V. A. Petrishchev, V. I. Talanov, *Averaged description of wave beams in linear and nonlinear media (the method of moments)*, [Radiophys. Quantum Electron. 14, 1062 (1971)](https://doi.org/10.1007/BF01029467) | `Optics/NonlinearOptics/Collapse.lean` | bibliographic data only |
| V. G. Veselago, *The electrodynamics of substances with simultaneously negative values of ε and μ*, [Sov. Phys. Usp. 10, 509 (1968)](https://doi.org/10.1070/PU1968v010n04ABEH003699); J. B. Pendry, *Negative Refraction Makes a Perfect Lens*, [Phys. Rev. Lett. 85, 3966 (2000)](https://doi.org/10.1103/PhysRevLett.85.3966) | `Optics/NegativeRefraction/` | bibliographic data only |

### Quantum optics

| Source | Used for | Read |
|---|---|---|
| E. Schrödinger, *Der stetige Übergang von der Mikro- zur Makromechanik*, [Naturwissenschaften 14, 664 (1926)](https://doi.org/10.1007/BF01507634) | Coherent states: `Optics/QuantumOptics/` | bibliographic data only |
| R. J. Glauber, *The quantum theory of optical coherence*, [Phys. Rev. 130, 2529 (1963)](https://doi.org/10.1103/PhysRev.130.2529); *Coherent and incoherent states of the radiation field*, [Phys. Rev. 131, 2766 (1963)](https://doi.org/10.1103/PhysRev.131.2766) | Coherence and coherent states of light | bibliographic data only |
| E. C. G. Sudarshan, *Equivalence of semiclassical and quantum mechanical descriptions of statistical light beams*, [Phys. Rev. Lett. 10, 277 (1963)](https://doi.org/10.1103/PhysRevLett.10.277) | Mixtures of coherent states as classical light | bibliographic data only |
| H. J. Kimble, M. Dagenais, L. Mandel, *Photon antibunching in resonance fluorescence*, [Phys. Rev. Lett. 39, 691 (1977)](https://doi.org/10.1103/PhysRevLett.39.691); L. Mandel, *Sub-Poissonian photon statistics in resonance fluorescence*, [Opt. Lett. 4, 205 (1979)](https://doi.org/10.1364/OL.4.000205) | Light that is not classical | bibliographic data only |
| C. K. Hong, Z. Y. Ou, L. Mandel, *Measurement of subpicosecond time intervals between two photons by interference*, [Phys. Rev. Lett. 59, 2044 (1987)](https://doi.org/10.1103/PhysRevLett.59.2044) | Two photons at a beam splitter | bibliographic data only |
| E. T. Jaynes, F. W. Cummings, *Comparison of quantum and semiclassical radiation theories with application to the beam maser*, [Proc. IEEE 51, 89 (1963)](https://doi.org/10.1109/PROC.1963.1664) | An atom and one mode of light | bibliographic data only |
| J. H. Eberly, N. B. Narozhny, J. J. Sanchez-Mondragon, *Periodic spontaneous collapse and revival in a simple quantum model*, [Phys. Rev. Lett. 44, 1323 (1980)](https://doi.org/10.1103/PhysRevLett.44.1323) | The same with coherent light | bibliographic data only |
| D. Stoler, *Equivalence classes of minimum uncertainty packets*, [Phys. Rev. D 1, 3217 (1970)](https://doi.org/10.1103/PhysRevD.1.3217) | Squeezed states | bibliographic data only |
| C. M. Caves, *Quantum-mechanical noise in an interferometer*, [Phys. Rev. D 23, 1693 (1981)](https://doi.org/10.1103/PhysRevD.23.1693) | Their use in interferometers, not proved here | bibliographic data only |

### Lasers

| Source | Used for | Read |
|---|---|---|
| A. Einstein, *Zur Quantentheorie der Strahlung*, Phys. Z. 18, 121 (1917) | The coefficients of emission and absorption: `Optics/Lasers/` | bibliographic data only |
| R. H. Dicke, *Coherence in Spontaneous Radiation Processes*, [Phys. Rev. 93, 99 (1954)](https://doi.org/10.1103/PhysRev.93.99); M. Gross, S. Haroche, *Superradiance: An essay on the theory of collective spontaneous emission*, [Phys. Rep. 93, 301 (1982)](https://doi.org/10.1016/0370-1573%2882%2990102-8) | Superradiance | bibliographic data only |
| A. L. Schawlow, C. H. Townes, *Infrared and Optical Masers*, [Phys. Rev. 112, 1940 (1958)](https://doi.org/10.1103/PhysRev.112.1940) | Threshold and width of the line | bibliographic data only |
| T. H. Maiman, *Stimulated Optical Radiation in Ruby*, [Nature 187, 493 (1960)](https://doi.org/10.1038/187493a0) | Three levels | bibliographic data only |
| L. M. Frantz, J. S. Nodvik, *Theory of Pulse Propagation in a Laser Amplifier*, [J. Appl. Phys. 34, 2346 (1963)](https://doi.org/10.1063/1.1702744) | Saturated amplification | bibliographic data only |
| M. O. Scully, W. E. Lamb, *Quantum Theory of an Optical Maser. I. General Theory*, [Phys. Rev. 159, 208 (1967)](https://doi.org/10.1103/PhysRev.159.208) | The statistics of the photons | bibliographic data only |
| V. DeGiorgio, M. O. Scully, *Analogy between the Laser Threshold Region and a Second-Order Phase Transition*, [Phys. Rev. A 2, 1170 (1970)](https://doi.org/10.1103/PhysRevA.2.1170); R. Graham, H. Haken, *Laserlight — first example of a second-order phase transition far away from thermal equilibrium*, [Z. Phys. 237, 31 (1970)](https://doi.org/10.1007/BF01400474) | The threshold as a phase transition | bibliographic data only |
| H. Haken, *Analogy between higher instabilities in fluids and lasers*, [Phys. Lett. A 53, 77 (1975)](https://doi.org/10.1016/0375-9601%2875%2990353-9); *Cooperative phenomena in systems far from thermal equilibrium and in nonphysical systems*, [Rev. Mod. Phys. 47, 67 (1975)](https://doi.org/10.1103/RevModPhys.47.67) | The laser and the equations of Lorenz; the rate equations | bibliographic data only |

### Many-body localization

| Source | Used for | Read |
|---|---|---|
| D. A. Huse, R. Nandkishore, V. Oganesyan, *Phenomenology of fully many-body-localized systems*, [Phys. Rev. B 90, 174202 (2014)](https://doi.org/10.1103/PhysRevB.90.174202); M. Serbyn, Z. Papić, D. A. Abanin, *Local Conservation Laws and the Structure of the Many-Body Localized States*, [Phys. Rev. Lett. 111, 127201 (2013)](https://doi.org/10.1103/PhysRevLett.111.127201) | `QuantumMechanics/ManyBodyLocalization/LocalSpins/`, `QuantumMechanics/ManyBodyLocalization/Dressed.lean` | bibliographic data only |
| M. Serbyn, Z. Papić, D. A. Abanin, *Universal Slow Growth of Entanglement in Interacting Strongly Disordered Systems*, [Phys. Rev. Lett. 110, 260601 (2013)](https://doi.org/10.1103/PhysRevLett.110.260601); J. H. Bardarson, F. Pollmann, J. E. Moore, *Unbounded Growth of Entanglement in Models of Many-Body Localization*, [Phys. Rev. Lett. 109, 017202 (2012)](https://doi.org/10.1103/PhysRevLett.109.017202) | `QuantumMechanics/ManyBodyLocalization/LocalSpins/{EntanglementBound,Saturation,TwoSpins}.lean` | bibliographic data only |
| E. Hamza, R. Sims, G. Stolz, *Dynamical Localization in Disordered Quantum Spin Systems*, [Commun. Math. Phys. 315, 215 (2012)](https://doi.org/10.1007/s00220-012-1544-6) | `QuantumMechanics/ManyBodyLocalization/DisorderedChain/` | bibliographic data only |
| D. M. Basko, I. L. Aleiner, B. L. Altshuler, *Metal–insulator transition in a weakly interacting many-electron system with localized single-particle states*, [Ann. Phys. 321, 1126 (2006)](https://doi.org/10.1016/j.aop.2005.11.014); J. Z. Imbrie, *On Many-Body Localization for Quantum Spin Chains*, [J. Stat. Phys. 163, 998 (2016)](https://doi.org/10.1007/s10955-016-1508-x); J. Šuntajs, J. Bonča, T. Prosen, L. Vidmar, *Quantum chaos challenges many-body localization*, [Phys. Rev. E 102, 062144 (2020)](https://doi.org/10.1103/PhysRevE.102.062144); W. De Roeck, F. Huveneers, *Stability and instability towards delocalization in many-body localization systems*, [Phys. Rev. B 95, 155129 (2017)](https://doi.org/10.1103/PhysRevB.95.155129) | The question whether interacting systems with disorder are localized, which is not treated here | bibliographic data only |
| W. De Roeck, A. Hannani, F. Huveneers, *A Proof of Many-Body Localization from the Limited Level Attraction Assumption*, [arXiv:2612.37679 (2026)](https://arxiv.org/abs/2612.37679); D. S. Borgnia et al., *Many-Body Localization in One-Dimensional Spin Chains*, [arXiv:2612.43760 (2026)](https://arxiv.org/abs/2612.43760); W. De Roeck, L. Giacomin, F. Huveneers, O. Prosniak, *Absence of Normal Heat Conduction in Strongly Disordered Interacting Quantum Chains*, [arXiv:2408.04338 (2024)](https://arxiv.org/abs/2408.04338) | The state of this question in December 2026 | abstracts |
| D. A. Abanin, E. Altman, I. Bloch, M. Serbyn, *Colloquium: Many-body localization, thermalization, and entanglement*, [Rev. Mod. Phys. 91, 021001 (2019)](https://doi.org/10.1103/RevModPhys.91.021001); M. Schreiber et al., *Observation of many-body localization of interacting fermions in a quasirandom optical lattice*, [Science 349, 842 (2015)](https://doi.org/10.1126/science.aaa7432) | Overview, experiment | bibliographic data only |

### Quantum spins

| Source | Used for | Read |
|---|---|---|
| H. Tasaki, *Physics and Mathematics of Quantum Many-Body Systems* (2020), [doi:10.1007/978-3-030-41265-4](https://doi.org/10.1007/978-3-030-41265-4) | `CondensedMatter/QuantumSpins/` | bibliographic data only |
| N. D. Mermin, H. Wagner, *Absence of ferromagnetism or antiferromagnetism in one- or two-dimensional isotropic Heisenberg models*, [Phys. Rev. Lett. 17, 1133 (1966)](https://doi.org/10.1103/PhysRevLett.17.1133) | No order in one and two dimensions | bibliographic data only |
| P. C. Hohenberg, *Existence of long-range order in one and two dimensions*, [Phys. Rev. 158, 383 (1967)](https://doi.org/10.1103/PhysRev.158.383) | The same for superfluids; Bogoliubov's inequality; cited for the absence of condensation in `StatisticalMechanics/IdealGases/BoseCondensation/` | bibliographic data only |
| E. Lieb, T. Schultz, D. Mattis, *Two soluble models of an antiferromagnetic chain*, [Ann. Phys. 16, 407 (1961)](https://doi.org/10.1016/0003-4916(61)90115-4) | Low energies of the chain | bibliographic data only |
| I. Affleck, E. H. Lieb, *A proof of part of Haldane's conjecture on spin chains*, [Lett. Math. Phys. 12, 57 (1986)](https://doi.org/10.1007/BF00400304) | The same for all half-odd-integer spins | bibliographic data only |
| W. Marshall, *Antiferromagnetism*, [Proc. R. Soc. A 232, 48 (1955)](https://doi.org/10.1098/rspa.1955.0200) | Signs of the ground state | bibliographic data only |
| E. Lieb, D. Mattis, *Ordering energy levels of interacting spin systems*, [J. Math. Phys. 3, 749 (1962)](https://doi.org/10.1063/1.1724276) | The ground state is a unique singlet | bibliographic data only |
| I. Affleck, T. Kennedy, E. H. Lieb, H. Tasaki, *Rigorous results on valence-bond ground states in antiferromagnets*, [Phys. Rev. Lett. 59, 799 (1987)](https://doi.org/10.1103/PhysRevLett.59.799); *Valence bond ground states in isotropic quantum antiferromagnets*, [Commun. Math. Phys. 115, 477 (1988)](https://doi.org/10.1007/BF01218021) | The AKLT model | bibliographic data only |
| F. D. M. Haldane, *Nonlinear Field Theory of Large-Spin Heisenberg Antiferromagnets: Semiclassically Quantized Solitons of the One-Dimensional Easy-Axis Néel State*, [Phys. Rev. Lett. 50, 1153 (1983)](https://doi.org/10.1103/PhysRevLett.50.1153); *Continuum dynamics of the 1-D Heisenberg antiferromagnet: Identification with the O(3) nonlinear sigma model*, [Phys. Lett. A 93, 464 (1983)](https://doi.org/10.1016/0375-9601%2883%2990631-X) | The prediction of a gap for integer spins; not used in proofs | bibliographic data only |
| S. Knabe, *Energy gaps and elementary excitations for certain VBS-quantum antiferromagnets*, [J. Stat. Phys. 52, 627 (1988)](https://doi.org/10.1007/BF01019721) | The gap from finite pieces: `Mathematics/KnabeCriterion.lean`, `CondensedMatter/QuantumSpins/HaldaneGap/` | bibliographic data only |
| D. P. Arovas, A. Auerbach, F. D. M. Haldane, *Extended Heisenberg models of antiferromagnetism: Analogies to the fractional quantum Hall effect*, [Phys. Rev. Lett. 60, 531 (1988)](https://doi.org/10.1103/PhysRevLett.60.531) | The energy of the trial excitation | bibliographic data only |
| M. den Nijs, K. Rommelse, *Preroughening transitions in crystal surfaces and valence-bond phases in quantum spin chains*, [Phys. Rev. B 40, 4709 (1989)](https://doi.org/10.1103/PhysRevB.40.4709) | String order | bibliographic data only |
| T. Kennedy, H. Tasaki, *Hidden symmetry breaking and the Haldane phase in S=1 quantum spin chains*, [Commun. Math. Phys. 147, 431 (1992)](https://doi.org/10.1007/BF02097239) | The meaning of the string order; not used in proofs | bibliographic data only |
| S. Lu, *Bridging Gaps with Tensor Networks: From the Haldane Gap and Beyond*, [arXiv:2611.11049](https://arxiv.org/abs/2611.11049) (2026); T. Grover, *Extensions of the Haldane gap proof*, [arXiv:2611.07400](https://arxiv.org/abs/2611.07400) (2026); [catalogue of OpenAI's manuscripts](https://github.com/openai/math/blob/main/CONTENTS.md), family 268 | The state of knowledge on the gap of Heisenberg's chain of spin 1; the plan of the proofs in `QuantumMechanics/ManyBody/FiniteSizeCriterion/`, which were written independently | Grover in part, the others only abstracts |
| M. Suzuki, *Transfer-matrix method and Monte Carlo simulation in quantum spin systems*, [Phys. Rev. B 31, 2957 (1985)](https://doi.org/10.1103/PhysRevB.31.2957) | Transfer matrices in the direction of space | bibliographic data only |
| E. Dagotto, T. M. Rice, *Surprises on the Way from One- to Two-Dimensional Quantum Magnets: The Ladder Materials*, [Science 271, 618 (1996)](https://doi.org/10.1126/science.271.5249.618) | Spin ladders: `CondensedMatter/QuantumSpins/WeaklyCoupled/` | bibliographic data only |
| M. Fannes, B. Nachtergaele, R. F. Werner, *Finitely correlated states on quantum spin chains*, [Commun. Math. Phys. 144, 443 (1992)](https://doi.org/10.1007/BF02099178) | Matrix product states in general; not used in proofs | bibliographic data only |
| E. Seneta, *Non-negative Matrices and Markov Chains*, 2nd ed. (1981), [doi:10.1007/0-387-32792-4](https://doi.org/10.1007/0-387-32792-4) | Matrices with nonnegative entries: `Mathematics/PerronGroundState.lean` | bibliographic data only |

### Magnets without order

| Source | Used for | Read |
|---|---|---|
| A. Kitaev, *Anyons in an exactly solved model and beyond*, [Ann. Phys. 321, 2 (2006)](https://doi.org/10.1016/j.aop.2005.10.005) | `CondensedMatter/HoneycombModel/` | bibliographic data only |
| G. Baskaran, S. Mandal, R. Shankar, *Exact Results for Spin Dynamics and Fractionalization in the Kitaev Model*, [Phys. Rev. Lett. 98, 247201 (2007)](https://doi.org/10.1103/PhysRevLett.98.247201) | `CondensedMatter/HoneycombModel/Correlations.lean` | bibliographic data only |
| E. H. Lieb, *Flux Phase of the Half-Filled Band*, [Phys. Rev. Lett. 73, 2158 (1994)](https://doi.org/10.1103/PhysRevLett.73.2158) | The flux of the ground state, which is not proved here | bibliographic data only |
| C. K. Majumdar, D. K. Ghosh, *On Next-Nearest-Neighbor Interaction in Linear Chain. I*, [J. Math. Phys. 10, 1388 (1969)](https://doi.org/10.1063/1.1664978) | `CondensedMatter/ValenceBonds/MajumdarGhosh*.lean` | bibliographic data only |
| D. S. Rokhsar, S. A. Kivelson, *Superconductivity and the Quantum Hard-Core Dimer Gas*, [Phys. Rev. Lett. 61, 2376 (1988)](https://doi.org/10.1103/PhysRevLett.61.2376); C. L. Henley, *From classical to quantum dynamics at Rokhsar–Kivelson points*, [J. Phys.: Condens. Matter 16, S891 (2004)](https://doi.org/10.1088/0953-8984/16/11/045) | `CondensedMatter/ValenceBonds/{RokhsarKivelson,SquareDimers,DimerWindings}.lean` | bibliographic data only |
| C. Castelnovo, C. Chamon, C. Mudry, P. Pujol, *From quantum mechanics to classical statistical physics: Generalized Rokhsar–Kivelson Hamiltonians and the “Stochastic Matrix Form” decomposition*, [Ann. Phys. 318, 316 (2005)](https://doi.org/10.1016/j.aop.2005.01.006) | `CondensedMatter/ValenceBonds/ReversibleProcesses.lean` | bibliographic data only |

### Hubbard model

| Source | Used for | Read |
|---|---|---|
| J. Hubbard, *Electron correlations in narrow energy bands*, [Proc. R. Soc. Lond. A 276, 238 (1963)](https://doi.org/10.1098/rspa.1963.0204) | The model: `CondensedMatter/HubbardModel/` | bibliographic data only |
| P. W. Anderson, *New approach to the theory of superexchange interactions*, [Phys. Rev. 115, 2 (1959)](https://doi.org/10.1103/PhysRev.115.2) | Superexchange, the Mott insulator | bibliographic data only |
| Y. Nagaoka, *Ferromagnetism in a narrow, almost half-filled s band*, [Phys. Rev. 147, 392 (1966)](https://doi.org/10.1103/PhysRev.147.392) | One hole at infinite repulsion | bibliographic data only |
| H. Tasaki, *Extension of Nagaoka's theorem on the large-U Hubbard model*, [Phys. Rev. B 40, 9192 (1989)](https://doi.org/10.1103/PhysRevB.40.9192) | The same, for general hopping | bibliographic data only |
| E. H. Lieb, *Two theorems on the Hubbard model*, [Phys. Rev. Lett. 62, 1201 (1989)](https://doi.org/10.1103/PhysRevLett.62.1201) | Uniqueness and spin of the ground state | bibliographic data only |
| C. N. Yang, *η pairing and off-diagonal long-range order in a Hubbard model*, [Phys. Rev. Lett. 63, 2144 (1989)](https://doi.org/10.1103/PhysRevLett.63.2144) | Exact eigenstates | bibliographic data only |
| C. N. Yang, S. C. Zhang, *SO4 symmetry in a Hubbard model*, [Mod. Phys. Lett. B 4, 759 (1990)](https://doi.org/10.1142/S0217984990000933) | Exchange of particles and holes | bibliographic data only |
| H. Tasaki, *Ferromagnetism in the Hubbard models with degenerate single-electron ground states*, [Phys. Rev. Lett. 69, 1608 (1992)](https://doi.org/10.1103/PhysRevLett.69.1608) | Flat bands: `CondensedMatter/HubbardModel/FlatBand/` | bibliographic data only |
| A. Mielke, *Ferromagnetic ground states for the Hubbard model on line graphs*, [J. Phys. A 24, L73 (1991)](https://doi.org/10.1088/0305-4470/24/2/005) | The same, and `CondensedMatter/BandGeometry/Kagome.lean` | bibliographic data only |
| A. Mielke, H. Tasaki, *Ferromagnetism in the Hubbard model*, [Commun. Math. Phys. 158, 341 (1993)](https://doi.org/10.1007/BF02108079) | The same | bibliographic data only |
| H. Tasaki, *From Nagaoka's ferromagnetism to flat-band ferromagnetism and beyond: an introduction to ferromagnetism in the Hubbard model*, [Prog. Theor. Phys. 99, 489 (1998)](https://doi.org/10.1143/PTP.99.489) | Overview for planning | bibliographic data only |
| E. H. Lieb, F. Y. Wu, *Absence of Mott transition in an exact solution of the short-range, one-band model in one dimension*, [Phys. Rev. Lett. 20, 1445 (1968)](https://doi.org/10.1103/PhysRevLett.20.1445) | The chain, which is not treated here | bibliographic data only |

### Quantum particles on a line

| Source | Used for | Read |
|---|---|---|
| R. de L. Kronig, *Zur Neutrinotheorie des Lichtes III*, [Physica 2, 968 (1935)](https://doi.org/10.1016/s0031-8914%2835%2990183-5) | `CondensedMatter/LuttingerLiquid/Kronig.lean` | bibliographic data only |
| S. Tomonaga, *Remarks on Bloch's Method of Sound Waves applied to Many-Fermion Problems*, [Prog. Theor. Phys. 5, 544 (1950)](https://doi.org/10.1143/ptp/5.4.544); J. M. Luttinger, *An Exactly Soluble Model of a Many-Fermion System*, [J. Math. Phys. 4, 1154 (1963)](https://doi.org/10.1063/1.1704046) | The model: `CondensedMatter/LuttingerLiquid/` | bibliographic data only |
| D. C. Mattis, E. H. Lieb, *Exact Solution of a Many-Fermion System and Its Associated Boson Field*, [J. Math. Phys. 6, 304 (1965)](https://doi.org/10.1063/1.1704281) | The commutator of the densities: `CondensedMatter/LuttingerLiquid/Densities.lean`; the interaction | bibliographic data only |
| F. D. M. Haldane, *'Luttinger liquid theory' of one-dimensional quantum fluids. I*, [J. Phys. C 14, 2585 (1981)](https://doi.org/10.1088/0022-3719/14/19/010); the same, *Effective Harmonic-Fluid Approach to Low-Energy Properties of One-Dimensional Quantum Fluids*, [Phys. Rev. Lett. 47, 1840 (1981)](https://doi.org/10.1103/PhysRevLett.47.1840) | The parameters `u`, `K` and the correlations | bibliographic data only |
| J. von Delft, H. Schoeller, *Bosonization for beginners — refermionization for experts*, [Ann. Phys. 510, 225 (1998)](https://doi.org/10.1002/%28SICI%291521-3889%28199811%297:4%3C225::AID-ANDP225%3E3.0.CO;2-L) | Density waves at finite length | bibliographic data only |
| C. L. Kane, M. P. A. Fisher, *Transport in a one-channel Luttinger liquid*, [Phys. Rev. Lett. 68, 1220 (1992)](https://doi.org/10.1103/PhysRevLett.68.1220) | `CondensedMatter/LuttingerLiquid/Impurity.lean` | bibliographic data only |
| D. L. Maslov, M. Stone, *Landauer conductance of Luttinger liquids with leads*, [Phys. Rev. B 52, R5539 (1995)](https://doi.org/10.1103/PhysRevB.52.R5539); I. Safi, H. J. Schulz, *Transport in an inhomogeneous interacting one-dimensional system*, [Phys. Rev. B 52, R17040 (1995)](https://doi.org/10.1103/PhysRevB.52.R17040) | `CondensedMatter/LuttingerLiquid/Wire.lean` | bibliographic data only |
| M. Girardeau, *Relationship between Systems of Impenetrable Bosons and Fermions in One Dimension*, [J. Math. Phys. 1, 516 (1960)](https://doi.org/10.1063/1.1703687) | `QuantumMechanics/OneDimensionalGases/Girardeau.lean` | bibliographic data only |
| E. H. Lieb, W. Liniger, *Exact Analysis of an Interacting Bose Gas. I. The General Solution and the Ground State*, [Phys. Rev. 130, 1605 (1963)](https://doi.org/10.1103/PhysRev.130.1605) | `QuantumMechanics/OneDimensionalGases/LiebLiniger.lean` | bibliographic data only |
| C. N. Yang, C. P. Yang, *Thermodynamics of a One-Dimensional System of Bosons with Repulsive Delta-Function Interaction*, [J. Math. Phys. 10, 1115 (1969)](https://doi.org/10.1063/1.1664947) | The convex function whose minimum solves Bethe's equations: `QuantumMechanics/OneDimensionalGases/YangYang.lean` | bibliographic data only |
| B. Sutherland, *Quantum Many-Body Problem in One Dimension: Ground State*, [J. Math. Phys. 12, 246 (1971)](https://doi.org/10.1063/1.1665584); the same, *Exact Results for a Quantum Many-Body Problem in One Dimension*, [Phys. Rev. A 4, 2019 (1971)](https://doi.org/10.1103/PhysRevA.4.2019) | `QuantumMechanics/OneDimensionalGases/Sutherland.lean` | bibliographic data only |
| F. Calogero, *Solution of the One-Dimensional N-Body Problems with Quadratic and/or Inversely Quadratic Pair Potentials*, [J. Math. Phys. 12, 419 (1971)](https://doi.org/10.1063/1.1665604) | `QuantumMechanics/OneDimensionalGases/Calogero.lean` | bibliographic data only |

### Magnetic impurities

| Source | Used for | Read |
|---|---|---|
| J. Kondo, *Resistance Minimum in Dilute Magnetic Alloys*, [Prog. Theor. Phys. 32, 37 (1964)](https://doi.org/10.1143/PTP.32.37) | The logarithm and the minimum of the resistance: `CondensedMatter/KondoEffect/` | bibliographic data only |
| D. C. Mattis, *Symmetry of Ground State in a Dilute Magnetic Metal Alloy*, [Phys. Rev. Lett. 19, 1478 (1967)](https://doi.org/10.1103/PhysRevLett.19.1478) | The spin of the ground state | bibliographic data only |
| E. H. Lieb, D. C. Mattis, *Theory of Ferromagnetism and the Ordering of Electronic Energy Levels*, [Phys. Rev. 125, 164 (1962)](https://doi.org/10.1103/PhysRev.125.164) | No ferromagnetism on an open chain: `CondensedMatter/HubbardModel/OpenChain/` | bibliographic data only |
| P. W. Anderson, *Localized Magnetic States in Metals*, [Phys. Rev. 124, 41 (1961)](https://doi.org/10.1103/PhysRev.124.41) | The impurity with one orbital | bibliographic data only |
| J. R. Schrieffer, P. A. Wolff, *Relation between the Anderson and Kondo Hamiltonians*, [Phys. Rev. 149, 491 (1966)](https://doi.org/10.1103/PhysRev.149.491) | The exchange from the hybridization | bibliographic data only |
| P. W. Anderson, *A poor man's derivation of scaling laws for the Kondo problem*, [J. Phys. C: Solid State Phys. 3, 2436 (1970)](https://doi.org/10.1088/0022-3719/3/12/008) | The flow of the coupling, an input here | bibliographic data only |
| K. G. Wilson, *The renormalization group: Critical phenomena and the Kondo problem*, [Rev. Mod. Phys. 47, 773 (1975)](https://doi.org/10.1103/RevModPhys.47.773) | The chain form of the band; overview for planning | bibliographic data only |
| C. Lanczos, *An iteration method for the solution of the eigenvalue problem of linear differential and integral operators*, [J. Res. Natl. Bur. Stand. 45, 255 (1950)](https://doi.org/10.6028/jres.045.026) | The tridiagonal form of a symmetric operator | bibliographic data only |

### Motion of the magnetization

| Source | Used for | Read |
|---|---|---|
| L. Landau, E. Lifshitz, *On the theory of the dispersion of magnetic permeability in ferromagnetic bodies*, Phys. Z. Sowjetunion 8, 153 (1935), [reprint](https://doi.org/10.1016/B978-0-08-036364-6.50008-9); T. L. Gilbert, *A Phenomenological Theory of Damping in Ferromagnetic Materials*, [IEEE Trans. Magn. 40, 3443 (2004)](https://doi.org/10.1109/TMAG.2004.836740) | The equation of motion: `CondensedMatter/Micromagnetism/` | bibliographic data only |
| E. C. Stoner, E. P. Wohlfarth, *A mechanism of magnetic hysteresis in heterogeneous alloys*, [Philos. Trans. R. Soc. Lond. A 240, 599 (1948)](https://doi.org/10.1098/rsta.1948.0007) | The astroid | bibliographic data only |
| C. Kittel, *On the Theory of Ferromagnetic Resonance Absorption*, [Phys. Rev. 73, 155 (1948)](https://doi.org/10.1103/PhysRev.73.155) | Resonance | bibliographic data only |
| J. C. Slonczewski, *Current-driven excitation of magnetic multilayers*, [J. Magn. Magn. Mater. 159, L1 (1996)](https://doi.org/10.1016/0304-8853%2896%2900062-5); L. Berger, *Emission of spin waves by a magnetic multilayer traversed by a current*, [Phys. Rev. B 54, 9353 (1996)](https://doi.org/10.1103/PhysRevB.54.9353) | The torque of a current on one moment | bibliographic data only |
| S. Zhang, Z. Li, *Roles of Nonequilibrium Conduction Electrons on the Magnetization Dynamics of Ferromagnets*, [Phys. Rev. Lett. 93, 127204 (2004)](https://doi.org/10.1103/PhysRevLett.93.127204) | The torques of a current in a texture | bibliographic data only |
| F. Bloch, *Zur Theorie des Austauschproblems und der Remanenzerscheinung der Ferromagnetika*, [Z. Phys. 74, 295 (1932)](https://doi.org/10.1007/BF01337791) | Domain walls | bibliographic data only |
| N. L. Schryer, L. R. Walker, *The motion of 180° domain walls in uniform dc magnetic fields*, [J. Appl. Phys. 45, 5406 (1974)](https://doi.org/10.1063/1.1663252) | Walker's solution and breakdown | bibliographic data only |
| I. Dzyaloshinsky, *A thermodynamic theory of “weak” ferromagnetism of antiferromagnetics*, [J. Phys. Chem. Solids 4, 241 (1958)](https://doi.org/10.1016/0022-3697%2858%2990076-3); T. Moriya, *Anisotropic Superexchange Interaction and Weak Ferromagnetism*, [Phys. Rev. 120, 91 (1960)](https://doi.org/10.1103/PhysRev.120.91) | The chiral interaction | bibliographic data only |
| A. A. Belavin, A. M. Polyakov, *Metastable states of two-dimensional isotropic ferromagnets*, JETP Lett. 22, 245 (1975) | The bound for the exchange energy and its solutions | bibliographic data only |
| G. H. Derrick, *Comments on Nonlinear Wave Equations as Models for Elementary Particles*, [J. Math. Phys. 5, 1252 (1964)](https://doi.org/10.1063/1.1704233) | The scaling argument | bibliographic data only |
| A. Bogdanov, A. Hubert, *Thermodynamically stable magnetic vortex states in magnetic crystals*, [J. Magn. Magn. Mater. 138, 255 (1994)](https://doi.org/10.1016/0304-8853%2894%2990046-9); S. Mühlbauer et al., *Skyrmion Lattice in a Chiral Magnet*, [Science 323, 915 (2009)](https://doi.org/10.1126/science.1166767) | Skyrmions in chiral magnets | bibliographic data only |
| B. Barton-Singer, C. Ross, B. J. Schroers, *Magnetic Skyrmions at Critical Coupling*, [Commun. Math. Phys. 375, 2259 (2020)](https://doi.org/10.1007/s00220-019-03676-1) | The solutions at critical coupling | bibliographic data only |
| A. A. Thiele, *Steady-State Motion of Magnetic Domains*, [Phys. Rev. Lett. 30, 230 (1973)](https://doi.org/10.1103/PhysRevLett.30.230) | The equation for a moving texture | bibliographic data only |
| W. F. Brown, *Thermal Fluctuations of a Single-Domain Particle*, [Phys. Rev. 130, 1677 (1963)](https://doi.org/10.1103/PhysRev.130.1677) | Thermal reversal | bibliographic data only |

### Quantum phase transitions

| Source | Used for | Read |
|---|---|---|
| P. Pfeuty, *The one-dimensional Ising model with a transverse field*, [Ann. Phys. 57, 79 (1970)](https://doi.org/10.1016/0003-4916%2870%2990270-8) | The exact solution: `CondensedMatter/QuantumPhaseTransitions/`. The value of the order parameter is not formalized | bibliographic data only |
| E. Lieb, T. Schultz, D. Mattis, *Two soluble models of an antiferromagnetic chain*, [Ann. Phys. 16, 407 (1961)](https://doi.org/10.1016/0003-4916%2861%2990115-4) | The method: quadratic forms in fermions, end-to-end order | bibliographic data only |
| S. Katsura, *Statistical mechanics of the anisotropic linear Heisenberg model*, [Phys. Rev. 127, 1508 (1962)](https://doi.org/10.1103/PhysRev.127.1508) | The free energy at positive temperature | bibliographic data only |
| I. Peschel, *Surface magnetization in inhomogeneous two-dimensional Ising systems*, [Phys. Rev. B 30, 6783 (1984)](https://doi.org/10.1103/PhysRevB.30.6783) | Order at the ends of an open chain | bibliographic data only |
| M. Suzuki, *Relationship between d-dimensional quantal spin systems and (d+1)-dimensional Ising systems*, [Prog. Theor. Phys. 46, 1337 (1971)](https://doi.org/10.1143/PTP.46.1337) | Griffiths' inequality for the ground state, from the classical model with one more dimension | bibliographic data only |
| M. B. Hastings, T. Koma, *Spectral gap and exponential decay of correlations*, [Commun. Math. Phys. 265, 781 (2006)](https://doi.org/10.1007/s00220-006-0030-4) | Decay of correlations for `h > J` | bibliographic data only |
| J. Dziarmaga, *Dynamics of a Quantum Phase Transition: Exact Solution of the Quantum Ising Model*, [Phys. Rev. Lett. 95, 245701 (2005)](https://doi.org/10.1103/PhysRevLett.95.245701) | The density of defects: `CondensedMatter/QuantumPhaseTransitions/FiniteSpeed/` | bibliographic data only |
| W. H. Zurek, U. Dorner, P. Zoller, *Dynamics of a Quantum Phase Transition*, [Phys. Rev. Lett. 95, 105701 (2005)](https://doi.org/10.1103/PhysRevLett.95.105701) | The same | bibliographic data only |
| R. W. Cherng, L. S. Levitov, *Entropy and correlation functions of a driven quantum spin chain*, [Phys. Rev. A 73, 043614 (2006)](https://doi.org/10.1103/PhysRevA.73.043614) | The same | bibliographic data only |
| T. W. B. Kibble, *Topology of cosmic domains and strings*, [J. Phys. A 9, 1387 (1976)](https://doi.org/10.1088/0305-4470/9/8/029); W. H. Zurek, *Cosmological experiments in superfluid helium?*, [Nature 317, 505 (1985)](https://doi.org/10.1038/317505a0) | The argument for the power `τ^(−1/2)`, which is proved here for the Ising ring only | bibliographic data only |

### Topological order

| Source | Used for | Read |
|---|---|---|
| A. Yu. Kitaev, *Fault-tolerant quantum computation by anyons*, [Ann. Phys. 303, 2 (2003)](https://doi.org/10.1016/S0003-4916%2802%2900018-0) | `CondensedMatter/ToricCode/` | bibliographic data only |
| A. Kitaev, *Anyons in an exactly solved model and beyond*, [Ann. Phys. 321, 2 (2006)](https://doi.org/10.1016/j.aop.2005.10.005) | Anyons | bibliographic data only |
| E. Dennis, A. Kitaev, A. Landahl, J. Preskill, *Topological quantum memory*, [J. Math. Phys. 43, 4452 (2002)](https://doi.org/10.1063/1.1499754) | Error correction | bibliographic data only |
| S. Bravyi, M. B. Hastings, S. Michalakis, *Topological quantum order: stability under local perturbations*, [J. Math. Phys. 51, 093512 (2010)](https://doi.org/10.1063/1.3490195) | Indistinguishable ground states; stability of the gap (not formalized) | bibliographic data only |
| X.-G. Wen, *Mean-field theory of spin-liquid states with finite energy gap and topological orders*, [Phys. Rev. B 44, 2664 (1991)](https://doi.org/10.1103/PhysRevB.44.2664) | Degeneracy on a torus | bibliographic data only |
| M. Levin, X.-G. Wen, *Fermions, strings, and gauge fields in lattice spin models*, [Phys. Rev. B 67, 245316 (2003)](https://doi.org/10.1103/PhysRevB.67.245316) | Statistics from hopping operators | bibliographic data only |
| A. Kitaev, J. Preskill, *Topological entanglement entropy*, [Phys. Rev. Lett. 96, 110404 (2006)](https://doi.org/10.1103/PhysRevLett.96.110404) | The constant in the entropy | bibliographic data only |
| M. Levin, X.-G. Wen, *Detecting topological order in a ground state wave function*, [Phys. Rev. Lett. 96, 110405 (2006)](https://doi.org/10.1103/PhysRevLett.96.110405) | The same | bibliographic data only |

### Kinks, instantons and monopoles

| Source | Used for | Read |
|---|---|---|
| E. B. Bogomolny, *The stability of classical solutions*, Sov. J. Nucl. Phys. 24, 449 (1976) | The bound of the energy and first-order equations: `ClassicalFieldTheory/{Solitons,Vortices}/`, `GaugeTheory/Monopoles/` | bibliographic data only |
| G. H. Derrick, *Comments on Nonlinear Wave Equations as Models for Elementary Particles*, [J. Math. Phys. 5, 1252 (1964)](https://doi.org/10.1063/1.1704233) | No static solitons of scalar fields in three dimensions | bibliographic data only |
| J. K. Perring, T. H. R. Skyrme, *A model unified field equation*, [Nucl. Phys. 31, 550 (1962)](https://doi.org/10.1016/0029-5582%2862%2990774-5); M. J. Ablowitz, D. J. Kaup, A. C. Newell, H. Segur, *Method for Solving the Sine-Gordon Equation*, [Phys. Rev. Lett. 30, 1262 (1973)](https://doi.org/10.1103/PhysRevLett.30.1262) | Collisions of kinks, the Bäcklund transformation | bibliographic data only |
| R. F. Dashen, B. Hasslacher, A. Neveu, *Nonperturbative methods and extended-hadron models in field theory. II. Two-dimensional models and extended hadrons*, [Phys. Rev. D 10, 4130 (1974)](https://doi.org/10.1103/PhysRevD.10.4130) | The quartic kink, its small oscillations, the breather | bibliographic data only |
| R. Jackiw, C. Rebbi, *Solitons with fermion number ½*, [Phys. Rev. D 13, 3398 (1976)](https://doi.org/10.1103/PhysRevD.13.3398) | The state bound to a kink | bibliographic data only |
| A. A. Belavin, A. M. Polyakov, A. S. Schwartz, Yu. S. Tyupkin, *Pseudoparticle solutions of the Yang-Mills equations*, [Phys. Lett. B 59, 85 (1975)](https://doi.org/10.1016/0370-2693%2875%2990163-X); G. 't Hooft, *Computation of the quantum effects due to a four-dimensional pseudoparticle*, [Phys. Rev. D 14, 3432 (1976)](https://doi.org/10.1103/PhysRevD.14.3432) | The instanton and the bound of the action: `GaugeTheory/Instantons/` | bibliographic data only |
| R. Jackiw, C. Nohl, C. Rebbi, *Conformal properties of pseudoparticle configurations*, [Phys. Rev. D 15, 1642 (1977)](https://doi.org/10.1103/PhysRevD.15.1642) | Solutions with many centres | bibliographic data only |
| C. G. Callan, R. F. Dashen, D. J. Gross, *The structure of the gauge theory vacuum*, [Phys. Lett. B 63, 334 (1976)](https://doi.org/10.1016/0370-2693%2876%2990277-X); R. Jackiw, C. Rebbi, *Vacuum Periodicity in a Yang-Mills Quantum Theory*, [Phys. Rev. Lett. 37, 172 (1976)](https://doi.org/10.1103/PhysRevLett.37.172) | The vacuum angle and the dilute gas | bibliographic data only |
| G. 't Hooft, *Magnetic monopoles in unified gauge theories*, [Nucl. Phys. B 79, 276 (1974)](https://doi.org/10.1016/0550-3213%2874%2990486-6); M. K. Prasad, C. M. Sommerfield, *Exact Classical Solution for the 't Hooft Monopole and the Julia-Zee Dyon*, [Phys. Rev. Lett. 35, 760 (1975)](https://doi.org/10.1103/PhysRevLett.35.760) | The monopole | bibliographic data only |

### Vortices, cosmic strings and the decay of a false vacuum

| Source | Used for | Read |
|---|---|---|
| H. B. Nielsen, P. Olesen, *Vortex-line models for dual strings*, [Nucl. Phys. B 61, 45 (1973)](https://doi.org/10.1016/0550-3213%2873%2990350-7) | `ClassicalFieldTheory/Vortices/{Fields,Radial,Stress}.lean` | bibliographic data only |
| H. J. de Vega, F. A. Schaposnik, *Classical vortex solution of the Abelian Higgs model*, [Phys. Rev. D 14, 1100 (1976)](https://doi.org/10.1103/PhysRevD.14.1100); C. H. Taubes, *Arbitrary N-vortex solutions to the first order Ginzburg–Landau equations*, [Commun. Math. Phys. 72, 277 (1980)](https://doi.org/10.1007/BF01197552) | The first-order equations: `ClassicalFieldTheory/Vortices/{FieldEquations,RadialBound}.lean`; Taubes' existence theorem is not proved | bibliographic data only |
| T. W. B. Kibble, *Topology of cosmic domains and strings*, [J. Phys. A 9, 1387 (1976)](https://doi.org/10.1088/0305-4470/9/8/029); T. Vachaspati, A. Vilenkin, *Formation and evolution of cosmic strings*, [Phys. Rev. D 30, 2036 (1984)](https://doi.org/10.1103/PhysRevD.30.2036) | `ClassicalFieldTheory/Vortices/{Formation,Global}.lean`, `Relativity/CosmicStrings/Gas.lean` | bibliographic data only |
| A. Vilenkin, *Gravitational field of vacuum domain walls and strings*, [Phys. Rev. D 23, 852 (1981)](https://doi.org/10.1103/PhysRevD.23.852); *Gravitational field of vacuum domain walls*, [Phys. Lett. B 133, 177 (1983)](https://doi.org/10.1016/0370-2693%2883%2990554-3) | `Relativity/CosmicStrings/{Spacetime,Cone,Lensing,Wall}.lean` | bibliographic data only |
| J. R. Gott, *Gravitational lensing effects of vacuum strings: exact solutions*, [Astrophys. J. 288, 422 (1985)](https://doi.org/10.1086/162808); W. A. Hiscock, *Exact gravitational field of a string*, [Phys. Rev. D 31, 3288 (1985)](https://doi.org/10.1103/PhysRevD.31.3288) | The string of constant density and the double images: `Relativity/CosmicStrings/{Spacetime,Lensing}.lean` | bibliographic data only |
| P. Goddard, J. Goldstone, C. Rebbi, C. B. Thorn, *Quantum dynamics of a massless relativistic string*, [Nucl. Phys. B 56, 109 (1973)](https://doi.org/10.1016/0550-3213%2873%2990223-X); T. W. B. Kibble, N. Turok, *Self-intersection of cosmic strings*, [Phys. Lett. B 116, 141 (1982)](https://doi.org/10.1016/0370-2693%2882%2990993-5) | `Relativity/CosmicStrings/{NambuGoto,Loops}.lean` | bibliographic data only |
| S. Coleman, *Fate of the false vacuum: Semiclassical theory*, [Phys. Rev. D 15, 2929 (1977)](https://doi.org/10.1103/PhysRevD.15.2929); S. Coleman, V. Glaser, A. Martin, *Action minima among solutions to a class of Euclidean scalar field equations*, [Commun. Math. Phys. 58, 211 (1978)](https://doi.org/10.1007/BF01609421) | `ClassicalFieldTheory/VacuumDecay/{Bounce,Existence,ThinWall,Growth}.lean`; the theorem on the least action is not proved | bibliographic data only |
| S. Fubini, *A new approach to conformal invariant field theories*, [Nuovo Cimento A 34, 521 (1976)](https://doi.org/10.1007/BF02785664); A. D. Linde, *Fate of the false vacuum at finite temperature: Theory and applications*, [Phys. Lett. B 100, 37 (1981)](https://doi.org/10.1016/0370-2693%2881%2990281-1) | `ClassicalFieldTheory/VacuumDecay/{Fubini,ThinWall}.lean` | bibliographic data only |
| S. Coleman, F. De Luccia, *Gravitational effects on and of vacuum decay*, [Phys. Rev. D 21, 3305 (1980)](https://doi.org/10.1103/PhysRevD.21.3305); S. W. Hawking, I. G. Moss, *Supercooled phase transitions in the very early universe*, [Phys. Lett. B 110, 35 (1982)](https://doi.org/10.1016/0370-2693%2882%2990946-7) | `ClassicalFieldTheory/VacuumDecay/Gravity.lean` | bibliographic data only |
| A. H. Guth, E. J. Weinberg, *Could the universe have recovered from a slow first-order phase transition?*, [Nucl. Phys. B 212, 321 (1983)](https://doi.org/10.1016/0550-3213%2883%2990307-3) | `ClassicalFieldTheory/VacuumDecay/Inflation.lean` | bibliographic data only |

### Lattice gauge theory

| Source | Used for | Read |
|---|---|---|
| K. G. Wilson, *Confinement of quarks*, [Phys. Rev. D 10, 2445 (1974)](https://doi.org/10.1103/PhysRevD.10.2445) | The model and the area law: `GaugeTheory/Lattice/` | bibliographic data only |
| F. J. Wegner, *Duality in generalized Ising models and phase transitions without local order parameters*, [J. Math. Phys. 12, 2259 (1971)](https://doi.org/10.1063/1.1665530) | The gauge theory of Ising spins | bibliographic data only |
| S. Elitzur, *Impossibility of spontaneously breaking local symmetries*, [Phys. Rev. D 12, 3978 (1975)](https://doi.org/10.1103/PhysRevD.12.3978) | Elitzur's theorem | bibliographic data only |
| K. Osterwalder, E. Seiler, *Gauge field theories on a lattice*, [Ann. Phys. 110, 440 (1978)](https://doi.org/10.1016/0003-4916(78)90039-8) | Expansion at strong coupling | bibliographic data only |
| E. Seiler, *Gauge Theories as a Problem of Constructive Quantum Field Theory and Statistical Mechanics*, Lecture Notes in Physics 159 (1982), [doi:10.1007/3-540-11559-5](https://doi.org/10.1007/3-540-11559-5) | The same | bibliographic data only |
| J. B. Kogut, *An introduction to lattice gauge theory and spin systems*, [Rev. Mod. Phys. 51, 659 (1979)](https://doi.org/10.1103/RevModPhys.51.659) | Overview | bibliographic data only |
| R. Balian, J. M. Drouffe, C. Itzykson, *Gauge fields on a lattice. II. Gauge-invariant Ising model*, [Phys. Rev. D 11, 2098 (1975)](https://doi.org/10.1103/PhysRevD.11.2098) | Two dimensions, Ising spins | bibliographic data only |

### Particle physics

| Source | Used for | Read |
|---|---|---|
| P. A. M. Dirac, *The quantum theory of the electron*, [Proc. R. Soc. A 117, 610 (1928)](https://doi.org/10.1098/rspa.1928.0023) | The equation and its matrices: `ParticlePhysics/DiracEquation/` | bibliographic data only |
| W. Gordon, *Die Energieniveaus des Wasserstoffatoms nach der Diracschen Quantentheorie des Elektrons*, [Z. Phys. 48, 11 (1928)](https://doi.org/10.1007/BF01351570) | The bound states of the hydrogen atom: `ParticlePhysics/DiracEquation/Hydrogen/` | bibliographic data only |
| C. G. Darwin, *The wave equations of the electron*, [Proc. R. Soc. Lond. A 118, 654 (1928)](https://doi.org/10.1098/rspa.1928.0076) | The same | bibliographic data only |
| A. Sommerfeld, *Zur Quantentheorie der Spektrallinien*, [Ann. Phys. 356, 1 (1916)](https://doi.org/10.1002/andp.19163561702) | The formula for the energies | bibliographic data only |
| P. C. Martin, R. J. Glauber, *Relativistic Theory of Radiative Orbital Electron Capture*, [Phys. Rev. 109, 1307 (1958)](https://doi.org/10.1103/PhysRev.109.1307) | The reduction to an equation of second order | bibliographic data only |
| W. E. Lamb, R. C. Retherford, *Fine Structure of the Hydrogen Atom by a Microwave Method*, [Phys. Rev. 72, 241 (1947)](https://doi.org/10.1103/PhysRev.72.241) | The difference of `2s` and `2p` that the theory does not contain | bibliographic data only |
| H. Weyl, *Elektron und Gravitation. I*, [Z. Phys. 56, 330 (1929)](https://doi.org/10.1007/BF01339504) | The equations for the two chiralities | bibliographic data only |
| D. J. Gross, R. Jackiw, *Effect of anomalies on quasi-renormalizable theories*, [Phys. Rev. D 6, 477 (1972)](https://doi.org/10.1103/PhysRevD.6.477) | Why anomalies have to cancel: `ParticlePhysics/Anomalies/` | bibliographic data only |
| C. Q. Geng, R. E. Marshak, *Uniqueness of quark and lepton representations in the standard model from the anomalies viewpoint*, [Phys. Rev. D 39, 693 (1989)](https://doi.org/10.1103/PhysRevD.39.693) | Hypercharges from the cancellation of anomalies | bibliographic data only |
| J. A. Minahan, P. Ramond, R. C. Warner, *Comment on anomaly cancellation in the standard model*, [Phys. Rev. D 41, 715 (1990)](https://doi.org/10.1103/PhysRevD.41.715) | The same | bibliographic data only |
| J. Goldstone, *Field theories with « superconductor » solutions*, [Nuovo Cimento 19, 154 (1961)](https://doi.org/10.1007/BF02812722) | Goldstone's theorem: `ParticlePhysics/Electroweak/` | bibliographic data only |
| P. W. Higgs, *Broken symmetries and the masses of gauge bosons*, [Phys. Rev. Lett. 13, 508 (1964)](https://doi.org/10.1103/PhysRevLett.13.508) | Masses of gauge bosons | bibliographic data only |
| S. Weinberg, *A model of leptons*, [Phys. Rev. Lett. 19, 1264 (1967)](https://doi.org/10.1103/PhysRevLett.19.1264) | The electroweak theory | bibliographic data only |
| Z. Maki, M. Nakagawa, S. Sakata, *Remarks on the unified model of elementary particles*, [Prog. Theor. Phys. 28, 870 (1962)](https://doi.org/10.1143/PTP.28.870) | Mixing of neutrinos: `ParticlePhysics/FlavourMixing/` | bibliographic data only |
| M. Kobayashi, T. Maskawa, *CP-violation in the renormalizable theory of weak interaction*, [Prog. Theor. Phys. 49, 652 (1973)](https://doi.org/10.1143/PTP.49.652) | CP violation needs three generations | bibliographic data only |
| C. Jarlskog, *Commutator of the quark mass matrices in the standard electroweak model and a measure of maximal CP nonconservation*, [Phys. Rev. Lett. 55, 1039 (1985)](https://doi.org/10.1103/PhysRevLett.55.1039) | The invariant that measures CP violation | bibliographic data only |
| S. L. Glashow, J. Iliopoulos, L. Maiani, *Weak interactions with lepton-hadron symmetry*, [Phys. Rev. D 2, 1285 (1970)](https://doi.org/10.1103/PhysRevD.2.1285) | No change of flavour through neutral currents: `ParticlePhysics/FlavourMixing/MassMatrices.lean` | bibliographic data only |
| L.-L. Chau, W.-Y. Keung, *Comments on the parametrization of the Kobayashi–Maskawa matrix*, [Phys. Rev. Lett. 53, 1802 (1984)](https://doi.org/10.1103/PhysRevLett.53.1802) | Standard form of the mixing matrix | bibliographic data only |
| J. Bernabéu, G. C. Branco, M. Gronau, *CP restrictions on quark mass matrices*, [Phys. Lett. B 169, 243 (1986)](https://doi.org/10.1016/0370-2693%2886%2990659-3) | CP symmetry of the mass matrices | bibliographic data only |
| L. Wolfenstein, *Neutrino oscillations in matter*, [Phys. Rev. D 17, 2369 (1978)](https://doi.org/10.1103/PhysRevD.17.2369) | Neutrinos in matter: `ParticlePhysics/FlavourMixing/Matter.lean` | bibliographic data only |
| S. P. Mikheyev, A. Yu. Smirnov, *Resonant amplification of ν oscillations in matter and solar-neutrino spectroscopy*, [Nuovo Cimento C 9, 17 (1986)](https://doi.org/10.1007/BF02508049) | The resonance | bibliographic data only |
| V. A. Naumov, *Three-neutrino oscillations in matter, CP-violation and topological phases*, [Int. J. Mod. Phys. D 1, 379 (1992)](https://doi.org/10.1142/S0218271892000203) | The invariant of three flavours in matter | bibliographic data only |
| P. F. Harrison, W. G. Scott, *CP and T violation in neutrino oscillations and invariance of Jarlskog's determinant to matter effects*, [Phys. Lett. B 476, 349 (2000)](https://doi.org/10.1016/S0370-2693%2800%2900153-2) | The same | bibliographic data only |
| P. Minkowski, *μ → eγ at a rate of one out of 10⁹ muon decays?*, [Phys. Lett. B 67, 421 (1977)](https://doi.org/10.1016/0370-2693%2877%2990435-X) | Light neutrinos: `ParticlePhysics/FlavourMixing/Seesaw.lean` | bibliographic data only |
| A. De Rújula, H. Georgi, S. L. Glashow, *Hadron masses in a gauge theory*, [Phys. Rev. D 12, 147 (1975)](https://doi.org/10.1103/PhysRevD.12.147) | Spin forces: `ParticlePhysics/QuarkModel/SpinForces.lean` | bibliographic data only |
| M. Gell-Mann, *Symmetries of baryons and mesons*, [Phys. Rev. 125, 1067 (1962)](https://doi.org/10.1103/PhysRev.125.1067) | Flavour multiplets: `ParticlePhysics/QuarkModel/` | bibliographic data only |
| S. Okubo, *Note on unitary symmetry in strong interactions*, [Prog. Theor. Phys. 27, 949 (1962)](https://doi.org/10.1143/PTP.27.949) | Mass formula of the octet | bibliographic data only |
| M. Gell-Mann, *A schematic model of baryons and mesons*, [Phys. Lett. 8, 214 (1964)](https://doi.org/10.1016/S0031-9163%2864%2992001-3) | Quarks | bibliographic data only |
| O. W. Greenberg, *Spin and unitary-spin independence in a paraquark model of baryons and mesons*, [Phys. Rev. Lett. 13, 598 (1964)](https://doi.org/10.1103/PhysRevLett.13.598) | Symmetric spin–flavour states of three quarks | bibliographic data only |
| M. Y. Han, Y. Nambu, *Three-triplet model with double SU(3) symmetry*, [Phys. Rev. 139, B1006 (1965)](https://doi.org/10.1103/PhysRev.139.B1006) | Colour | bibliographic data only |
| F. Gürsey, L. A. Radicati, *Spin and unitary spin independence of strong interactions*, [Phys. Rev. Lett. 13, 173 (1964)](https://doi.org/10.1103/PhysRevLett.13.173) | The 56 states of the ground state baryons | bibliographic data only |
| M. A. B. Bég, B. W. Lee, A. Pais, *SU(6) and electromagnetic interactions*, [Phys. Rev. Lett. 13, 514 (1964)](https://doi.org/10.1103/PhysRevLett.13.514) | Magnetic moments | bibliographic data only |
| S. J. Parke, *Nonadiabatic level crossing in resonant neutrino oscillations*, [Phys. Rev. Lett. 57, 1275 (1986)](https://doi.org/10.1103/PhysRevLett.57.1275) | Solar neutrinos: `ParticlePhysics/FlavourMixing/{SolarNeutrinos,LevelCrossing}.lean` | bibliographic data only |
| W. C. Haxton, *Adiabatic Conversion of Solar Neutrinos*, [Phys. Rev. Lett. 57, 1271 (1986)](https://doi.org/10.1103/PhysRevLett.57.1271) | The same | bibliographic data only |
| H. A. Bethe, *Possible explanation of the solar-neutrino puzzle*, [Phys. Rev. Lett. 56, 1305 (1986)](https://doi.org/10.1103/PhysRevLett.56.1305) | The same | bibliographic data only |
| V. Weisskopf, E. Wigner, *Berechnung der natürlichen Linienbreite auf Grund der Diracschen Lichttheorie*, [Z. Phys. 63, 54 (1930)](https://doi.org/10.1007/BF01336768) | Exponential decay: `ParticlePhysics/NeutralMesons/` | bibliographic data only |
| M. Gell-Mann, A. Pais, *Behavior of neutral particles under charge conjugation*, [Phys. Rev. 97, 1387 (1955)](https://doi.org/10.1103/PhysRev.97.1387) | Mixing of neutral mesons | bibliographic data only |
| T. D. Lee, R. Oehme, C. N. Yang, *Remarks on possible noninvariance under time reversal and charge conjugation*, [Phys. Rev. 106, 340 (1957)](https://doi.org/10.1103/PhysRev.106.340) | CP violation in the mixing | bibliographic data only |
| T. D. Lee, L. Wolfenstein, *Analysis of CP-noninvariant interactions and the K₁⁰, K₂⁰ system*, [Phys. Rev. 138, B1490 (1965)](https://doi.org/10.1103/PhysRev.138.B1490) | Overlap of the decaying states | bibliographic data only |
| D. J. Gross, F. Wilczek, *Ultraviolet behavior of non-Abelian gauge theories*, [Phys. Rev. Lett. 30, 1343 (1973)](https://doi.org/10.1103/PhysRevLett.30.1343) | Running couplings: `ParticlePhysics/Unification/`; the beta function is an input | bibliographic data only |
| H. D. Politzer, *Reliable perturbative results for strong interactions?*, [Phys. Rev. Lett. 30, 1346 (1973)](https://doi.org/10.1103/PhysRevLett.30.1346) | The same | bibliographic data only |
| H. Georgi, S. L. Glashow, *Unity of all elementary-particle forces*, [Phys. Rev. Lett. 32, 438 (1974)](https://doi.org/10.1103/PhysRevLett.32.438) | The group SU(5) | bibliographic data only |
| H. Georgi, H. R. Quinn, S. Weinberg, *Hierarchy of interactions in unified gauge theories*, [Phys. Rev. Lett. 33, 451 (1974)](https://doi.org/10.1103/PhysRevLett.33.451) | `sin² θ_W = 3/8`, test of unification | bibliographic data only |
| A. H. Compton, *A quantum theory of the scattering of X-rays by light elements*, [Phys. Rev. 21, 483 (1923)](https://doi.org/10.1103/PhysRev.21.483) | Compton's shift: `ParticlePhysics/DecaysAndCollisions/Compton*.lean` | bibliographic data only |
| O. Klein, Y. Nishina, *Über die Streuung von Strahlung durch freie Elektronen nach der neuen relativistischen Quantendynamik von Dirac*, [Z. Phys. 52, 853 (1929)](https://doi.org/10.1007/BF01366453) | The cross section of Compton scattering | bibliographic data only |
| C. Møller, *Zur Theorie des Durchgangs schneller Elektronen durch Materie*, [Ann. Phys. 406, 531 (1932)](https://doi.org/10.1002/andp.19324060506) | Scattering of two electrons | bibliographic data only |
| H. J. Bhabha, *The scattering of positrons by electrons with exchange on Dirac's theory of the positron*, [Proc. R. Soc. Lond. A 154, 195 (1936)](https://doi.org/10.1098/rspa.1936.0046) | Scattering of an electron and a positron | bibliographic data only |
| B. Rossi, D. B. Hall, *Variation of the rate of decay of mesotrons with momentum*, [Phys. Rev. 59, 223 (1941)](https://doi.org/10.1103/PhysRev.59.223) | Moving particles live longer | bibliographic data only |
| J. Bailey et al., *Measurements of relativistic time dilatation for positive and negative muons in a circular orbit*, [Nature 268, 301 (1977)](https://doi.org/10.1038/268301a0) | The same, for planning | bibliographic data only |
| T. D. Lee, C. N. Yang, *Question of parity conservation in weak interactions*, [Phys. Rev. 104, 254 (1956)](https://doi.org/10.1103/PhysRev.104.254) | Violation of parity: `PolarizedMuonParity.lean` | bibliographic data only |
| C. S. Wu et al., *Experimental test of parity conservation in beta decay*, [Phys. Rev. 105, 1413 (1957)](https://doi.org/10.1103/PhysRev.105.1413) | The same, for planning | bibliographic data only |
| R. L. Garwin, L. M. Lederman, M. Weinrich, *Observations of the failure of conservation of parity and charge conjugation in meson decays: the magnetic moment of the free muon*, [Phys. Rev. 105, 1415 (1957)](https://doi.org/10.1103/PhysRev.105.1415) | Electrons of polarized muons | bibliographic data only |
| S. Weinberg, *Effects of a neutral intermediate boson in semileptonic processes*, [Phys. Rev. D 5, 1412 (1972)](https://doi.org/10.1103/PhysRevD.5.1412) | The neutral current: `NeutralCurrent.lean` | bibliographic data only |
| F. J. Hasert et al., *Search for elastic muon-neutrino electron scattering*, [Phys. Lett. B 46, 121 (1973)](https://doi.org/10.1016/0370-2693%2873%2990494-2) | Scattering of neutrinos by electrons | bibliographic data only |
| S. Dimopoulos, S. Raby, F. Wilczek, *Supersymmetry and the scale of unification*, [Phys. Rev. D 24, 1681 (1981)](https://doi.org/10.1103/PhysRevD.24.1681) | Coefficients of the supersymmetric extension, quoted only | bibliographic data only |
| E. Fermi, *Versuch einer Theorie der β-Strahlen. I*, [Z. Phys. 88, 161 (1934)](https://doi.org/10.1007/BF01351864) | The coupling of four fermions and the rule for the rate: `ParticlePhysics/DecaysAndCollisions/` | bibliographic data only |
| R. P. Feynman, M. Gell-Mann, *Theory of the Fermi interaction*, [Phys. Rev. 109, 193 (1958)](https://doi.org/10.1103/PhysRev.109.193) | The `V − A` coupling | bibliographic data only |
| L. Michel, *Interaction between four half-spin particles and the decay of the μ-meson*, [Proc. Phys. Soc. A 63, 514 (1950)](https://doi.org/10.1088/0370-1298/63/5/311) | The spectrum of the electron | bibliographic data only |
| J. Ellis, M. K. Gaillard, D. V. Nanopoulos, *A phenomenological profile of the Higgs boson*, [Nucl. Phys. B 106, 292 (1976)](https://doi.org/10.1016/0550-3213%2876%2990382-5) | Decays of the Higgs boson: `ParticlePhysics/WeakBosons/` | bibliographic data only |
| B. W. Lee, C. Quigg, H. B. Thacker, *Strength of Weak Interactions at Very High Energies and the Higgs Boson Mass*, [Phys. Rev. Lett. 38, 883 (1977)](https://doi.org/10.1103/PhysRevLett.38.883); *Weak interactions at very high energies: The role of the Higgs-boson mass*, [Phys. Rev. D 16, 1519 (1977)](https://doi.org/10.1103/PhysRevD.16.1519) | The bound on the mass of the Higgs boson | bibliographic data only |
| J. M. Cornwall, D. N. Levin, G. Tiktopoulos, *Derivation of gauge invariance from high-energy unitarity bounds on the S matrix*, [Phys. Rev. D 10, 1145 (1974)](https://doi.org/10.1103/PhysRevD.10.1145) | The equivalence theorem, an input that is not derived | bibliographic data only |
| I. Bigi, Y. Dokshitzer, V. Khoze, J. Kühn, P. Zerwas, *Production and decay properties of ultra-heavy quarks*, [Phys. Lett. B 181, 157 (1986)](https://doi.org/10.1016/0370-2693%2886%2991275-X) | The decay of the top quark | bibliographic data only |
| G. L. Kane, G. A. Ladinsky, C.-P. Yuan, *Using the top quark for testing standard-model polarization and CP predictions*, [Phys. Rev. D 45, 124 (1992)](https://doi.org/10.1103/PhysRevD.45.124) | The longitudinal W bosons | bibliographic data only |
| The ALEPH, DELPHI, L3, OPAL and SLD Collaborations and others, *Precision electroweak measurements on the Z resonance*, [Phys. Rep. 427, 257 (2006)](https://doi.org/10.1016/j.physrep.2005.12.006) | The measured widths and the number of light neutrinos | bibliographic data only |

### Photons, electrons and positrons

| Source | Used for | Read |
|---|---|---|
| P. A. M. Dirac, *On the Annihilation of Electrons and Protons*, [Proc. Camb. Phil. Soc. 26, 361 (1930)](https://doi.org/10.1017/S0305004100016091) | `ParticlePhysics/PairProcesses/{Annihilation,AnnihilationCrossSection}.lean` | bibliographic data only |
| G. Breit, J. A. Wheeler, *Collision of Two Light Quanta*, [Phys. Rev. 46, 1087 (1934)](https://doi.org/10.1103/PhysRev.46.1087); R. J. Gould, G. P. Schréder, *Pair Production in Photon-Photon Collisions*, [Phys. Rev. 155, 1404 (1967)](https://doi.org/10.1103/PhysRev.155.1404) | `ParticlePhysics/PairProcesses/PairCreation.lean` | bibliographic data only |
| J. A. Wheeler, *Polyelectrons*, [Ann. N. Y. Acad. Sci. 48, 219 (1946)](https://doi.org/10.1111/j.1749-6632.1946.tb31764.x); C. N. Yang, *Selection Rules for the Dematerialization of a Particle into Two Photons*, [Phys. Rev. 77, 242 (1950)](https://doi.org/10.1103/PhysRev.77.242); M. Deutsch, *Evidence for the Formation of Positronium in Gases*, [Phys. Rev. 82, 455 (1951)](https://doi.org/10.1103/PhysRev.82.455) | `ParticlePhysics/PairProcesses/Positronium.lean` | bibliographic data only |
| A. Ore, J. L. Powell, *Three-Photon Annihilation of an Electron-Positron Pair*, [Phys. Rev. 75, 1696 (1949)](https://doi.org/10.1103/PhysRev.75.1696) | `ParticlePhysics/PairProcesses/{ThreePhotons,ThreePhotonRate}.lean` | bibliographic data only |
| W. Heisenberg, H. Euler, *Folgerungen aus der Diracschen Theorie des Positrons*, [Z. Phys. 98, 714 (1936)](https://doi.org/10.1007/BF01343663); J. Schwinger, *On Gauge Invariance and Vacuum Polarization*, [Phys. Rev. 82, 664 (1951)](https://doi.org/10.1103/PhysRev.82.664) | `ParticlePhysics/StrongFields/{LandauSea,HeisenbergEuler}.lean` | bibliographic data only |
| R. Baier, P. Breitenlohner, *The vacuum refraction index in the presence of external fields*, [Nuovo Cimento B 47, 117 (1967)](https://doi.org/10.1007/bf02712312); S. L. Adler, *Photon splitting and photon dispersion in a strong magnetic field*, [Ann. Phys. 67, 599 (1971)](https://doi.org/10.1016/0003-4916%2871%2990154-0) | `ParticlePhysics/StrongFields/VacuumBirefringence.lean`, `Electromagnetism/NonlinearVacuum/Birefringence.lean` | bibliographic data only |
| M. Born, L. Infeld, *Foundations of the new field theory*, [Proc. R. Soc. Lond. A 144, 425 (1934)](https://doi.org/10.1098/rspa.1934.0059); G. Boillat, *Nonlinear Electrodynamics: Lagrangians and Equations of Motion*, [J. Math. Phys. 11, 941 (1970)](https://doi.org/10.1063/1.1665231) | `Electromagnetism/NonlinearVacuum/` | bibliographic data only |
| N. Bohr, *On the theory of the decrease of velocity of moving electrified particles on passing through matter*, [Philos. Mag. 25, 10 (1913)](https://doi.org/10.1080/14786440108634305) | `Electromagnetism/EquivalentPhotons/Impulse.lean` | bibliographic data only |
| E. Fermi, *Über die Theorie des Stoßes zwischen Atomen und elektrisch geladenen Teilchen*, [Z. Phys. 29, 315 (1924)](https://doi.org/10.1007/BF03184853); C. F. v. Weizsäcker, *Ausstrahlung bei Stößen sehr schneller Elektronen*, [Z. Phys. 88, 612 (1934)](https://doi.org/10.1007/BF01333110); E. J. Williams, *Nature of the High Energy Particles of Penetrating Radiation and Status of Ionization and Radiation Formulae*, [Phys. Rev. 45, 729 (1934)](https://doi.org/10.1103/PhysRev.45.729) | `Electromagnetism/EquivalentPhotons/Spectrum.lean` | bibliographic data only |
| A. Einstein, *Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt*, [Ann. Phys. 322, 132 (1905)](https://doi.org/10.1002/andp.19053220607); M. Stobbe, *Zur Quantenmechanik photoelektrischer Prozesse*, [Ann. Phys. 399, 661 (1930)](https://doi.org/10.1002/andp.19303990604) | `AtomicPhysics/Photoionization/` | bibliographic data only |
| H. B. G. Casimir, D. Polder, *The Influence of Retardation on the London-van der Waals Forces*, [Phys. Rev. 73, 360 (1948)](https://doi.org/10.1103/PhysRev.73.360) | `AtomicPhysics/Molecules/{PhotonExchange,CasimirPolder}.lean` | bibliographic data only |

### Scattering of light by light

| Source | Used for | Read |
|---|---|---|
| H. Euler, B. Kockel, *Über die Streuung von Licht an Licht nach der Diracschen Theorie*, [Naturwissenschaften 23, 246 (1935)](https://doi.org/10.1007/BF01493898); R. Karplus, M. Neuman, *The Scattering of Light by Light*, [Phys. Rev. 83, 776 (1951)](https://doi.org/10.1103/PhysRev.83.776) | `ParticlePhysics/LightByLight/{Amplitude,Helicity,CentreOfMomentum,CrossSection}.lean` | bibliographic data only |
| W. Heisenberg, H. Euler, *Folgerungen aus der Diracschen Theorie des Positrons*, [Z. Phys. 98, 714 (1936)](https://doi.org/10.1007/BF01343663); J. Schwinger, *On Gauge Invariance and Vacuum Polarization*, [Phys. Rev. 82, 664 (1951)](https://doi.org/10.1103/PhysRev.82.664) | `ParticlePhysics/LightByLight/Weights.lean` | bibliographic data only |
| L. D. Landau, *On the angular momentum of a system of two photons*, Dokl. Akad. Nauk SSSR 60, 207 (1948); C. N. Yang, *Selection Rules for the Dematerialization of a Particle into Two Photons*, [Phys. Rev. 77, 242 (1950)](https://doi.org/10.1103/PhysRev.77.242) | `ParticlePhysics/LightByLight/LandauYang.lean` | bibliographic data only |
| J. I. Latorre, P. Pascual, R. Tarrach, *Speed of light in non-trivial vacua*, [Nucl. Phys. B 437, 60 (1995)](https://doi.org/10.1016/0550-3213%2894%2900490-6); S. L. Adler, *Photon splitting and photon dispersion in a strong magnetic field*, [Ann. Phys. 67, 599 (1971)](https://doi.org/10.1016/0003-4916%2871%2990154-0) | `ParticlePhysics/LightByLight/{ProbeEquations,ProbeIndex,PhotonGas}.lean` | bibliographic data only |
| ATLAS Collaboration, *Evidence for light-by-light scattering in heavy-ion collisions with the ATLAS detector at the LHC*, [Nat. Phys. 13, 852 (2017)](https://doi.org/10.1038/nphys4208); ATLAS Collaboration, *Observation of Light-by-Light Scattering in Ultraperipheral Pb+Pb Collisions with the ATLAS Detector*, [Phys. Rev. Lett. 123, 052001 (2019)](https://doi.org/10.1103/PhysRevLett.123.052001); CMS Collaboration, *Measurement of light-by-light scattering and the Breit-Wheeler process, and search for axion-like particles in ultraperipheral PbPb collisions at √s_NN = 5.02 TeV*, [JHEP 08 (2025) 006](https://doi.org/10.1007/JHEP08%282025%29006) | That the scattering has been observed | bibliographic data only |

### Charged particles in matter

| Source | Used for | Read |
|---|---|---|
| N. Bohr, *On the theory of the decrease of velocity of moving electrified particles on passing through matter*, [Philos. Mag. 25, 10 (1913)](https://doi.org/10.1080/14786440108634305); N. Bohr, *On the decrease of velocity of swiftly moving electrified particles in passing through matter*, [Philos. Mag. 30, 581 (1915)](https://doi.org/10.1080/14786441008635432) | `AtomicPhysics/StoppingPower/{Pulse,Bohr,CloseCollisions}.lean` | bibliographic data only |
| H. Bethe, *Zur Theorie des Durchgangs schneller Korpuskularstrahlen durch Materie*, [Ann. Phys. 397, 325 (1930)](https://doi.org/10.1002/andp.19303970303); M. Inokuti, *Inelastic Collisions of Fast Charged Particles with Atoms and Molecules – The Bethe Theory Revisited*, [Rev. Mod. Phys. 43, 297 (1971)](https://doi.org/10.1103/RevModPhys.43.297); P. Sigmund, U. Haagerup, *Bethe stopping theory for a harmonic oscillator and Bohr's oscillator model of atomic stopping*, [Phys. Rev. A 34, 892 (1986)](https://doi.org/10.1103/PhysRevA.34.892) | `AtomicPhysics/StoppingPower/BetheOscillator.lean` | bibliographic data only |
| W. H. Bragg, R. Kleeman, *On the α particles of radium, and their loss of range in passing through various atoms and molecules*, [Philos. Mag. 10, 318 (1905)](https://doi.org/10.1080/14786440509463378) | `AtomicPhysics/StoppingPower/Range.lean` | bibliographic data only |
| J. Lindhard, *Influence of crystal lattice on motion of energetic charged particles*, Mat. Fys. Medd. Dan. Vid. Selsk. 34, no. 14 (1965); D. S. Gemmell, *Channeling and related effects in the motion of charged particles through crystals*, [Rev. Mod. Phys. 46, 129 (1974)](https://doi.org/10.1103/RevModPhys.46.129) | `AtomicPhysics/StoppingPower/Channeling/` | bibliographic data only |

### Beyond the Standard Model and dark matter

| Source | Used for | Read |
|---|---|---|
| R. D. Peccei, H. R. Quinn, *CP Conservation in the Presence of Pseudoparticles*, [Phys. Rev. Lett. 38, 1440 (1977)](https://doi.org/10.1103/PhysRevLett.38.1440); S. Weinberg, *A New Light Boson?*, [Phys. Rev. Lett. 40, 223 (1978)](https://doi.org/10.1103/PhysRevLett.40.223); F. Wilczek, *Problem of Strong P and T Invariance in the Presence of Instantons*, [Phys. Rev. Lett. 40, 279 (1978)](https://doi.org/10.1103/PhysRevLett.40.279) | `ParticlePhysics/Axions/PecceiQuinn.lean` | bibliographic data only |
| P. Di Vecchia, G. Veneziano, *Chiral dynamics in the large N limit*, [Nucl. Phys. B 171, 253 (1980)](https://doi.org/10.1016/0550-3213%2880%2990370-3) | `ParticlePhysics/Axions/VacuumEnergy.lean` | bibliographic data only |
| J. Preskill, M. B. Wise, F. Wilczek, *Cosmology of the invisible axion*, [Phys. Lett. B 120, 127 (1983)](https://doi.org/10.1016/0370-2693%2883%2990637-8); L. F. Abbott, P. Sikivie, *A cosmological bound on the invisible axion*, [Phys. Lett. B 120, 133 (1983)](https://doi.org/10.1016/0370-2693%2883%2990638-X); M. Dine, W. Fischler, *The not-so-harmless axion*, [Phys. Lett. B 120, 137 (1983)](https://doi.org/10.1016/0370-2693%2883%2990639-1) | `ParticlePhysics/Axions/{Cosmology,Dilution}.lean` | bibliographic data only |
| P. Sikivie, *Experimental Tests of the "Invisible" Axion*, [Phys. Rev. Lett. 51, 1415 (1983)](https://doi.org/10.1103/PhysRevLett.51.1415); G. Raffelt, L. Stodolsky, *Mixing of the photon with low-mass particles*, [Phys. Rev. D 37, 1237 (1988)](https://doi.org/10.1103/PhysRevD.37.1237) | `ParticlePhysics/Axions/{Electrodynamics,PhotonConversion}.lean` | bibliographic data only |
| S. Weinberg, *Baryon- and Lepton-Nonconserving Processes*, [Phys. Rev. Lett. 43, 1566 (1979)](https://doi.org/10.1103/PhysRevLett.43.1566); F. Wilczek, A. Zee, *Operator Analysis of Nucleon Decay*, [Phys. Rev. Lett. 43, 1571 (1979)](https://doi.org/10.1103/PhysRevLett.43.1571); A. Kobach, *Baryon number, lepton number, and operator dimension in the Standard Model*, [Phys. Lett. B 758, 455 (2016)](https://doi.org/10.1016/j.physletb.2016.05.050) | `ParticlePhysics/BaryonNumber/Operators.lean` | bibliographic data only |
| A. J. Buras, J. Ellis, M. K. Gaillard, D. V. Nanopoulos, *Aspects of the grand unification of strong, weak and electromagnetic interactions*, [Nucl. Phys. B 135, 66 (1978)](https://doi.org/10.1016/0550-3213%2878%2990214-6) | `ParticlePhysics/BaryonNumber/GrandUnification.lean`, `ParticlePhysics/BaryonNumber/HeavyBosons.lean` | bibliographic data only |
| V. A. Kuzmin, V. A. Rubakov, M. E. Shaposhnikov, *On anomalous electroweak baryon-number non-conservation in the early universe*, [Phys. Lett. B 155, 36 (1985)](https://doi.org/10.1016/0370-2693%2885%2991028-7); J. A. Harvey, M. S. Turner, *Cosmological baryon and lepton number in the presence of electroweak fermion-number violation*, [Phys. Rev. D 42, 3344 (1990)](https://doi.org/10.1103/PhysRevD.42.3344); G. 't Hooft, *Symmetry breaking through Bell–Jackiw anomalies*, [Phys. Rev. Lett. 37, 8 (1976)](https://doi.org/10.1103/PhysRevLett.37.8) | `ParticlePhysics/BaryonNumber/{ChemicalEquilibrium,CurrentAnomaly}.lean` | bibliographic data only |
| S. Coleman, E. Weinberg, *Radiative Corrections as the Origin of Spontaneous Symmetry Breaking*, [Phys. Rev. D 7, 1888 (1973)](https://doi.org/10.1103/PhysRevD.7.1888) | `ParticlePhysics/RadiativeBreaking/` | bibliographic data only |
| V. C. Rubin, W. K. Ford, *Rotation of the Andromeda Nebula from a Spectroscopic Survey of Emission Regions*, [Astrophys. J. 159, 379 (1970)](https://doi.org/10.1086/150317); J. F. Navarro, C. S. Frenk, S. D. M. White, *The Structure of Cold Dark Matter Halos*, [Astrophys. J. 462, 563 (1996)](https://doi.org/10.1086/177173) | `Astrophysics/DarkMatter/RotationCurves.lean` | bibliographic data only |
| S. Tremaine, J. E. Gunn, *Dynamical Role of Light Neutral Leptons in Cosmology*, [Phys. Rev. Lett. 42, 407 (1979)](https://doi.org/10.1103/PhysRevLett.42.407) | `Astrophysics/DarkMatter/PhaseSpace.lean`, only with Pauli's principle | bibliographic data only |
| W. Hu, R. Barkana, A. Gruzinov, *Fuzzy Cold Dark Matter: The Wave Properties of Ultralight Particles*, [Phys. Rev. Lett. 85, 1158 (2000)](https://doi.org/10.1103/PhysRevLett.85.1158) | `Astrophysics/DarkMatter/Fuzzy.lean` | bibliographic data only |
| M. W. Goodman, E. Witten, *Detectability of certain dark-matter candidates*, [Phys. Rev. D 31, 3059 (1985)](https://doi.org/10.1103/PhysRevD.31.3059); A. K. Drukier, K. Freese, D. N. Spergel, *Detecting cold dark-matter candidates*, [Phys. Rev. D 33, 3495 (1986)](https://doi.org/10.1103/PhysRevD.33.3495); J. D. Lewin, P. F. Smith, *Review of mathematics, numerical factors, and corrections for dark matter experiments based on elastic nuclear recoil*, [Astropart. Phys. 6, 87 (1996)](https://doi.org/10.1016/S0927-6505%2896%2900047-3) | `Astrophysics/DarkMatter/{Recoil,Halo}.lean` | bibliographic data only |

### Chiral symmetry and Goldstone modes

| Source | Used for | Read |
|---|---|---|
| M. L. Goldberger, S. B. Treiman, *Decay of the Pi Meson*, [Phys. Rev. 110, 1178 (1958)](https://doi.org/10.1103/PhysRev.110.1178) | Axial current of the nucleon: `ParticlePhysics/ChiralSymmetry/` | bibliographic data only |
| M. Gell-Mann, M. Lévy, *The axial vector current in beta decay*, [Nuovo Cimento 16, 705 (1960)](https://doi.org/10.1007/BF02859738) | The linear and the nonlinear sigma model | bibliographic data only |
| Y. Nambu, G. Jona-Lasinio, *Dynamical Model of Elementary Particles Based on an Analogy with Superconductivity. I*, [Phys. Rev. 122, 345 (1961)](https://doi.org/10.1103/PhysRev.122.345) | Mass from the interaction, the massless pion | bibliographic data only |
| J. Goldstone, A. Salam, S. Weinberg, *Broken Symmetries*, [Phys. Rev. 127, 965 (1962)](https://doi.org/10.1103/PhysRev.127.965) | Massless modes of a broken symmetry | bibliographic data only |
| S. L. Adler, *Consistency Conditions on the Strong Interactions Implied by a Partially Conserved Axial-Vector Current*, [Phys. Rev. 137, B1022 (1965)](https://doi.org/10.1103/PhysRev.137.B1022); S. Weinberg, *Pion Scattering Lengths*, [Phys. Rev. Lett. 17, 616 (1966)](https://doi.org/10.1103/PhysRevLett.17.616); S. Weinberg, *Phenomenological Lagrangians*, [Physica A 96, 327 (1979)](https://doi.org/10.1016/0378-4371%2879%2990223-1) | Scattering of pions at low energy | bibliographic data only |
| S. Coleman, J. Wess, B. Zumino, *Structure of Phenomenological Lagrangians. I*, [Phys. Rev. 177, 2239 (1969)](https://doi.org/10.1103/PhysRev.177.2239) | Independence of the choice of the field | bibliographic data only |
| M. Gell-Mann, R. J. Oakes, B. Renner, *Behavior of Current Divergences under SU3×SU3*, [Phys. Rev. 175, 2195 (1968)](https://doi.org/10.1103/PhysRev.175.2195); R. Dashen, *Chiral SU(3)⊗SU(3) as a Symmetry of the Strong Interactions*, [Phys. Rev. 183, 1245 (1969)](https://doi.org/10.1103/PhysRev.183.1245); S. Weinberg, *The Problem of Mass*, [Trans. N. Y. Acad. Sci. 38, 185 (1977)](https://doi.org/10.1111/j.2164-0947.1977.tb02958.x) | Masses of the light mesons and quarks | bibliographic data only |
| H. B. Nielsen, S. Chadha, *On how to count Goldstone bosons*, [Nucl. Phys. B 105, 445 (1976)](https://doi.org/10.1016/0550-3213%2876%2990025-0); H. Watanabe, H. Murayama, *Unified Description of Nambu-Goldstone Bosons without Lorentz Invariance*, [Phys. Rev. Lett. 108, 251602 (2012)](https://doi.org/10.1103/PhysRevLett.108.251602); Y. Hidaka, *Counting Rule for Nambu-Goldstone Modes in Nonrelativistic Systems*, [Phys. Rev. Lett. 110, 091601 (2013)](https://doi.org/10.1103/PhysRevLett.110.091601) | The number of modes: `QuantumFieldTheory/GoldstoneModes/` | bibliographic data only |

### Quarks and gluons in the proton

| Source | Used for | Read |
|---|---|---|
| J. D. Bjorken, *Asymptotic Sum Rules at Infinite Momentum*, [Phys. Rev. 179, 1547 (1969)](https://doi.org/10.1103/PhysRev.179.1547) | Scaling of the structure functions: `ParticlePhysics/Partons/` | bibliographic data only |
| R. P. Feynman, *Very High-Energy Collisions of Hadrons*, [Phys. Rev. Lett. 23, 1415 (1969)](https://doi.org/10.1103/PhysRevLett.23.1415) | The parton model | bibliographic data only |
| J. D. Bjorken, E. A. Paschos, *Inelastic Electron-Proton and γ-Proton Scattering and the Structure of the Nucleon*, [Phys. Rev. 185, 1975 (1969)](https://doi.org/10.1103/PhysRev.185.1975) | The same, with quarks | bibliographic data only |
| C. G. Callan, D. J. Gross, *High-Energy Electroproduction and the Constitution of the Electric Current*, [Phys. Rev. Lett. 22, 156 (1969)](https://doi.org/10.1103/PhysRevLett.22.156) | The spin of the partons | bibliographic data only |
| O. Nachtmann, *Inequalities for structure functions of deep inelastic lepton-nucleon scattering*, [Nucl. Phys. B 38, 397 (1972)](https://doi.org/10.1016/0550-3213%2872%2990317-3) | Bounds for the ratio of neutron and proton | bibliographic data only |
| K. Gottfried, *Sum Rule for High-Energy Electron-Proton Scattering*, [Phys. Rev. Lett. 18, 1174 (1967)](https://doi.org/10.1103/PhysRevLett.18.1174) | The sum rule | bibliographic data only |
| G. Altarelli, G. Parisi, *Asymptotic freedom in parton language*, [Nucl. Phys. B 126, 298 (1977)](https://doi.org/10.1016/0550-3213%2877%2990384-4) | The rates of the branchings and the equations of the evolution | bibliographic data only |
| D. J. Gross, F. Wilczek, *Asymptotically free gauge theories. II*, [Phys. Rev. D 9, 980 (1974)](https://doi.org/10.1103/PhysRevD.9.980) | The violation of scaling | bibliographic data only |
| M. Gell-Mann, *Symmetries of Baryons and Mesons*, [Phys. Rev. 125, 1067 (1962)](https://doi.org/10.1103/PhysRev.125.1067) | The eight matrices of the colour factor | bibliographic data only |

### Radiative corrections

| Source | Used for | Read |
|---|---|---|
| J. Schwinger, *On Quantum-Electrodynamics and the Magnetic Moment of the Electron*, [Phys. Rev. 73, 416 (1948)](https://doi.org/10.1103/PhysRev.73.416) | The result `α/2π`: `ParticlePhysics/RadiativeCorrections/` | bibliographic data only |
| P. Kusch, H. M. Foley, *The Magnetic Moment of the Electron*, [Phys. Rev. 74, 250 (1948)](https://doi.org/10.1103/PhysRev.74.250) | The first measurement | bibliographic data only |
| R. P. Feynman, *Space-Time Approach to Quantum Electrodynamics*, [Phys. Rev. 76, 769 (1949)](https://doi.org/10.1103/PhysRev.76.769) | The rules for the amplitude, parameters for the denominators | bibliographic data only |
| W. Pauli, F. Villars, *On the Invariant Regularization in Relativistic Quantum Theory*, [Rev. Mod. Phys. 21, 434 (1949)](https://doi.org/10.1103/RevModPhys.21.434) | The regularization | bibliographic data only |
| X. Fan, T. G. Myers, B. A. D. Sukra, G. Gabrielse, *Measurement of the Electron Magnetic Moment*, [Phys. Rev. Lett. 130, 071801 (2023)](https://doi.org/10.1103/PhysRevLett.130.071801) | The measured value for the electron | bibliographic data only |
| Muon g−2 Collaboration, *Measurement of the Positive Muon Anomalous Magnetic Moment to 0.20 ppm*, [Phys. Rev. Lett. 131, 161802 (2023)](https://doi.org/10.1103/PhysRevLett.131.161802); *… to 127 ppb*, [Phys. Rev. Lett. 135 (2025)](https://doi.org/10.1103/7clf-sm2v) | The measured value for the muon | bibliographic data only |
| E. A. Uehling, *Polarization Effects in the Positron Theory*, [Phys. Rev. 48, 55 (1935)](https://doi.org/10.1103/PhysRev.48.55) | The correction to Coulomb's law: `ParticlePhysics/VacuumPolarization/` | bibliographic data only |
| W. E. Lamb, R. C. Retherford, *Fine Structure of the Hydrogen Atom by a Microwave Method*, [Phys. Rev. 72, 241 (1947)](https://doi.org/10.1103/PhysRev.72.241) | The measured splitting of 2s and 2p | bibliographic data only |
| J. Schwinger, *Quantum Electrodynamics. II. Vacuum Polarization and Self-Energy*, [Phys. Rev. 75, 651 (1949)](https://doi.org/10.1103/PhysRev.75.651) | The polarization of the vacuum | bibliographic data only |
| F. J. Dyson, *The S Matrix in Quantum Electrodynamics*, [Phys. Rev. 75, 1736 (1949)](https://doi.org/10.1103/PhysRev.75.1736) | The chain of loops and the renormalized charge | bibliographic data only |
| M. Gell-Mann, F. E. Low, *Quantum Electrodynamics at Small Distances*, [Phys. Rev. 95, 1300 (1954)](https://doi.org/10.1103/PhysRev.95.1300) | The charge as a function of the momentum | bibliographic data only |
| T. Appelquist, J. Carazzone, *Infrared singularities and massive fields*, [Phys. Rev. D 11, 2856 (1975)](https://doi.org/10.1103/PhysRevD.11.2856) | Heavy fields decouple | bibliographic data only |
| F. Bloch, A. Nordsieck, *Note on the Radiation Field of the Electron*, [Phys. Rev. 52, 54 (1937)](https://doi.org/10.1103/PhysRev.52.54) | Soft photons and the resolution of the detector: `ParticlePhysics/InfraredPhotons/` | bibliographic data only |
| V. F. Weisskopf, *On the Self-Energy and the Electromagnetic Field of the Electron*, [Phys. Rev. 56, 72 (1939)](https://doi.org/10.1103/PhysRev.56.72) | The logarithm in the shift of the mass: `ParticlePhysics/ElectronSelfEnergy/` | bibliographic data only |
| H. A. Bethe, *The Electromagnetic Shift of Energy Levels*, [Phys. Rev. 72, 339 (1947)](https://doi.org/10.1103/PhysRev.72.339) | The shift of a level by its self-energy | bibliographic data only |
| F. J. Dyson, *The Radiation Theories of Tomonaga, Schwinger, and Feynman*, [Phys. Rev. 75, 486 (1949)](https://doi.org/10.1103/PhysRev.75.486); J. Schwinger, *Quantum Electrodynamics. III. The Electromagnetic Properties of the Electron—Radiative Corrections to Scattering*, [Phys. Rev. 76, 790 (1949)](https://doi.org/10.1103/PhysRev.76.790) | The propagator with its corrections; radiative corrections to scattering | bibliographic data only |
| J. C. Ward, *An Identity in Quantum Electrodynamics*, [Phys. Rev. 78, 182 (1950)](https://doi.org/10.1103/PhysRev.78.182); Y. Takahashi, *On the generalized Ward identity*, [Nuovo Cimento 6, 371 (1957)](https://doi.org/10.1007/BF02832514) | The identities of the vertex and the self-energy | bibliographic data only |
| D. R. Yennie, S. C. Frautschi, H. Suura, *The infrared divergence phenomena and high-energy processes*, [Ann. Phys. 13, 379 (1961)](https://doi.org/10.1016/0003-4916%2861%2990151-8); S. Weinberg, *Infrared Photons and Gravitons*, [Phys. Rev. 140, B516 (1965)](https://doi.org/10.1103/PhysRev.140.B516) | The soft factor and the infrared divergences | bibliographic data only |

### Semiclassical mechanics

| Source | Used for | Read |
|---|---|---|
| W. R. Hamilton, *On a general method in dynamics*, [Phil. Trans. R. Soc. Lond. 124, 247 (1834)](https://doi.org/10.1098/rstl.1834.0017); the same, *Second essay on a general method in dynamics*, [Phil. Trans. R. Soc. Lond. 125, 95 (1835)](https://doi.org/10.1098/rstl.1835.0009) | `ClassicalMechanics/HamiltonJacobi/` | bibliographic data only |
| A. Sommerfeld, *Zur Quantentheorie der Spektrallinien*, [Ann. Phys. 356, 1 (1916)](https://doi.org/10.1002/andp.19163561702) | The rule `∫ p dx = πħ(n + γ)`: `QuantumMechanics/Semiclassics/BohrSommerfeld.lean`, `ExactQuantization.lean` | bibliographic data only |
| H. Jeffreys, *On Certain Approximate Solutions of Linear Differential Equations of the Second Order*, [Proc. Lond. Math. Soc. s2-23, 428 (1925)](https://doi.org/10.1112/plms/s2-23.1.428) | `Mathematics/LiouvilleGreen.lean`, `Mathematics/AiryFunction.lean` | bibliographic data only |
| G. Wentzel, *Eine Verallgemeinerung der Quantenbedingungen für die Zwecke der Wellenmechanik*, [Z. Phys. 38, 518 (1926)](https://doi.org/10.1007/BF01397171); H. A. Kramers, *Wellenmechanik und halbzahlige Quantisierung*, [Z. Phys. 39, 828 (1926)](https://doi.org/10.1007/BF01451751) | `QuantumMechanics/Semiclassics/WentzelKramersBrillouin.lean` | bibliographic data only |
| R. E. Langer, *On the Connection Formulas and the Solutions of the Wave Equation*, [Phys. Rev. 51, 669 (1937)](https://doi.org/10.1103/PhysRev.51.669) | The term `(l + 1/2)²`: `QuantumMechanics/Semiclassics/ExactQuantization.lean` | bibliographic data only |
| F. W. J. Olver, *Error bounds for the Liouville–Green (or WKB) approximation*, [Proc. Camb. Phil. Soc. 57, 790 (1961)](https://doi.org/10.1017/S0305004100035945) | The bound of the error: `Mathematics/LiouvilleGreen.lean`, `Mathematics/AiryErrorBound.lean` | bibliographic data only |
| J. B. Keller, *Corrected Bohr–Sommerfeld quantum conditions for nonseparable systems*, [Ann. Phys. (N.Y.) 4, 180 (1958)](https://doi.org/10.1016/0003-4916%2858%2990032-0) | The phases of walls and turning points | bibliographic data only |
| H. Weyl, *Das asymptotische Verteilungsgesetz der Eigenwerte linearer partieller Differentialgleichungen*, [Math. Ann. 71, 441 (1912)](https://doi.org/10.1007/BF01456804) | The number of levels, here in one dimension: `QuantumMechanics/Semiclassics/WeylLaw.lean` | bibliographic data only |
| V. V. Nesvizhevsky et al., *Quantum states of neutrons in the Earth's gravitational field*, [Nature 415, 297 (2002)](https://doi.org/10.1038/415297a) | `QuantumMechanics/Semiclassics/Bouncer.lean` | bibliographic data only |

### Tunnelling and nuclei

| Source | Used for | Read |
|---|---|---|
| G. Gamow, *Zur Quantentheorie des Atomkernes*, [Z. Phys. 51, 204 (1928)](https://doi.org/10.1007/BF01343196) | Alpha decay: `NuclearPhysics/AlphaDecay.lean` | bibliographic data only |
| R. W. Gurney, E. U. Condon, *Wave mechanics and radioactive disintegration*, [Nature 122, 439 (1928)](https://doi.org/10.1038/122439a0) | The same | bibliographic data only |
| H. Geiger, J. M. Nuttall, *The ranges of the α particles from various radioactive substances and a relation between range and period of transformation*, [Phil. Mag. 22, 613 (1911)](https://doi.org/10.1080/14786441008637156) | The law for the lifetimes | bibliographic data only |
| P. Deift, E. Trubowitz, *Inverse scattering on the line*, [Commun. Pure Appl. Math. 32, 121 (1979)](https://doi.org/10.1002/cpa.3160320202) | Scattering on the line: `QuantumMechanics/OneDimension/` | bibliographic data only |
| B. Simon, *The bound state of weakly coupled Schrödinger operators in one and two dimensions*, [Ann. Phys. 97, 279 (1976)](https://doi.org/10.1016/0003-4916(76)90038-5) | Binding by weak attraction | bibliographic data only |
| S. Albeverio, F. Gesztesy, R. Høegh-Krohn, H. Holden, *Solvable Models in Quantum Mechanics*, [Springer (1988)](https://doi.org/10.1007/978-3-642-88201-2) | Point interactions | bibliographic data only |
| C. F. von Weizsäcker, *Zur Theorie der Kernmassen*, [Z. Phys. 96, 431 (1935)](https://doi.org/10.1007/BF01337700) | The mass formula: `NuclearPhysics/LiquidDrop.lean` | bibliographic data only |
| N. Bohr, J. A. Wheeler, *The mechanism of nuclear fission*, [Phys. Rev. 56, 426 (1939)](https://doi.org/10.1103/PhysRev.56.426) | Fission | bibliographic data only |
| M. Goeppert Mayer, *On closed shells in nuclei. II*, [Phys. Rev. 75, 1969 (1949)](https://doi.org/10.1103/PhysRev.75.1969) | The magic numbers: `NuclearPhysics/ShellModel.lean` | bibliographic data only |
| O. Haxel, J. H. D. Jensen, H. E. Suess, *On the "magic numbers" in nuclear structure*, [Phys. Rev. 75, 1766 (1949)](https://doi.org/10.1103/PhysRev.75.1766.2) | The same | bibliographic data only |

### Scattering by a potential

| Source | Used for | Read |
|---|---|---|
| M. Born, *Zur Quantenmechanik der Stoßvorgänge*, [Z. Phys. 37, 863 (1926)](https://doi.org/10.1007/BF01397477); B. A. Lippmann, J. Schwinger, *Variational Principles for Scattering Processes. I*, [Phys. Rev. 79, 469 (1950)](https://doi.org/10.1103/PhysRev.79.469) | The wave in space, its amplitude and the approximation for weak potentials: `QuantumMechanics/PotentialScattering/` | bibliographic data only |
| H. Faxén, J. Holtsmark, *Beitrag zur Theorie des Durchganges langsamer Elektronen durch Gase*, [Z. Phys. 45, 307 (1927)](https://doi.org/10.1007/BF01343053) | Phase shifts and partial waves | bibliographic data only |
| E. Feenberg, *The Scattering of Slow Electrons by Neutral Atoms*, [Phys. Rev. 40, 40 (1932)](https://doi.org/10.1103/PhysRev.40.40) | The optical theorem | bibliographic data only |
| G. Breit, E. Wigner, *Capture of Slow Neutrons*, [Phys. Rev. 49, 519 (1936)](https://doi.org/10.1103/PhysRev.49.519); E. P. Wigner, *Lower Limit for the Energy Derivative of the Scattering Phase Shift*, [Phys. Rev. 98, 145 (1955)](https://doi.org/10.1103/PhysRev.98.145) | Resonances and the time delay | bibliographic data only |
| H. A. Bethe, *Theory of the Effective Range in Nuclear Scattering*, [Phys. Rev. 76, 38 (1949)](https://doi.org/10.1103/PhysRev.76.38) | Low energies and weakly bound states | bibliographic data only |
| N. Levinson, *On the uniqueness of the potential in a Schrödinger equation for a given asymptotic phase*, Danske Vid. Selsk. Mat.-Fys. Medd. 25, no. 9 (1949); V. Bargmann, *On the Number of Bound States in a Central Field of Force*, [Proc. Natl. Acad. Sci. USA 38, 961 (1952)](https://doi.org/10.1073/pnas.38.11.961) | The number of bound states | bibliographic data only |
| H. Prüfer, *Neue Herleitung der Sturm-Liouvilleschen Reihenentwicklung stetiger Funktionen*, [Math. Ann. 95, 499 (1926)](https://doi.org/10.1007/BF01206624) | The angle that counts the zeros: `Mathematics/PrueferAngle.lean` | bibliographic data only |
| L. Spruch, L. Rosenberg, *Upper Bounds on Scattering Lengths for Static Potentials*, [Phys. Rev. 116, 1034 (1959)](https://doi.org/10.1103/PhysRev.116.1034); E. H. Lieb, J. Yngvason, *Ground State Energy of the Low Density Bose Gas*, [Phys. Rev. Lett. 80, 2504 (1998)](https://doi.org/10.1103/PhysRevLett.80.2504) | The variational principle for the scattering length | bibliographic data only |

### Scattering from general principles

| Source | Used for | Read |
|---|---|---|
| M. Froissart, *Asymptotic Behavior and Subtractions in the Mandelstam Representation*, [Phys. Rev. 123, 1053 (1961)](https://doi.org/10.1103/PhysRev.123.1053); A. Martin, *Unitarity and High-Energy Behavior of Scattering Amplitudes*, [Phys. Rev. 129, 1432 (1963)](https://doi.org/10.1103/PhysRev.129.1432) | The bound on the total cross section: `ParticlePhysics/ScatteringBounds/Froissart.lean` | bibliographic data only |
| Y. S. Jin, A. Martin, *Number of Subtractions in Fixed-Transfer Dispersion Relations*, [Phys. Rev. 135, B1375 (1964)](https://doi.org/10.1103/PhysRev.135.B1375); A. Martin, *Extension of the axiomatic analyticity domain of scattering amplitudes by unitarity – I*, [Nuovo Cimento A 42, 930 (1966)](https://doi.org/10.1007/BF02720568) | Where the analyticity and the growth come from that are hypotheses here | bibliographic data only |
| L. Łukaszuk, A. Martin, *Absolute upper bounds for ππ scattering*, [Nuovo Cimento A 52, 122 (1967)](https://doi.org/10.1007/BF02739279); A. Martin, *Froissart bound for inelastic cross sections*, [Phys. Rev. D 80, 065013 (2009)](https://doi.org/10.1103/PhysRevD.80.065013) | The coefficients of `log² s` for the total and the inelastic cross section | bibliographic data only |
| S. W. MacDowell, A. Martin, *Unitarity Bounds of the Scattering Amplitude and the Diffraction Peak*, [Phys. Rev. 135, B960 (1964)](https://doi.org/10.1103/PhysRev.135.B960) | The width of the forward peak: `ParticlePhysics/ScatteringBounds/ForwardPeak.lean` | bibliographic data only |
| W. Heisenberg, *Mesonenerzeugung als Stoßwellenproblem*, [Z. Phys. 133, 65 (1952)](https://doi.org/10.1007/BF01948683); H. Cheng, T. T. Wu, *Limit of Cross Sections at Infinite Energy*, [Phys. Rev. Lett. 24, 1456 (1970)](https://doi.org/10.1103/PhysRevLett.24.1456) | A model with cross sections that grow like `log² s`: `ParticlePhysics/ScatteringBounds/ImpactParameter.lean` | bibliographic data only |
| M. Gell-Mann, M. L. Goldberger, W. E. Thirring, *Use of Causality Conditions in Quantum Theory*, [Phys. Rev. 95, 1612 (1954)](https://doi.org/10.1103/PhysRev.95.1612) | Dispersion relations: `ParticlePhysics/ForwardDispersion/SumRule.lean` | bibliographic data only |
| A. Adams, N. Arkani-Hamed, S. Dubovsky, A. Nicolis, R. Rattazzi, *Causality, analyticity and an IR obstruction to UV completion*, [JHEP 10 (2006) 014](https://doi.org/10.1088/1126-6708/2006/10/014) | The sign of the quartic coupling: `ParticlePhysics/ForwardDispersion/Positivity.lean`, `Causality.lean` | bibliographic data only |
| I. Ya. Pomeranchuk, *Equality of the nucleon and antinucleon total interaction cross section at high energies*, Sov. Phys. JETP 7, 499 (1958) | `ParticlePhysics/ForwardDispersion/Pomeranchuk.lean` | bibliographic data only |
| G. Breit, E. Wigner, *Capture of Slow Neutrons*, [Phys. Rev. 49, 519 (1936)](https://doi.org/10.1103/PhysRev.49.519); E. P. Wigner, L. Eisenbud, *Higher Angular Momenta and Long Range Interaction in Resonance Reactions*, [Phys. Rev. 72, 29 (1947)](https://doi.org/10.1103/PhysRev.72.29) | The K matrix and resonances in several channels: `ParticlePhysics/ScatteringMatrix/` | bibliographic data only |
| K. M. Watson, *The Effect of Final State Interactions on Reaction Cross Sections*, [Phys. Rev. 88, 1163 (1952)](https://doi.org/10.1103/PhysRev.88.1163) | `ParticlePhysics/ScatteringMatrix/Watson.lean` | bibliographic data only |
| S. Weinberg, *Photons and Gravitons in S-Matrix Theory: Derivation of Charge Conservation and Equality of Gravitational and Inertial Mass*, [Phys. Rev. 135, B1049 (1964)](https://doi.org/10.1103/PhysRev.135.B1049) | `ParticlePhysics/SoftTheorems/` | bibliographic data only |

### Quantum field theory

| Source | Used for | Read |
|---|---|---|
| V. Fock, *Konfigurationsraum und zweite Quantelung*, [Z. Phys. 75, 622 (1932)](https://doi.org/10.1007/BF01344458) | Fock space: `QuantumFieldTheory/FockSpace/` | bibliographic data only |
| I. E. Segal, *Tensor algebras over Hilbert spaces. I*, [Trans. Am. Math. Soc. 81, 106 (1956)](https://doi.org/10.1090/S0002-9947-1956-0076317-8) | Second quantization of unitary operators | bibliographic data only |
| V. Bargmann, *On a Hilbert space of analytic functions and an associated integral transform. Part I*, [Commun. Pure Appl. Math. 14, 187 (1961)](https://doi.org/10.1002/cpa.3160140303) | States as functions with a reproducing kernel | bibliographic data only |
| H. Weyl, *Quantenmechanik und Gruppentheorie*, [Z. Phys. 46, 1 (1927)](https://doi.org/10.1007/BF02055756) | The commutation relations with unitary operators | bibliographic data only |
| W. Gordon, *Der Comptoneffekt nach der Schrödingerschen Theorie*, [Z. Phys. 40, 117 (1926)](https://doi.org/10.1007/BF01390840) | The Klein–Gordon equation: `QuantumFieldTheory/FreeField/` | bibliographic data only |
| P. Jordan, W. Pauli, *Zur Quantenelektrodynamik ladungsfreier Felder*, [Z. Phys. 47, 151 (1928)](https://doi.org/10.1007/BF02055793) | Commutators of fields at different times | bibliographic data only |
| R. Haag, D. Kastler, *An algebraic approach to quantum field theory*, [J. Math. Phys. 5, 848 (1964)](https://doi.org/10.1063/1.1704187) | The axioms: `QuantumFieldTheory/Postulates.lean` | bibliographic data only |
| P. Jordan, E. Wigner, *Über das Paulische Äquivalenzverbot*, [Z. Phys. 47, 631 (1928)](https://doi.org/10.1007/BF01331938) | The anticommutation relations: `QuantumFieldTheory/FermionicFock/` | bibliographic data only |
| P. A. M. Dirac, *The quantum theory of the electron*, [Proc. R. Soc. Lond. A 117, 610 (1928)](https://doi.org/10.1098/rspa.1928.0023) | The equation of the field: `QuantumFieldTheory/DiracField/` | bibliographic data only |
| P. A. M. Dirac, *A theory of electrons and protons*, [Proc. R. Soc. Lond. A 126, 360 (1930)](https://doi.org/10.1098/rspa.1930.0013) | The states of negative energy | bibliographic data only |
| W. Pauli, *The connection between spin and statistics*, [Phys. Rev. 58, 716 (1940)](https://doi.org/10.1103/PhysRev.58.716) | Spin and statistics: `QuantumFieldTheory/DiracField/SpinStatistics.lean` | bibliographic data only |
| H. B. G. Casimir, [*On the attraction between two perfectly conducting plates*](https://www.ph.nat.tum.de/fileadmin/w00bya/t75/pdf/Casimir1948.pdf), Proc. K. Ned. Akad. Wet. 51, 793 (1948) | The force between plates: `QuantumFieldTheory/Casimir/` | bibliographic data only |

### Conformal symmetry, relativistic strings and supersymmetric quantum mechanics

| Source | Used for | Read |
|---|---|---|
| M. A. Virasoro, *Subsidiary Conditions and Ghosts in Dual-Resonance Models*, [Phys. Rev. D 1, 2933 (1970)](https://doi.org/10.1103/PhysRevD.1.2933); A. A. Belavin, A. M. Polyakov, A. B. Zamolodchikov, *Infinite conformal symmetry in two-dimensional quantum field theory*, [Nucl. Phys. B 241, 333 (1984)](https://doi.org/10.1016/0550-3213%2884%2990052-X) | `QuantumFieldTheory/ConformalSymmetry/{Witt,Virasoro,Representations}.lean` | bibliographic data only |
| D. Friedan, Z. Qiu, S. Shenker, *Conformal Invariance, Unitarity, and Critical Exponents in Two Dimensions*, [Phys. Rev. Lett. 52, 1575 (1984)](https://doi.org/10.1103/PhysRevLett.52.1575) | The condition at the second level | bibliographic data only |
| H. W. J. Blöte, J. L. Cardy, M. P. Nightingale, *Conformal invariance, the central charge, and universal finite-size amplitudes at criticality*, [Phys. Rev. Lett. 56, 742 (1986)](https://doi.org/10.1103/PhysRevLett.56.742); I. Affleck, *Universal term in the free energy at a critical point and the conformal anomaly*, [Phys. Rev. Lett. 56, 746 (1986)](https://doi.org/10.1103/PhysRevLett.56.746) | `QuantumFieldTheory/ConformalSymmetry/CriticalChains.lean` | bibliographic data only |
| T. Gotō, *Relativistic Quantum Mechanics of One-Dimensional Mechanical Continuum and Subsidiary Condition of Dual Resonance Model*, [Prog. Theor. Phys. 46, 1560 (1971)](https://doi.org/10.1143/PTP.46.1560); P. Goddard, J. Goldstone, C. Rebbi, C. B. Thorn, *Quantum dynamics of a massless relativistic string*, [Nucl. Phys. B 56, 109 (1973)](https://doi.org/10.1016/0550-3213%2873%2990223-X) | `ClassicalFieldTheory/RelativisticStrings/`, `QuantumFieldTheory/StringSpectrum/Massless.lean` | bibliographic data only |
| C. Lovelace, *Pomeron form factors and dual Regge cuts*, [Phys. Lett. B 34, 500 (1971)](https://doi.org/10.1016/0370-2693%2871%2990665-4) | The critical dimension: `QuantumFieldTheory/StringSpectrum/{CriticalDimension,Ghost}.lean` | bibliographic data only |
| K. Kikkawa, M. Yamasaki, *Casimir effects in superstring theories*, [Phys. Lett. B 149, 357 (1984)](https://doi.org/10.1016/0370-2693%2884%2990423-4) | `QuantumFieldTheory/StringSpectrum/Duality.lean` | bibliographic data only |
| E. Witten, *Dynamical breaking of supersymmetry*, [Nucl. Phys. B 188, 513 (1981)](https://doi.org/10.1016/0550-3213%2881%2990006-7); E. Witten, *Constraints on supersymmetry breaking*, [Nucl. Phys. B 202, 253 (1982)](https://doi.org/10.1016/0550-3213%2882%2990071-2) | `QuantumMechanics/Supersymmetry/{Algebra,Line}.lean` | bibliographic data only |
| F. Cooper, A. Khare, U. Sukhatme, *Supersymmetry and quantum mechanics*, [Phys. Rep. 251, 267 (1995)](https://doi.org/10.1016/0370-1573%2894%2900080-M) | `QuantumMechanics/Supersymmetry/ShapeInvariance.lean` | bibliographic data only |

### Particles from external fields

| Source | Used for | Read |
|---|---|---|
| L. Parker, *Quantized Fields and Particle Creation in Expanding Universes. I*, [Phys. Rev. 183, 1057 (1969)](https://doi.org/10.1103/PhysRev.183.1057) | Modes whose frequency changes: `QuantumFieldTheory/ParticleCreation/{Modes,SuddenChange,FrequencyChange,FermionMode}.lean` | bibliographic data only |
| F. Sauter, *Über das Verhalten eines Elektrons im homogenen elektrischen Feld nach der relativistischen Theorie Diracs*, [Z. Phys. 69, 742 (1931)](https://doi.org/10.1007/BF01339461); J. Schwinger, *On Gauge Invariance and Vacuum Polarization*, [Phys. Rev. 82, 664 (1951)](https://doi.org/10.1103/PhysRev.82.664) | Pairs in a constant field: `QuantumFieldTheory/ParticleCreation/{ElectricCrossing,ElectricField,PairRate,ScalarPairs}.lean` | bibliographic data only |
| O. Klein, *Die Reflexion von Elektronen an einem Potentialsprung nach der relativistischen Dynamik von Dirac*, [Z. Phys. 53, 157 (1929)](https://doi.org/10.1007/BF01339716) | The potential step: `QuantumFieldTheory/ParticleCreation/{KleinStep,KleinScalar}.lean` | bibliographic data only |
| M. I. Katsnelson, K. S. Novoselov, A. K. Geim, *Chiral tunnelling and the Klein paradox in graphene*, [Nat. Phys. 2, 620 (2006)](https://doi.org/10.1038/nphys384); V. V. Cheianov, V. I. Fal'ko, *Selective transmission of Dirac electrons and ballistic magnetoresistance of n-p junctions in graphene*, [Phys. Rev. B 74, 041403 (2006)](https://doi.org/10.1103/PhysRevB.74.041403); D. Allor, T. D. Cohen, D. A. McGady, *Schwinger mechanism and graphene*, [Phys. Rev. D 78, 096009 (2008)](https://doi.org/10.1103/PhysRevD.78.096009) | Massless electrons in the plane: `QuantumFieldTheory/ParticleCreation/{KleinGraphene,GrapheneField}.lean` | bibliographic data only |
| S. A. Fulling, P. C. W. Davies, *Radiation from a moving mirror in two dimensional space-time: conformal anomaly*, [Proc. R. Soc. Lond. A 348, 393 (1976)](https://doi.org/10.1098/rspa.1976.0045); P. C. W. Davies, S. A. Fulling, *Radiation from moving mirrors and from black holes*, [Proc. R. Soc. Lond. A 356, 237 (1977)](https://doi.org/10.1098/rspa.1977.0130) | Moving mirrors: `QuantumFieldTheory/ParticleCreation/{MovingMirror,MirrorSpectrum}.lean` | bibliographic data only |
| S. W. Hawking, *Black hole explosions?*, [Nature 248, 30 (1974)](https://doi.org/10.1038/248030a0) | The light of a falling body: `Relativity/BlackHoles/Thermodynamics/HawkingRadiation.lean` | bibliographic data only |
| W. Heisenberg, H. Euler, *Folgerungen aus der Diracschen Theorie des Positrons*, [Z. Phys. 98, 714 (1936)](https://doi.org/10.1007/BF01343663); E. Brezin, C. Itzykson, *Pair Production in Vacuum by an Alternating Field*, [Phys. Rev. D 2, 1191 (1970)](https://doi.org/10.1103/PhysRevD.2.1191) | Named as not covered | bibliographic data only |

### Gravitational waves

| Source | Used for | Read |
|---|---|---|
| H. W. Brinkmann, *Einstein spaces which are mapped conformally on each other*, [Math. Ann. 94, 119 (1925)](https://doi.org/10.1007/bf01208647) | Exact plane-fronted waves: `Relativity/GravitationalWaves/ExactWaves.lean` | bibliographic data only |
| A. Einstein, *Über Gravitationswellen*, Sitzungsber. K. Preuss. Akad. Wiss. (1918), 154 | `Relativity/GravitationalWaves/Emission/{Source,FarField,Quadrupole}.lean` | bibliographic data only |
| R. A. Isaacson, *Gravitational Radiation in the Limit of High Frequency*, [Phys. Rev. 166, 1263 (1968)](https://doi.org/10.1103/PhysRev.166.1263) and [166, 1272 (1968)](https://doi.org/10.1103/PhysRev.166.1272) | The energy of the waves as an input: `Relativity/GravitationalWaves/Emission/{Quadrupole,PlaneWaveEnergy}.lean` | bibliographic data only |
| H. Bondi, F. A. E. Pirani, I. Robinson, *Gravitational waves in general relativity III. Exact plane waves*, [Proc. R. Soc. Lond. A 251, 519 (1959)](https://doi.org/10.1098/rspa.1959.0124) | `Relativity/GravitationalWaves/Emission/PlaneWaveEnergy.lean` | bibliographic data only |
| P. C. Peters, J. Mathews, *Gravitational Radiation from Point Masses in a Keplerian Orbit*, [Phys. Rev. 131, 435 (1963)](https://doi.org/10.1103/PhysRev.131.435); P. C. Peters, *Gravitational Radiation and the Motion of Two Point Masses*, [Phys. Rev. 136, B1224 (1964)](https://doi.org/10.1103/PhysRev.136.B1224) | `Relativity/GravitationalWaves/Binaries/` | bibliographic data only |
| R. A. Hulse, J. H. Taylor, *Discovery of a pulsar in a binary system*, [Astrophys. J. 195, L51 (1975)](https://doi.org/10.1086/181708); J. M. Weisberg, Y. Huang, *Relativistic Measurements from Timing the Binary Pulsar PSR B1913+16*, [Astrophys. J. 829, 55 (2016)](https://doi.org/10.3847/0004-637X/829/1/55) | Masses, period and eccentricity of the pulsar, and the observed change of the period: `Relativity/GravitationalWaves/Binaries/BinaryPulsar.lean` | bibliographic data only |
| B. P. Abbott et al., *Observation of Gravitational Waves from a Binary Black Hole Merger*, [Phys. Rev. Lett. 116, 061102 (2016)](https://doi.org/10.1103/PhysRevLett.116.061102) | Masses, distance and frequency of the example: `Relativity/GravitationalWaves/Binaries/{Circular,Inspiral}.lean` | bibliographic data only |

### Tests of general relativity and gravitational lenses

| Source | Used for | Read |
|---|---|---|
| A. Einstein, *Die Grundlage der allgemeinen Relativitätstheorie*, [Ann. Phys. 354, 769 (1916)](https://doi.org/10.1002/andp.19163540702) | Deflection and perihelion: `Relativity/ClassicalTests/LightDeflection.lean`, `Perihelion.lean` | bibliographic data only |
| F. W. Dyson, A. S. Eddington, C. Davidson, *A determination of the deflection of light by the sun's gravitational field*, [Phil. Trans. R. Soc. A 220, 291 (1920)](https://doi.org/10.1098/rsta.1920.0009) | `Relativity/ClassicalTests/LightDeflection.lean` | bibliographic data only |
| C. Darwin, *The gravity field of a particle*, [Proc. R. Soc. Lond. A 249, 180 (1959)](https://doi.org/10.1098/rspa.1959.0015) | Light near the photon sphere: `Relativity/ClassicalTests/DeflectionAngle.lean`, `LightRay.lean` | bibliographic data only |
| J. L. Synge, *The Escape of Photons from Gravitationally Intense Stars*, [Mon. Not. R. Astron. Soc. 131, 463 (1966)](https://doi.org/10.1093/mnras/131.3.463) | `Relativity/ClassicalTests/Shadow.lean` | bibliographic data only |
| G. M. Clemence, *The Relativity Effect in Planetary Motions*, [Rev. Mod. Phys. 19, 361 (1947)](https://doi.org/10.1103/RevModPhys.19.361) | The advance of Mercury: `Relativity/ClassicalTests/Perihelion.lean` | bibliographic data only |
| I. I. Shapiro, *Fourth Test of General Relativity*, [Phys. Rev. Lett. 13, 789 (1964)](https://doi.org/10.1103/PhysRevLett.13.789) | `Relativity/ClassicalTests/RadarDelay.lean` | bibliographic data only |
| W. de Sitter, *On Einstein's Theory of Gravitation and its Astronomical Consequences. Second Paper*, [Mon. Not. R. Astron. Soc. 77, 155 (1916)](https://doi.org/10.1093/mnras/77.2.155); C. W. F. Everitt et al., *Gravity Probe B: Final Results of a Space Experiment to Test General Relativity*, [Phys. Rev. Lett. 106, 221101 (2011)](https://doi.org/10.1103/PhysRevLett.106.221101) | `Relativity/ClassicalTests/Gyroscope.lean` | bibliographic data only |
| C. M. Will, *The Confrontation between General Relativity and Experiment*, [Living Rev. Relativ. 17, 4 (2014)](https://doi.org/10.12942/lrr-2014-4) | Overview of the measurements | bibliographic data only |
| A. Einstein, *Lens-Like Action of a Star by the Deviation of Light in the Gravitational Field*, [Science 84, 506 (1936)](https://doi.org/10.1126/science.84.2188.506); B. Paczyński, *Gravitational microlensing by the galactic halo*, [Astrophys. J. 304, 1 (1986)](https://doi.org/10.1086/164140) | `Astrophysics/GravitationalLensing/PointLens.lean` | bibliographic data only |
| S. Refsdal, *The Gravitational Lens Effect*, [Mon. Not. R. Astron. Soc. 128, 295 (1964)](https://doi.org/10.1093/mnras/128.4.295); *On the Possibility of Determining Hubble's Parameter and the Masses of Galaxies from the Gravitational Lens Effect*, [128, 307 (1964)](https://doi.org/10.1093/mnras/128.4.307) | The arrival times: `Astrophysics/GravitationalLensing/Fermat.lean` | bibliographic data only |
| P. Schneider, J. Ehlers, E. E. Falco, *Gravitational Lenses* (1992), [doi:10.1007/978-3-662-03758-4](https://doi.org/10.1007/978-3-662-03758-4) | `Astrophysics/GravitationalLensing/` | bibliographic data only |
| E. J. Post, *Sagnac Effect*, [Rev. Mod. Phys. 39, 475 (1967)](https://doi.org/10.1103/RevModPhys.39.475) | `Relativity/Special/Sagnac.lean` | bibliographic data only |

### Black holes

| Source | Used for | Read |
|---|---|---|
| H. Reissner, *Über die Eigengravitation des elektrischen Feldes nach der Einsteinschen Theorie*, [Ann. Phys. 355, 106 (1916)](https://doi.org/10.1002/andp.19163550905) | The charged black hole: `Relativity/BlackHoles/Charged/` | bibliographic data only |
| D. Finkelstein, *Past-Future Asymmetry of the Gravitational Field of a Point Particle*, [Phys. Rev. 110, 965 (1958)](https://doi.org/10.1103/PhysRev.110.965) | Coordinates that are regular at the horizon: `Relativity/BlackHoles/Horizons/` | bibliographic data only |
| J. M. Bardeen, B. Carter, S. W. Hawking, *The four laws of black hole mechanics*, [Commun. Math. Phys. 31, 161 (1973)](https://doi.org/10.1007/BF01645742) | Surface gravity and the first law: `Relativity/BlackHoles/Thermodynamics/` | bibliographic data only |
| L. Smarr, *Mass Formula for Kerr Black Holes*, [Phys. Rev. Lett. 30, 71 (1973)](https://doi.org/10.1103/PhysRevLett.30.71) | The formula for the mass: `Relativity/BlackHoles/{Thermodynamics,Rotating}/Mechanics.lean` | bibliographic data only |
| S. W. Hawking, *Gravitational Radiation from Colliding Black Holes*, [Phys. Rev. Lett. 26, 1344 (1971)](https://doi.org/10.1103/PhysRevLett.26.1344) | The bound of the radiated energy; the area theorem is a hypothesis | bibliographic data only |
| J. D. Bekenstein, *Black Holes and Entropy*, [Phys. Rev. D 7, 2333 (1973)](https://doi.org/10.1103/PhysRevD.7.2333) | The entropy | bibliographic data only |
| S. W. Hawking, *Particle creation by black holes*, [Commun. Math. Phys. 43, 199 (1975)](https://doi.org/10.1007/BF02345020) | The temperature, an input here, and the evaporation | bibliographic data only |
| P. C. W. Davies, *The thermodynamic theory of black holes*, [Proc. R. Soc. Lond. A 353, 499 (1977)](https://doi.org/10.1098/rspa.1977.0047) | The heat capacity at fixed charge | bibliographic data only |
| G. W. Gibbons, S. W. Hawking, *Action integrals and partition functions in quantum gravity*, [Phys. Rev. D 15, 2752 (1977)](https://doi.org/10.1103/PhysRevD.15.2752) | The period of imaginary time | bibliographic data only |
| W. G. Unruh, *Notes on black-hole evaporation*, [Phys. Rev. D 14, 870 (1976)](https://doi.org/10.1103/PhysRevD.14.870) | The accelerated detector | bibliographic data only |
| R. P. Kerr, *Gravitational Field of a Spinning Mass as an Example of Algebraically Special Metrics*, [Phys. Rev. Lett. 11, 237 (1963)](https://doi.org/10.1103/PhysRevLett.11.237); R. H. Boyer, R. W. Lindquist, *Maximal Analytic Extension of the Kerr Metric*, [J. Math. Phys. 8, 265 (1967)](https://doi.org/10.1063/1.1705193) | The rotating black hole: `Relativity/BlackHoles/Rotating/` | bibliographic data only |
| B. Carter, *Global Structure of the Kerr Family of Gravitational Fields*, [Phys. Rev. 174, 1559 (1968)](https://doi.org/10.1103/PhysRev.174.1559) | `Relativity/BlackHoles/Rotating/{CarterConstant,ScalarWaves}.lean` | bibliographic data only |
| J. M. Bardeen, W. H. Press, S. A. Teukolsky, *Rotating Black Holes: Locally Nonrotating Frames, Energy Extraction, and Scalar Synchrotron Radiation*, [Astrophys. J. 178, 347 (1972)](https://doi.org/10.1086/151796) | `Relativity/BlackHoles/Rotating/{Dragging,CircularOrbits,LastStableOrbit,Superradiance}.lean` | bibliographic data only |
| R. Penrose, R. M. Floyd, *Extraction of Rotational Energy from a Black Hole*, [Nature Phys. Sci. 229, 177 (1971)](https://doi.org/10.1038/physci229177a0); D. Christodoulou, *Reversible and Irreversible Transformations in Black-Hole Physics*, [Phys. Rev. Lett. 25, 1596 (1970)](https://doi.org/10.1103/PhysRevLett.25.1596) | `Relativity/BlackHoles/Rotating/{Penrose,Mechanics}.lean` | bibliographic data only |

### Stars

| Source | Used for | Read |
|---|---|---|
| S. Chandrasekhar, *The maximum mass of ideal white dwarfs*, [Astrophys. J. 74, 81 (1931)](https://doi.org/10.1086/143324) | The maximum mass; an elementary bound with a larger constant is proved in `Astrophysics/StellarStructure/` | bibliographic data only |
| E. H. Lieb, H.-T. Yau, *The Chandrasekhar theory of stellar collapse as the limit of quantum mechanics*, [Commun. Math. Phys. 112, 147 (1987)](https://doi.org/10.1007/BF01217684) | The same from quantum mechanics of many particles, not proved here | bibliographic data only |
| J. H. Lane, *On the theoretical temperature of the Sun*, [Am. J. Sci. s2-50, 57 (1870)](https://doi.org/10.2475/ajs.s2-50.148.57) | The equation of polytropes | bibliographic data only |
| R. C. Tolman, *Static solutions of Einstein's field equations for spheres of fluid*, [Phys. Rev. 55, 364 (1939)](https://doi.org/10.1103/PhysRev.55.364) | The field equations of a static star: `Astrophysics/RelativisticStars/` | bibliographic data only |
| J. R. Oppenheimer, G. M. Volkoff, *On massive neutron cores*, [Phys. Rev. 55, 374 (1939)](https://doi.org/10.1103/PhysRev.55.374) | The equation of relativistic hydrostatic equilibrium | bibliographic data only |
| H. A. Buchdahl, *General relativistic fluid spheres*, [Phys. Rev. 116, 1027 (1959)](https://doi.org/10.1103/PhysRev.116.1027) | The bound `2GM/(c²R) < 8/9` | bibliographic data only |
| K. Schwarzschild, *Über das Gravitationsfeld einer Kugel aus inkompressibler Flüssigkeit nach der Einsteinschen Theorie*, Sitzungsber. Preuss. Akad. Wiss. (1916), 424 | The interior solution | bibliographic data only |

### Light in atmospheres and stars

| Source | Used for | Read |
|---|---|---|
| A. Schuster, *Radiation Through a Foggy Atmosphere*, [Astrophys. J. 21, 1 (1905)](https://doi.org/10.1086/141186); K. Schwarzschild, *Über das Gleichgewicht der Sonnenatmosphäre*, Nachr. Ges. Wiss. Göttingen, Math.-Phys. Kl., 41 (1906) | The equation of transfer, two streams, convection: `Astrophysics/RadiativeTransfer/` | bibliographic data only |
| E. A. Milne, *Radiative Equilibrium in the Outer Layers of a Star*, [Mon. Not. R. Astron. Soc. 81, 361 (1921)](https://doi.org/10.1093/mnras/81.5.361); E. Hopf, *Remarks on the Schwarzschild-Milne Model of the Outer Layers of a Star*, [Mon. Not. R. Astron. Soc. 90, 287 (1930)](https://doi.org/10.1093/mnras/90.3.287) | Milne's problem | bibliographic data only |
| G. B. Rybicki, *Integrals of the transfer equation. I. Quadratic integrals for monochromatic, isotropic scattering*, [Astrophys. J. 213, 165 (1977)](https://doi.org/10.1086/155141) | The quadratic integral behind the `√ε` law and the temperature of the surface | bibliographic data only |
| A. S. Eddington, *On the Radiative Equilibrium of the Stars*, [Mon. Not. R. Astron. Soc. 77, 16 (1916)](https://doi.org/10.1093/mnras/77.1.16); *On the Relation between the Masses and Luminosities of the Stars*, [Mon. Not. R. Astron. Soc. 84, 308 (1924)](https://doi.org/10.1093/mnras/84.5.308); S. Rosseland, *Note on the Absorption of Radiation within a Star*, [Mon. Not. R. Astron. Soc. 84, 525 (1924)](https://doi.org/10.1093/mnras/84.7.525) | Eddington's approximation, his limit and the standard model: `Astrophysics/StellarStructure/EddingtonModel.lean` | bibliographic data only |
| M. I. Budyko, *The effect of solar radiation variations on the climate of the Earth*, [Tellus 21, 611 (1969)](https://doi.org/10.3402/tellusa.v21i5.10109) | Ice and climate | bibliographic data only |

### Early universe and growth of structure

| Source | Used for | Read |
|---|---|---|
| A. H. Guth, *Inflationary universe: A possible solution to the horizon and flatness problems*, [Phys. Rev. D 23, 347 (1981)](https://doi.org/10.1103/PhysRevD.23.347) | The horizon and the flatness problem: `Relativity/Cosmology/` | bibliographic data only |
| A. D. Linde, *A new inflationary universe scenario: A possible solution of the horizon, flatness, homogeneity, isotropy and primordial monopole problems*, [Phys. Lett. B 108, 389 (1982)](https://doi.org/10.1016/0370-2693(82)91219-9) | Inflation driven by a scalar field | bibliographic data only |
| A. Albrecht, P. J. Steinhardt, *Cosmology for Grand Unified Theories with Radiatively Induced Symmetry Breaking*, [Phys. Rev. Lett. 48, 1220 (1982)](https://doi.org/10.1103/PhysRevLett.48.1220) | The same | bibliographic data only |
| F. Lucchin, S. Matarrese, *Power-law inflation*, [Phys. Rev. D 32, 1316 (1985)](https://doi.org/10.1103/PhysRevD.32.1316) | The exact solution with an exponential potential | bibliographic data only |
| D. S. Salopek, J. R. Bond, *Nonlinear evolution of long-wavelength metric fluctuations in inflationary models*, [Phys. Rev. D 42, 3936 (1990)](https://doi.org/10.1103/PhysRevD.42.3936) | The Hubble rate as a function of the field, the attractor | bibliographic data only |
| R. M. Wald, *Asymptotic behavior of homogeneous cosmological models in the presence of a positive cosmological constant*, [Phys. Rev. D 28, 2118 (1983)](https://doi.org/10.1103/PhysRevD.28.2118) | The no-hair theorem, here only for isotropic universes | bibliographic data only |
| R. A. Alpher, J. W. Follin, R. C. Herman, *Physical Conditions in the Initial Stages of the Expanding Universe*, [Phys. Rev. 92, 1347 (1953)](https://doi.org/10.1103/PhysRev.92.1347) | The temperature of the neutrinos | bibliographic data only |
| W. H. McCrea, E. A. Milne, *Newtonian universes and the curvature of space*, [Q. J. Math. os-5, 73 (1934)](https://doi.org/10.1093/qmath/os-5.1.73) | Newtonian cosmology: `Astrophysics/StructureFormation/` | bibliographic data only |
| J. H. Jeans, *The stability of a spherical nebula*, [Phil. Trans. R. Soc. Lond. A 199, 1 (1902)](https://doi.org/10.1098/rsta.1902.0012) | The instability of a medium in its own gravity | bibliographic data only |
| J. E. Gunn, J. R. Gott, *On the Infall of Matter Into Clusters of Galaxies and Some Effects on Their Evolution*, [Astrophys. J. 176, 1 (1972)](https://doi.org/10.1086/151605) | Spherical collapse | bibliographic data only |
| P. Meszaros, *The behaviour of point masses in an expanding cosmological substratum*, [Astron. Astrophys. 37, 225 (1974)](https://ui.adsabs.harvard.edu/abs/1974A%26A....37..225M/abstract) | Growth of perturbations before matter dominates | abstract only |

### Quantum fluctuations in an expanding universe

| Source | Used for | Read |
|---|---|---|
| E. Lifshitz, *On the gravitational stability of the expanding universe*, J. Phys. (USSR) 10, 116 (1946) | Gravitational waves in an expanding universe: `Relativity/Cosmology/Fluctuations/` | bibliographic data only |
| L. Parker, *Particle Creation in Expanding Universes*, [Phys. Rev. Lett. 21, 562 (1968)](https://doi.org/10.1103/PhysRevLett.21.562); *Quantized Fields and Particle Creation in Expanding Universes. I*, [Phys. Rev. 183, 1057 (1969)](https://doi.org/10.1103/PhysRev.183.1057) | Modes with a frequency that depends on time, creation of particles, conformal coupling | bibliographic data only |
| T. S. Bunch, P. C. W. Davies, *Quantum field theory in de Sitter space: renormalization by point-splitting*, [Proc. R. Soc. Lond. A 360, 117 (1978)](https://doi.org/10.1098/rspa.1978.0060) | The vacuum of de Sitter spacetime | bibliographic data only |
| A. Vilenkin, L. H. Ford, *Gravitational effects upon cosmological phase transitions*, [Phys. Rev. D 26, 1231 (1982)](https://doi.org/10.1103/PhysRevD.26.1231); A. D. Linde, *Scalar field fluctuations in the expanding universe and the new inflationary universe scenario*, [Phys. Lett. B 116, 335 (1982)](https://doi.org/10.1016/0370-2693%2882%2990293-3); A. A. Starobinsky, *Dynamics of phase transition in the new inflationary universe scenario and generation of perturbations*, [Phys. Lett. B 117, 175 (1982)](https://doi.org/10.1016/0370-2693%2882%2990541-X) | Growth of the fluctuations, the stochastic approximation | bibliographic data only |
| V. A. Rubakov, M. V. Sazhin, A. V. Veryaskin, *Graviton creation in the inflationary universe and the grand unification scale*, [Phys. Lett. B 115, 189 (1982)](https://doi.org/10.1016/0370-2693%2882%2990641-4) | Gravitational waves from inflation | bibliographic data only |
| L. F. Abbott, M. B. Wise, *Constraints on generalized inflationary cosmologies*, [Nucl. Phys. B 244, 541 (1984)](https://doi.org/10.1016/0550-3213%2884%2990329-8); F. Lucchin, S. Matarrese, *Power-law inflation*, [Phys. Rev. D 32, 1316 (1985)](https://doi.org/10.1103/PhysRevD.32.1316) | Tilt of the spectrum, frozen waves | bibliographic data only |
| D. Polarski, A. A. Starobinsky, *Semiclassicality and decoherence of cosmological perturbations*, [Class. Quantum Grav. 13, 377 (1996)](https://doi.org/10.1088/0264-9381/13/3/006) | How the fluctuations become classical | bibliographic data only |

### Density and curvature perturbations of the universe

| Source | Used for | Read |
|---|---|---|
| J. M. Bardeen, *Gauge-invariant cosmological perturbations*, [Phys. Rev. D 22, 1882 (1980)](https://doi.org/10.1103/PhysRevD.22.1882); H. Kodama, M. Sasaki, *Cosmological Perturbation Theory*, [Prog. Theor. Phys. Suppl. 78, 1 (1984)](https://doi.org/10.1143/PTPS.78.1); V. F. Mukhanov, H. A. Feldman, R. H. Brandenberger, *Theory of cosmological perturbations*, [Phys. Rep. 215, 203 (1992)](https://doi.org/10.1016/0370-1573%2892%2990044-Z) | The equations of the perturbations: `Relativity/Cosmology/Perturbations/` | bibliographic data only |
| A. H. Guth, S.-Y. Pi, *Fluctuations in the New Inflationary Universe*, [Phys. Rev. Lett. 49, 1110 (1982)](https://doi.org/10.1103/PhysRevLett.49.1110); J. M. Bardeen, P. J. Steinhardt, M. S. Turner, *Spontaneous creation of almost scale-free density perturbations in an inflationary universe*, [Phys. Rev. D 28, 679 (1983)](https://doi.org/10.1103/PhysRevD.28.679); M. Sasaki, *Large Scale Quantum Fluctuations in the Inflationary Universe*, [Prog. Theor. Phys. 76, 1036 (1986)](https://doi.org/10.1143/PTP.76.1036) | The curvature perturbation and its origin | bibliographic data only |
| R. K. Sachs, A. M. Wolfe, *Perturbations of a Cosmological Model and Angular Variations of the Microwave Background*, [Astrophys. J. 147, 73 (1967)](https://doi.org/10.1086/148982) | `δT/T = Φ/3` | bibliographic data only |
| Planck Collaboration, *Planck 2018 results. X. Constraints on inflation*, [Astron. Astrophys. 641, A10 (2020)](https://doi.org/10.1051/0004-6361/201833887); BICEP/Keck Collaboration, *Improved Constraints on Primordial Gravitational Waves using Planck, WMAP, and BICEP/Keck Observations through the 2018 Observing Season*, [Phys. Rev. Lett. 127, 151301 (2021)](https://doi.org/10.1103/PhysRevLett.127.151301) | The measured tilt and the bound on gravitational waves, hypotheses of `powerLaw_excluded` | bibliographic data only |
| E. Kasner, *Geometrical theorems on Einstein's cosmological equations*, [Am. J. Math. 43, 217 (1921)](https://doi.org/10.2307/2370192); R. M. Wald, *Asymptotic behavior of homogeneous cosmological models in the presence of a positive cosmological constant*, [Phys. Rev. D 28, 2118 (1983)](https://doi.org/10.1103/PhysRevD.28.2118) | Bianchi's type I | bibliographic data only |

### The hot universe

| Source | Used for | Read |
|---|---|---|
| M. N. Saha, *Ionization in the solar chromosphere*, [Philos. Mag. 40, 472 (1920)](https://doi.org/10.1080/14786441008636148) | Ionization in equilibrium: `StatisticalMechanics/ChemicalEquilibrium/` | bibliographic data only |
| R. A. Alpher, H. Bethe, G. Gamow, *The Origin of Chemical Elements*, [Phys. Rev. 73, 803 (1948)](https://doi.org/10.1103/PhysRev.73.803) | The hot early universe: `Relativity/Cosmology/HotUniverse/` | bibliographic data only |
| C. Hayashi, *Proton-Neutron Concentration Ratio in the Expanding Universe at the Stages preceding the Formation of the Elements*, [Prog. Theor. Phys. 5, 224 (1950)](https://doi.org/10.1143/ptp/5.2.224) | Neutrons and protons in equilibrium at first | bibliographic data only |
| J. Bernstein, L. S. Brown, G. Feinberg, *Cosmological helium production simplified*, [Rev. Mod. Phys. 61, 25 (1989)](https://doi.org/10.1103/RevModPhys.61.25) | The rate of the weak reactions and the closed form of the neutron fraction | bibliographic data only |
| P. J. E. Peebles, *Recombination of the Primeval Plasma*, [Astrophys. J. 153, 1 (1968)](https://doi.org/10.1086/149628) | The limits of the equilibrium | bibliographic data only |
| B. W. Lee, S. Weinberg, *Cosmological Lower Bound on Heavy-Neutrino Masses*, [Phys. Rev. Lett. 39, 165 (1977)](https://doi.org/10.1103/PhysRevLett.39.165) | The abundance of relic particles | bibliographic data only |
| G. Steigman, D. N. Schramm, J. E. Gunn, *Cosmological limits to the number of massive leptons*, [Phys. Lett. B 66, 202 (1977)](https://doi.org/10.1016/0370-2693%2877%2990176-9) | More light particles, more neutrons | bibliographic data only |
| A. D. Sakharov, *Violation of CP invariance, C asymmetry, and baryon asymmetry of the universe* (1967), reprinted in [Sov. Phys. Usp. 34, 392 (1991)](https://doi.org/10.1070/PU1991v034n05ABEH002497) | The three conditions | bibliographic data only |
| D. J. Fixsen, *The Temperature of the Cosmic Microwave Background*, [Astrophys. J. 707, 916 (2009)](https://doi.org/10.1088/0004-637X/707/2/916) | The measured temperature | bibliographic data only |

### Integrable systems

| Source | Used for | Read |
|---|---|---|
| D. J. Korteweg, G. de Vries, *On the change of form of long waves advancing in a rectangular canal, and on a new type of long stationary waves*, [Philos. Mag. 39, 422 (1895)](https://doi.org/10.1080/14786449508620739) | The equation and its solitary waves: `ClassicalFieldTheory/KortewegDeVries/` | bibliographic data only |
| N. J. Zabusky, M. D. Kruskal, *Interaction of "Solitons" in a Collisionless Plasma and the Recurrence of Initial States*, [Phys. Rev. Lett. 15, 240 (1965)](https://doi.org/10.1103/PhysRevLett.15.240); R. Hirota, *Exact Solution of the Korteweg–de Vries Equation for Multiple Collisions of Solitons*, [Phys. Rev. Lett. 27, 1192 (1971)](https://doi.org/10.1103/PhysRevLett.27.1192) | Collision of two solitons | bibliographic data only |
| C. S. Gardner, J. M. Greene, M. D. Kruskal, R. M. Miura, *Method for Solving the Korteweg-deVries Equation*, [Phys. Rev. Lett. 19, 1095 (1967)](https://doi.org/10.1103/PhysRevLett.19.1095); P. D. Lax, *Integrals of nonlinear equations of evolution and solitary waves*, [Commun. Pure Appl. Math. 21, 467 (1968)](https://doi.org/10.1002/cpa.3160210503) | Lax pairs, constant energies of the bound states | bibliographic data only |
| R. M. Miura, *Korteweg-de Vries Equation and Generalizations. I*, [J. Math. Phys. 9, 1202 (1968)](https://doi.org/10.1063/1.1664700); R. M. Miura, C. S. Gardner, M. D. Kruskal, *Korteweg-de Vries Equation and Generalizations. II*, [J. Math. Phys. 9, 1204 (1968)](https://doi.org/10.1063/1.1664701) | Infinitely many conservation laws | bibliographic data only |
| M. Toda, *Vibration of a Chain with Nonlinear Interaction*, [J. Phys. Soc. Jpn. 22, 431 (1967)](https://doi.org/10.1143/JPSJ.22.431); M. Hénon, *Integrals of the Toda lattice*, [Phys. Rev. B 9, 1921 (1974)](https://doi.org/10.1103/PhysRevB.9.1921); H. Flaschka, *The Toda lattice. II. Existence of integrals*, [Phys. Rev. B 9, 1924 (1974)](https://doi.org/10.1103/PhysRevB.9.1924) | The Toda chain: `ClassicalMechanics/Integrable/` | bibliographic data only |
| J. Moser, *Finitely many mass points on the line under the influence of an exponential potential – an integrable system*, [Lecture Notes in Physics 38, 467 (1975)](https://doi.org/10.1007/3-540-07171-7_12) | Scattering in the Toda chain | bibliographic data only |
| F. Calogero, *Solution of the One-Dimensional N-Body Problems with Quadratic and/or Inversely Quadratic Pair Potentials*, [J. Math. Phys. 12, 419 (1971)](https://doi.org/10.1063/1.1665604); J. Moser, *Three integrable Hamiltonian systems connected with isospectral deformations*, [Adv. Math. 16, 197 (1975)](https://doi.org/10.1016/0001-8708%2875%2990151-6); M. A. Olshanetsky, A. M. Perelomov, *Explicit solution of the Calogero model in the classical case and geodesic flows on symmetric spaces of zero curvature*, [Lett. Nuovo Cimento 16, 333 (1976)](https://doi.org/10.1007/BF02750226) | The system of Calogero and Moser | bibliographic data only |

### Chaos and the origin of irreversibility

| Source | Used for | Read |
|---|---|---|
| G. D. Birkhoff, *Proof of the ergodic theorem*, [Proc. Natl. Acad. Sci. 17, 656 (1931)](https://doi.org/10.1073/pnas.17.2.656) | `Mathematics/PointwiseErgodic.lean`, `StatisticalMechanics/Irreversibility/` | bibliographic data only |
| J. v. Neumann, *Proof of the quasi-ergodic hypothesis*, [Proc. Natl. Acad. Sci. 18, 70 (1932)](https://doi.org/10.1073/pnas.18.1.70) | Averages over time | bibliographic data only |
| E. Zermelo, *Ueber einen Satz der Dynamik und die mechanische Wärmetheorie*, [Ann. Phys. 293, 485 (1896)](https://doi.org/10.1002/andp.18962930314) | The objection from recurrence | bibliographic data only |
| G. A. Gottwald, M. Oliver, *Boltzmann's dilemma: an introduction to statistical mechanics via the Kac ring*, [SIAM Rev. 51, 613 (2009)](https://doi.org/10.1137/070705799) | The ring of Kac | bibliographic data only |
| P. Gaspard, *Diffusion, effusion, and chaotic scattering: an exactly solvable Liouvillian dynamics*, [J. Stat. Phys. 68, 673 (1992)](https://doi.org/10.1007/BF01048873) | The chain of baker's maps | bibliographic data only |
| S. Tasaki, P. Gaspard, *Fick's law and fractality of nonequilibrium stationary states in a reversible multibaker map*, [J. Stat. Phys. 81, 935 (1995)](https://doi.org/10.1007/BF02179299) | The same | bibliographic data only |
| R. M. May, *Simple mathematical models with very complicated dynamics*, [Nature 261, 459 (1976)](https://doi.org/10.1038/261459a0) | The logistic map: `ClassicalMechanics/Chaos/` | bibliographic data only |
| M. J. Feigenbaum, *Quantitative universality for a class of nonlinear transformations*, [J. Stat. Phys. 19, 25 (1978)](https://doi.org/10.1007/BF01020332) | Further period doublings, which are not proved here | bibliographic data only |
| T.-Y. Li, J. A. Yorke, *Period three implies chaos*, [Am. Math. Mon. 82, 985 (1975)](https://doi.org/10.2307/2318254) | Not proved here | bibliographic data only |
| J. Banks, J. Brooks, G. Cairns, G. Davis, P. Stacey, *On Devaney's definition of chaos*, [Am. Math. Mon. 99, 332 (1992)](https://doi.org/10.2307/2324899) | Dense periodic points of the cat map | bibliographic data only |
| E. N. Lorenz, *Deterministic nonperiodic flow*, [J. Atmos. Sci. 20, 130 (1963)](https://doi.org/10.1175/1520-0469%281963%29020%3C0130:DNF%3E2.0.CO;2) | The equations of Lorenz | bibliographic data only |
| B. V. Chirikov, *A universal instability of many-dimensional oscillator systems*, [Phys. Rep. 52, 263 (1979)](https://doi.org/10.1016/0370-1573%2879%2990023-1) | The standard map | bibliographic data only |

### Systems far from equilibrium

| Source | Used for | Read |
|---|---|---|
| G. Gallavotti, E. G. D. Cohen, *Dynamical ensembles in nonequilibrium statistical mechanics*, [Phys. Rev. Lett. 74, 2694 (1995)](https://doi.org/10.1103/PhysRevLett.74.2694) | Symmetry of the fluctuations of currents: `StatisticalMechanics/CurrentFluctuations/` | bibliographic data only |
| J. L. Lebowitz, H. Spohn, *A Gallavotti–Cohen-type symmetry in the large deviation functional for stochastic dynamics*, [J. Stat. Phys. 95, 333 (1999)](https://doi.org/10.1023/A:1004589714161) | The same for jump processes | bibliographic data only |
| B. Derrida, M. R. Evans, V. Hakim, V. Pasquier, *Exact solution of a 1D asymmetric exclusion model using a matrix formulation*, [J. Phys. A 26, 1493 (1993)](https://doi.org/10.1088/0305-4470/26/7/011) | Stationary state of the asymmetric exclusion process: `StatisticalMechanics/ExclusionProcesses/` | bibliographic data only |
| G. Schütz, E. Domany, *Phase transitions in an exactly soluble one-dimensional exclusion process*, [J. Stat. Phys. 72, 277 (1993)](https://doi.org/10.1007/BF01048050) | Its phase diagram and density: `StatisticalMechanics/ExclusionProcesses/PhaseDiagram/` | bibliographic data only |
| J. Krug, *Boundary-induced phase transitions in driven diffusive systems*, [Phys. Rev. Lett. 67, 1882 (1991)](https://doi.org/10.1103/PhysRevLett.67.1882) | The principle of the extremal current | bibliographic data only |
| A. B. Kolomeisky, G. M. Schütz, E. B. Kolomeisky, J. P. Straley, *Phase diagram of one-dimensional driven lattice gases with open boundaries*, [J. Phys. A 31, 6911 (1998)](https://doi.org/10.1088/0305-4470/31/33/003) | Phases and the coexistence line | bibliographic data only |
| B. Derrida, *Non-equilibrium steady states: fluctuations and large deviations of the density and of the current*, [J. Stat. Mech. P07023 (2007)](https://doi.org/10.1088/1742-5468/2007/07/P07023) | The symmetric process between two reservoirs | bibliographic data only |
| C. Kipnis, C. Landim, *Scaling Limits of Interacting Particle Systems*, [Springer (1999)](https://doi.org/10.1007/978-3-662-03752-2) | The diffusion equation as a limit | bibliographic data only |
| H. A. Kramers, *Brownian motion in a field of force and the diffusion model of chemical reactions*, [Physica 7, 284 (1940)](https://doi.org/10.1016/S0031-8914(40)90098-2) | Escape over a barrier: `StatisticalMechanics/EscapeRates/`; motion in a force field: `BrownianMotion/ForceField/` | bibliographic data only |
| S. Arrhenius, *Über die Reaktionsgeschwindigkeit bei der Inversion von Rohrzucker durch Säuren*, [Z. Phys. Chem. 4, 226 (1889)](https://doi.org/10.1515/zpch-1889-0416) | Rates at low temperature | bibliographic data only |
| P. Hänggi, P. Talkner, M. Borkovec, *Reaction-rate theory: fifty years after Kramers*, [Rev. Mod. Phys. 62, 251 (1990)](https://doi.org/10.1103/RevModPhys.62.251) | Overview; the backward equation of the mean first passage time | bibliographic data only |
| D. Bakry, M. Émery, *Diffusions hypercontractives*, [Lecture Notes in Mathematics 1123, 177 (1985)](https://doi.org/10.1007/BFb0075847) | Convex potentials: `BrownianMotion/Relaxation/`; the proof there compares two particles with the same noise instead | bibliographic data only |

### Active matter and molecular motors

| Source | Used for | Read |
|---|---|---|
| S. Goldstein, *On diffusion by discontinuous movements, and on the telegraph equation*, [Q. J. Mech. Appl. Math. 4, 129 (1951)](https://doi.org/10.1093/qjmam/4.2.129) | The telegraph equation and the mean square displacement: `StatisticalMechanics/ActiveMatter/` | bibliographic data only |
| M. J. Schnitzer, *Theory of continuum random walks and application to chemotaxis*, [Phys. Rev. E 48, 2553 (1993)](https://doi.org/10.1103/PhysRevE.48.2553) | Particles accumulate where they are slow | bibliographic data only |
| J. Tailleur, M. E. Cates, *Statistical Mechanics of Interacting Run-and-Tumble Bacteria*, [Phys. Rev. Lett. 100, 218103 (2008)](https://doi.org/10.1103/PhysRevLett.100.218103); M. E. Cates, J. Tailleur, *Motility-Induced Phase Separation*, [Annu. Rev. Condens. Matter Phys. 6, 219 (2015)](https://doi.org/10.1146/annurev-conmatphys-031214-014710) | Stationary states, phase separation, active Brownian particles | bibliographic data only |
| A. Dhar, A. Kundu, S. N. Majumdar, S. Sabhapandit, G. Schehr, *Run-and-tumble particle in one-dimensional confining potentials: Steady-state, relaxation, and first-passage properties*, [Phys. Rev. E 99, 032132 (2019)](https://doi.org/10.1103/PhysRevE.99.032132) | The density in a harmonic trap | bibliographic data only |
| G. Szamel, *Self-propelled particle in an external potential: Existence of an effective temperature*, [Phys. Rev. E 90, 012111 (2014)](https://doi.org/10.1103/PhysRevE.90.012111) | A trap with noise that has a memory | bibliographic data only |
| J. Schnakenberg, *Network theory of microscopic and macroscopic behavior of master equation systems*, [Rev. Mod. Phys. 48, 571 (1976)](https://doi.org/10.1103/RevModPhys.48.571) | Currents and affinities on a ring | bibliographic data only |
| M. Büttiker, *Transport as a consequence of state-dependent diffusion*, [Z. Phys. B 68, 161 (1987)](https://doi.org/10.1007/BF01304221); M. O. Magnasco, *Forced thermal ratchets*, [Phys. Rev. Lett. 71, 1477 (1993)](https://doi.org/10.1103/PhysRevLett.71.1477) | Ratchets | bibliographic data only |
| G. P. Harmer, D. Abbott, *Losing strategies can win by Parrondo's paradox*, [Nature 402, 864 (1999)](https://doi.org/10.1038/47220) | The two games | bibliographic data only |
| M. E. Fisher, A. B. Kolomeisky, *The force exerted by a molecular motor*, [Proc. Natl. Acad. Sci. USA 96, 6597 (1999)](https://doi.org/10.1073/pnas.96.12.6597) | Velocity and stall force of a motor | bibliographic data only |
| E. M. Purcell, *Life at low Reynolds number*, [Am. J. Phys. 45, 3 (1977)](https://doi.org/10.1119/1.10903); A. Shapere, F. Wilczek, *Geometry of self-propulsion at low Reynolds number*, [J. Fluid Mech. 198, 557 (1989)](https://doi.org/10.1017/S002211208900025X) | Swimming without inertia | bibliographic data only |
| A. Najafi, R. Golestanian, *Simple swimmer at low Reynolds number: Three linked spheres*, [Phys. Rev. E 69, 062901 (2004)](https://doi.org/10.1103/PhysRevE.69.062901) | The swimmer of three spheres | bibliographic data only |
| R. Aditi Simha, S. Ramaswamy, *Hydrodynamic Fluctuations and Instabilities in Ordered Suspensions of Self-Propelled Particles*, [Phys. Rev. Lett. 89, 058101 (2002)](https://doi.org/10.1103/PhysRevLett.89.058101) | `StatisticalMechanics/Flocking/ActiveSuspension.lean` | bibliographic data only |
| E. F. Keller, L. A. Segel, *Initiation of slime mold aggregation viewed as an instability*, [J. Theor. Biol. 26, 399 (1970)](https://doi.org/10.1016/0022-5193%2870%2990092-5) | Aggregation; the second moment in the plane is a standard argument | bibliographic data only |

### Traffic, flocks and directed percolation

| Source | Used for | Read |
|---|---|---|
| K. Nagel, M. Schreckenberg, *A cellular automaton model for freeway traffic*, [J. Phys. I France 2, 2221 (1992)](https://doi.org/10.1051/jp1:1992277); V. Belitsky, P. A. Ferrari, *Invariant Measures and Convergence Properties for Cellular Automaton 184 and Related Processes*, [J. Stat. Phys. 118, 589 (2005)](https://doi.org/10.1007/s10955-004-8822-4) | `StatisticalMechanics/Traffic/Automaton.lean` | bibliographic data only |
| M. Schreckenberg, A. Schadschneider, K. Nagel, N. Ito, *Discrete stochastic models for traffic flow*, [Phys. Rev. E 51, 2939 (1995)](https://doi.org/10.1103/PhysRevE.51.2939); M. R. Evans, *Exact steady states of disordered hopping particle models with parallel and ordered sequential dynamics*, [J. Phys. A 30, 5669 (1997)](https://doi.org/10.1088/0305-4470/30/16/011) | `StatisticalMechanics/Traffic/{Randomness,InfiniteRoad}.lean` | bibliographic data only |
| M. J. Lighthill, G. B. Whitham, *On kinematic waves II. A theory of traffic flow on long crowded roads*, [Proc. R. Soc. Lond. A 229, 317 (1955)](https://doi.org/10.1098/rspa.1955.0089); P. I. Richards, *Shock Waves on the Highway*, [Oper. Res. 4, 42 (1956)](https://doi.org/10.1287/opre.4.1.42) | `StatisticalMechanics/Traffic/{KinematicWaves,RedLight}.lean` | bibliographic data only |
| M. Bando, K. Hasebe, A. Nakayama, A. Shibata, Y. Sugiyama, *Dynamical model of traffic congestion and numerical simulation*, [Phys. Rev. E 51, 1035 (1995)](https://doi.org/10.1103/PhysRevE.51.1035) | `StatisticalMechanics/Traffic/OptimalVelocity.lean` | bibliographic data only |
| J. E. Cohen, P. Horowitz, *Paradoxical behaviour of mechanical and electrical networks*, [Nature 352, 699 (1991)](https://doi.org/10.1038/352699a0) | `StatisticalMechanics/Traffic/Braess.lean` | bibliographic data only |
| F. Cucker, S. Smale, *Emergent Behavior in Flocks*, [IEEE Trans. Autom. Control 52, 852 (2007)](https://doi.org/10.1109/TAC.2007.895842); S.-Y. Ha, J.-G. Liu, *A simple proof of the Cucker-Smale flocking dynamics and mean-field limit*, [Commun. Math. Sci. 7, 297 (2009)](https://doi.org/10.4310/CMS.2009.v7.n2.a2) | `StatisticalMechanics/Flocking/{CuckerSmale,CuckerSmaleExistence,TwoBirds}.lean`; the mean-field limit is not proved | bibliographic data only |
| T. Vicsek, A. Czirók, E. Ben-Jacob, I. Cohen, O. Shochet, *Novel Type of Phase Transition in a System of Self-Driven Particles*, [Phys. Rev. Lett. 75, 1226 (1995)](https://doi.org/10.1103/PhysRevLett.75.1226) | The model with neighbours only is not treated; its mean-field version: `StatisticalMechanics/Flocking/VicsekMeanField.lean` | bibliographic data only |
| E. Domany, W. Kinzel, *Equivalence of Cellular Automata to Ising Models and Directed Percolation*, [Phys. Rev. Lett. 53, 311 (1984)](https://doi.org/10.1103/PhysRevLett.53.311); J. W. Essam, *Directed compact percolation: cluster size and hyperscaling*, [J. Phys. A 22, 4927 (1989)](https://doi.org/10.1088/0305-4470/22/22/020) | `StatisticalMechanics/DirectedPercolation/{Model,Compact}.lean` | bibliographic data only |
| R. Durrett, *Oriented Percolation in Two Dimensions*, [Ann. Probab. 12, 999 (1984)](https://doi.org/10.1214/aop/1176993140) | `StatisticalMechanics/DirectedPercolation/{Bonds,Transition}.lean`, `Mathematics/PlanarFill.lean` | bibliographic data only |
| H. Hinrichsen, *Non-equilibrium critical phenomena and phase transitions into absorbing states*, [Adv. Phys. 49, 815 (2000)](https://doi.org/10.1080/00018730050198152) | Overview of directed percolation | bibliographic data only |

### Neurons, neural networks and stochastic resonance

| Source | Used for | Read |
|---|---|---|
| J. J. Hopfield, *Neural networks and physical systems with emergent collective computational abilities*, [Proc. Natl. Acad. Sci. USA 79, 2554 (1982)](https://doi.org/10.1073/pnas.79.8.2554); W. A. Little, *The existence of persistent states in the brain*, [Math. Biosci. 19, 101 (1974)](https://doi.org/10.1016/0025-5564%2874%2990031-5); E. Goles, J. Olivos, *Periodic behaviour of generalized threshold functions*, [Discrete Math. 30, 187 (1980)](https://doi.org/10.1016/0012-365X%2880%2990121-1) | `StatisticalMechanics/NeuralNetworks/{Hopfield,Hebb}.lean` | bibliographic data only |
| R. J. McEliece, E. C. Posner, E. R. Rodemich, S. S. Venkatesh, *The capacity of the Hopfield associative memory*, [IEEE Trans. Inf. Theory 33, 461 (1987)](https://doi.org/10.1109/TIT.1987.1057328) | `StatisticalMechanics/NeuralNetworks/Capacity.lean` | bibliographic data only |
| D. J. Amit, H. Gutfreund, H. Sompolinsky, *Spin-glass models of neural networks*, [Phys. Rev. A 32, 1007 (1985)](https://doi.org/10.1103/PhysRevA.32.1007) | `StatisticalMechanics/NeuralNetworks/{Mixtures,Temperature}.lean` | bibliographic data only |
| D. H. Ackley, G. E. Hinton, T. J. Sejnowski, *A Learning Algorithm for Boltzmann Machines*, [Cogn. Sci. 9, 147 (1985)](https://doi.org/10.1207/s15516709cog0901_7) | `StatisticalMechanics/NeuralNetworks/{BoltzmannMachine,Restricted}.lean` | bibliographic data only |
| T. M. Cover, *Geometrical and Statistical Properties of Systems of Linear Inequalities with Applications in Pattern Recognition*, [IEEE Trans. Electron. Comput. EC-14, 326 (1965)](https://doi.org/10.1109/PGEC.1965.264137) | `StatisticalMechanics/NeuralNetworks/{Perceptron,Cover}.lean` | bibliographic data only |
| W. Rall, *Branching dendritic trees and motoneuron membrane resistivity*, [Exp. Neurol. 1, 491 (1959)](https://doi.org/10.1016/0014-4886%2859%2990046-9) | `StatisticalMechanics/ExcitableMedia/Cable.lean` | bibliographic data only |
| R. FitzHugh, *Impulses and Physiological States in Theoretical Models of Nerve Membrane*, [Biophys. J. 1, 445 (1961)](https://doi.org/10.1016/S0006-3495%2861%2986902-6); J. Nagumo, S. Arimoto, S. Yoshizawa, *An Active Pulse Transmission Line Simulating Nerve Axon*, [Proc. IRE 50, 2061 (1962)](https://doi.org/10.1109/JRPROC.1962.288235); H. P. McKean, *Nagumo's equation*, [Adv. Math. 4, 209 (1970)](https://doi.org/10.1016/0001-8708%2870%2990023-X) | `StatisticalMechanics/ExcitableMedia/{FitzHughNagumo,McKeanFront}.lean` | bibliographic data only |
| R. Benzi, G. Parisi, A. Sutera, A. Vulpiani, *Stochastic resonance in climatic change*, [Tellus 34, 10 (1982)](https://doi.org/10.3402/tellusa.v34i1.10782); B. McNamara, K. Wiesenfeld, *Theory of stochastic resonance*, [Phys. Rev. A 39, 4854 (1989)](https://doi.org/10.1103/PhysRevA.39.4854) | `StatisticalMechanics/StochasticResonance/` | bibliographic data only |

### Transport of ions, electron transfer and reactions limited by diffusion

| Source | Used for | Read |
|---|---|---|
| W. Nernst, *Die elektromotorische Wirksamkeit der Jonen*, [Z. Phys. Chem. 4U, 129 (1889)](https://doi.org/10.1515/zpch-1889-0412) | `SoftMatter/IonTransport/{NernstPlanck,Salt,LimitingCurrent}.lean` | bibliographic data only |
| D. E. Goldman, *Potential, impedance, and rectification in membranes*, [J. Gen. Physiol. 27, 37 (1943)](https://doi.org/10.1085/jgp.27.1.37); A. L. Hodgkin, B. Katz, *The effect of sodium ions on the electrical activity of the giant axon of the squid*, [J. Physiol. 108, 37 (1949)](https://doi.org/10.1113/jphysiol.1949.sp004310) | `SoftMatter/IonTransport/{ConstantField,RestingPotential}.lean` | bibliographic data only |
| H. H. Ussing, *The Distinction by Means of Tracers Between Active Transport and Diffusion*, [Acta Physiol. Scand. 19, 43 (1949)](https://doi.org/10.1111/j.1748-1716.1949.tb00633.x) | The ratio of the two one-way fluxes | bibliographic data only |
| F. G. Donnan, *Theorie der Membrangleichgewichte und Membranpotentiale bei Vorhandensein von nicht dialysierenden Elektrolyten*, [Z. Elektrochem. 17, 572 (1911)](https://doi.org/10.1002/bbpc.19110171405) | `SoftMatter/IonTransport/Donnan.lean` | bibliographic data only |
| L. Onsager, *Reciprocal Relations in Irreversible Processes. I.*, [Phys. Rev. 37, 405 (1931)](https://doi.org/10.1103/PhysRev.37.405) | The relation in `SoftMatter/IonTransport/ElectroOsmosis.lean` | bibliographic data only |
| R. A. Marcus, *On the Theory of Oxidation-Reduction Reactions Involving Electron Transfer. I*, [J. Chem. Phys. 24, 966 (1956)](https://doi.org/10.1063/1.1742723); R. A. Marcus, N. Sutin, *Electron transfers in chemistry and biology*, [Biochim. Biophys. Acta 811, 265 (1985)](https://doi.org/10.1016/0304-4173%2885%2990014-X) | `StatisticalMechanics/ElectronTransfer/{TwoStates,OscillatorBath,MarcusRate}.lean` | bibliographic data only |
| A. Warshel, *Dynamics of reactions in polar solvents. Semiclassical trajectory studies of electron-transfer and proton-transfer reactions*, [J. Phys. Chem. 86, 2218 (1982)](https://doi.org/10.1021/j100209a016); M. Tachiya, *Relation between the electron-transfer rate and the free energy change of reaction*, [J. Phys. Chem. 93, 7050 (1989)](https://doi.org/10.1021/j100357a005) | The gap as the coordinate of the reaction: `StatisticalMechanics/ElectronTransfer/TwoStates.lean` | bibliographic data only |
| J. R. Miller, L. T. Calcaterra, G. L. Closs, *Intramolecular long-distance electron transfer in radical anions. The effects of free energy and solvent on the reaction rates*, [J. Am. Chem. Soc. 106, 3047 (1984)](https://doi.org/10.1021/ja00322a058) | The inverted region in experiment | bibliographic data only |
| T. Erdey-Grúz, M. Volmer, *Zur Theorie der Wasserstoffüberspannung*, [Z. Phys. Chem. 150A, 203 (1930)](https://doi.org/10.1515/zpch-1930-15020); R. A. Marcus, *On the Theory of Electron-Transfer Reactions. VI. Unified Treatment for Homogeneous and Electrode Reactions*, [J. Chem. Phys. 43, 679 (1965)](https://doi.org/10.1063/1.1696792); C. E. D. Chidsey, *Free Energy and Temperature Dependence of Electron Transfer at the Metal-Electrolyte Interface*, [Science 251, 919 (1991)](https://doi.org/10.1126/science.251.4996.919) | `StatisticalMechanics/ElectronTransfer/Electrode.lean` | bibliographic data only |
| F. G. Cottrell, *Der Reststrom bei galvanischer Polarisation, betrachtet als ein Diffusionsproblem*, [Z. Phys. Chem. 42U, 385 (1903)](https://doi.org/10.1515/zpch-1903-4229); E. Warburg, *Ueber das Verhalten sogenannter unpolarisirbarer Elektroden gegen Wechselstrom*, [Ann. Phys. 303, 493 (1899)](https://doi.org/10.1002/andp.18993030302) | `StatisticalMechanics/ElectronTransfer/DiffusionToElectrode.lean` | bibliographic data only |
| M. v. Smoluchowski, *Versuch einer mathematischen Theorie der Koagulationskinetik kolloider Lösungen*, [Z. Phys. Chem. 92U, 129 (1918)](https://doi.org/10.1515/zpch-1918-9209); F. C. Collins, G. E. Kimball, *Diffusion-controlled reaction rates*, [J. Colloid Sci. 4, 425 (1949)](https://doi.org/10.1016/0095-8522%2849%2990023-9) | `StatisticalMechanics/DiffusionLimited/Smoluchowski.lean` | bibliographic data only |
| P. Debye, *Reaction Rates in Ionic Solutions*, [Trans. Electrochem. Soc. 82, 265 (1942)](https://doi.org/10.1149/1.3071413) | `StatisticalMechanics/DiffusionLimited/Debye.lean` | bibliographic data only |
| L. Onsager, *Initial Recombination of Ions*, [Phys. Rev. 54, 554 (1938)](https://doi.org/10.1103/PhysRev.54.554) | `StatisticalMechanics/DiffusionLimited/Onsager.lean` | bibliographic data only |

### Growth of order in time

| Source | Used for | Read |
|---|---|---|
| R. J. Glauber, *Time-Dependent Statistics of the Ising Model*, [J. Math. Phys. 4, 294 (1963)](https://doi.org/10.1063/1.1703954) | The rates and the exact solution of the chain: `StatisticalMechanics/OrderingDynamics/` | bibliographic data only |
| A. J. Bray, *Theory of phase-ordering kinetics*, [Adv. Phys. 43, 357 (1994)](https://doi.org/10.1080/00018739400101505) | Growth of domains and dynamic scaling | bibliographic data only |
| J. G. Amar, F. Family, *Diffusion annihilation in one dimension and kinetics of the Ising model at zero temperature*, [Phys. Rev. A 41, 3258 (1990)](https://doi.org/10.1103/PhysRevA.41.3258) | Domain walls as particles that annihilate | bibliographic data only |
| L. F. Cugliandolo, J. Kurchan, *Analytical solution of the off-equilibrium dynamics of a long-range spin-glass model*, [Phys. Rev. Lett. 71, 173 (1993)](https://doi.org/10.1103/PhysRevLett.71.173) | The fluctuation–dissipation ratio | bibliographic data only |
| C. Godrèche, J. M. Luck, *Response of non-equilibrium systems at criticality: exact results for the Glauber-Ising chain*, [J. Phys. A 33, 1151 (2000)](https://doi.org/10.1088/0305-4470/33/6/305) | Ageing of the chain | bibliographic data only |
| E. Lippiello, M. Zannetti, *Fluctuation dissipation ratio in the one-dimensional kinetic Ising model*, [Phys. Rev. E 61, 3369 (2000)](https://doi.org/10.1103/PhysRevE.61.3369) | The same | bibliographic data only |
| P. Clifford, A. Sudbury, *A model for spatial conflict*, [Biometrika 60, 581 (1973)](https://doi.org/10.1093/biomet/60.3.581) | The voter model | bibliographic data only |
| R. A. Holley, T. M. Liggett, *Ergodic Theorems for Weakly Interacting Infinite Systems and the Voter Model*, [Ann. Probab. 3, 643 (1975)](https://doi.org/10.1214/aop/1176996306) | Agreement for `d ≤ 2`, coexistence for `d ≥ 3` | bibliographic data only |

### Nucleation and growth of a new phase

| Source | Used for | Read |
|---|---|---|
| R. Becker, W. Döring, *Kinetische Behandlung der Keimbildung in übersättigten Dämpfen*, [Ann. Phys. 416, 719 (1935)](https://doi.org/10.1002/andp.19354160806); J. M. Ball, J. Carr, O. Penrose, *The Becker–Döring cluster equations: basic properties and asymptotic behaviour of solutions*, [Commun. Math. Phys. 104, 657 (1986)](https://doi.org/10.1007/BF01211070) | Barrier, cluster equations, saturation: `StatisticalMechanics/Nucleation/` | bibliographic data only |
| M. von Smoluchowski, *Drei Vorträge über Diffusion, Brownsche Bewegung und Koagulation von Kolloidteilchen*, Phys. Z. 17, 557 (1916); J. B. McLeod, *On an infinite set of non-linear differential equations*, [Q. J. Math. 13, 119 (1962)](https://doi.org/10.1093/qmath/13.1.119) | Coagulation and gelation | bibliographic data only |
| M. Avrami, *Kinetics of Phase Change. I. General Theory*, [J. Chem. Phys. 7, 1103 (1939)](https://doi.org/10.1063/1.1750380) | The transformed fraction | bibliographic data only |
| R. A. Fisher, *The wave of advance of advantageous genes*, [Ann. Eugenics 7, 355 (1937)](https://doi.org/10.1111/j.1469-1809.1937.tb02153.x); S. M. Allen, J. W. Cahn, *A microscopic theory for antiphase boundary motion and its application to antiphase domain coarsening*, [Acta Metall. 27, 1085 (1979)](https://doi.org/10.1016/0001-6160%2879%2990196-2); M. J. Ablowitz, A. Zeppetella, *Explicit solutions of Fisher's equation for a special wave speed*, [Bull. Math. Biol. 41, 835 (1979)](https://doi.org/10.1007/BF02462380) | Fronts | bibliographic data only |
| J. W. Cahn, J. E. Hilliard, *Free Energy of a Nonuniform System. I. Interfacial Free Energy*, [J. Chem. Phys. 28, 258 (1958)](https://doi.org/10.1063/1.1744102); J. W. Cahn, *On spinodal decomposition*, [Acta Metall. 9, 795 (1961)](https://doi.org/10.1016/0001-6160%2861%2990182-1) | Spinodal decomposition | bibliographic data only |
| I. M. Lifshitz, V. V. Slyozov, *The kinetics of precipitation from supersaturated solid solutions*, [J. Phys. Chem. Solids 19, 35 (1961)](https://doi.org/10.1016/0022-3697%2861%2990054-3); C. Wagner, *Theorie der Alterung von Niederschlägen durch Umlösen (Ostwald-Reifung)*, [Z. Elektrochem. 65, 581 (1961)](https://doi.org/10.1002/bbpc.19610650704) | Coarsening of grains and its scaling solution | bibliographic data only |
| R. V. Kohn, F. Otto, *Upper bounds on coarsening rates*, [Commun. Math. Phys. 229, 375 (2002)](https://doi.org/10.1007/s00220-002-0693-4); S. Dai, R. L. Pego, *Universal bounds on coarsening rates for mean-field models of phase transitions*, [SIAM J. Math. Anal. 37, 347 (2005)](https://doi.org/10.1137/040618047) | The bound `t^(1/3)` | bibliographic data only |

### Sandpiles and self-organized criticality

| Source | Used for | Read |
|---|---|---|
| P. Bak, C. Tang, K. Wiesenfeld, *Self-organized criticality: An explanation of the 1/f noise*, [Phys. Rev. Lett. 59, 381 (1987)](https://doi.org/10.1103/PhysRevLett.59.381); *Self-organized criticality*, [Phys. Rev. A 38, 364 (1988)](https://doi.org/10.1103/PhysRevA.38.364) | The model: `StatisticalMechanics/Sandpiles/Toppling.lean` | bibliographic data only |
| D. Dhar, *Self-organized critical state of sandpile automaton models*, [Phys. Rev. Lett. 64, 1613 (1990)](https://doi.org/10.1103/PhysRevLett.64.1613); *Theoretical studies of self-organized criticality*, [Physica A 369, 29 (2006)](https://doi.org/10.1016/j.physa.2006.04.004) | The abelian property, the stationary state and the mean avalanche: `StatisticalMechanics/Sandpiles/{Abelian,Operators,Stationary,Avalanches,Counting}.lean` | bibliographic data only |
| D. Dhar, R. Ramaswamy, *Exactly solved model of self-organized critical phenomena*, [Phys. Rev. Lett. 63, 1659 (1989)](https://doi.org/10.1103/PhysRevLett.63.1659) | The directed model: `StatisticalMechanics/Sandpiles/{Directed,DirectedPowerLaw}.lean` | bibliographic data only |
| P. Ruelle, S. Sen, *Toppling distributions in one-dimensional Abelian sandpiles*, [J. Phys. A 25, L1257 (1992)](https://doi.org/10.1088/0305-4470/25/22/006) | One dimension: `StatisticalMechanics/Sandpiles/ChainAvalanches.lean` | bibliographic data only |
| S. N. Majumdar, D. Dhar, *Equivalence between the Abelian sandpile model and the q→0 limit of the Potts model*, [Physica A 185, 129 (1992)](https://doi.org/10.1016/0378-4371%2892%2990447-X); G. Kirchhoff, *Ueber die Auflösung der Gleichungen, auf welche man bei der Untersuchung der linearen Vertheilung galvanischer Ströme geführt wird*, [Ann. Phys. 148, 497 (1847)](https://doi.org/10.1002/andp.18471481202) | Burning test and spanning trees: `StatisticalMechanics/Sandpiles/{Burning,SpanningTrees}.lean` | bibliographic data only |
| A. Björner, L. Lovász, P. W. Shor, *Chip-firing Games on Graphs*, [Eur. J. Comb. 12, 283 (1991)](https://doi.org/10.1016/S0195-6698%2813%2980111-4); A. E. Holroyd, L. Levine, K. Mészáros, Y. Peres, J. Propp, D. B. Wilson, *Chip-Firing and Rotor-Routing on Directed Graphs*, [Progress in Probability 60, 331 (2008)](https://doi.org/10.1007/978-3-7643-8786-0_17); A. Fey, L. Levine, Y. Peres, *Growth Rates and Explosions in Sandpiles*, [J. Stat. Phys. 138, 143 (2010)](https://doi.org/10.1007/s10955-009-9899-6) | The smallest number of topplings, matrices that are not symmetric | bibliographic data only |

### Traps and glassy dynamics

| Source | Used for | Read |
|---|---|---|
| J. P. Bouchaud, *Weak ergodicity breaking and aging in disordered systems*, [J. Phys. I France 2, 1705 (1992)](https://doi.org/10.1051/jp1:1992238) | The model and its aging: `StatisticalMechanics/GlassyDynamics/` | bibliographic data only |
| C. Monthus, J. P. Bouchaud, *Models of traps and glass phenomenology*, [J. Phys. A: Math. Gen. 29, 3847 (1996)](https://doi.org/10.1088/0305-4470/29/14/012) | The same, and the depth of the occupied trap | bibliographic data only |
| J. Lamperti, *An occupation time theorem for a class of stochastic processes*, [Trans. Amer. Math. Soc. 88, 380 (1958)](https://doi.org/10.1090/S0002-9947-1958-0094863-X) | The limit law of the aging function | bibliographic data only |
| E. W. Montroll, G. H. Weiss, *Random Walks on Lattices. II*, [J. Math. Phys. 6, 167 (1965)](https://doi.org/10.1063/1.1704269) | Random walks with waiting times | bibliographic data only |
| H. Scher, E. W. Montroll, *Anomalous transit-time dispersion in amorphous solids*, [Phys. Rev. B 12, 2455 (1975)](https://doi.org/10.1103/PhysRevB.12.2455) | Subdiffusion | bibliographic data only |
| G. Ben Arous, A. Bovier, V. Gayrard, *Aging in the Random Energy Model*, [Phys. Rev. Lett. 88, 087201 (2002)](https://doi.org/10.1103/PhysRevLett.88.087201) | That the model describes the random energy model; not used in proofs | bibliographic data only |
| G. H. Fredrickson, H. C. Andersen, *Kinetic Ising Model of the Glass Transition*, [Phys. Rev. Lett. 53, 1244 (1984)](https://doi.org/10.1103/PhysRevLett.53.1244) | Facilitated spins: `StatisticalMechanics/GlassyDynamics/KineticConstraints/` | bibliographic data only |
| J. Jäckle, S. Eisinger, *A hierarchically constrained kinetic Ising model*, [Z. Phys. B 84, 115 (1991)](https://doi.org/10.1007/BF01453764) | The East model | bibliographic data only |
| F. Ritort, P. Sollich, *Glassy dynamics of kinetically constrained models*, [Adv. Phys. 52, 219 (2003)](https://doi.org/10.1080/0001873031000093582) | The same, review | bibliographic data only |
| P. Sollich, M. R. Evans, *Glassy Time-Scale Divergence and Anomalous Coarsening in a Kinetically Constrained Spin Chain*, [Phys. Rev. Lett. 83, 3238 (1999)](https://doi.org/10.1103/PhysRevLett.83.3238); F. Chung, P. Diaconis, R. Graham, *Combinatorics for the East Model*, [Adv. Appl. Math. 27, 192 (2001)](https://doi.org/10.1006/aama.2001.0728) | The energy barrier grows like the logarithm of the distance | bibliographic data only |
| D. Aldous, P. Diaconis, *The Asymmetric One-Dimensional Constrained Ising Model: Rigorous Results*, [J. Stat. Phys. 107, 945 (2002)](https://doi.org/10.1023/A:1015170205728); N. Cancrini, F. Martinelli, C. Roberto, C. Toninelli, *Kinetically constrained spin models*, [Probab. Theory Relat. Fields 140, 459 (2008)](https://doi.org/10.1007/s00440-007-0072-3) | The spectral gap for every length, by bisection | bibliographic data only |
| J. Chalupa, P. L. Leath, G. R. Reich, *Bootstrap percolation on a Bethe lattice*, [J. Phys. C 12, L31 (1979)](https://doi.org/10.1088/0022-3719/12/1/008); M. Sellitto, G. Biroli, C. Toninelli, *Facilitated spin models on Bethe lattice: Bootstrap percolation, mode-coupling transition and glassy dynamics*, [Europhys. Lett. 69, 496 (2005)](https://doi.org/10.1209/epl/i2004-10372-5) | Frozen clusters on trees | bibliographic data only |
| E. Leutheusser, *Dynamical model of the liquid-glass transition*, [Phys. Rev. A 29, 2765 (1984)](https://doi.org/10.1103/PhysRevA.29.2765); U. Bengtzelius, W. Götze, A. Sjölander, *Dynamics of supercooled liquids and the glass transition*, [J. Phys. C 17, 5915 (1984)](https://doi.org/10.1088/0022-3719/17/33/005) | The mode-coupling equation: `StatisticalMechanics/GlassyDynamics/ModeCoupling/` | bibliographic data only |
| W. Götze, L. Sjögren, *General Properties of Certain Non-linear Integro-Differential Equations*, [J. Math. Anal. Appl. 195, 230 (1995)](https://doi.org/10.1006/jmaa.1995.1352) | Its solutions and their limit | bibliographic data only |
| T. R. Kirkpatrick, D. Thirumalai, *p-spin-interaction spin-glass models: Connections with the structural glass problem*, [Phys. Rev. B 36, 5388 (1987)](https://doi.org/10.1103/PhysRevB.36.5388) | Models for which the equation is exact; not used in proofs | bibliographic data only |
| D. A. Huse, D. S. Fisher, *Residual Energies after Slow Cooling of Disordered Systems*, [Phys. Rev. Lett. 57, 2203 (1986)](https://doi.org/10.1103/PhysRevLett.57.2203) | Cooling at a finite rate: `StatisticalMechanics/GlassyDynamics/Cooling/` | bibliographic data only |
| G. Jung, M. Ozawa, G. Biroli, L. Berthier, *Numerical investigation of the equilibrium Kauzmann transition in a two-dimensional atomistic glass*, [Proc. Natl. Acad. Sci. USA 123 (2026)](https://doi.org/10.1073/pnas.2612355123) | The state of knowledge on a glass transition in equilibrium | bibliographic data and abstract |

### Quantum transport

| Source | Used for | Read |
|---|---|---|
| R. Landauer, *Spatial variation of currents and fields due to localized scatterers in metallic conduction*, [IBM J. Res. Dev. 1, 223 (1957)](https://doi.org/10.1147/rd.13.0223) | The current from the transmission: `StatisticalMechanics/QuantumTransport/` | bibliographic data only |
| M. Büttiker, *Four-terminal phase-coherent conductance*, [Phys. Rev. Lett. 57, 1761 (1986)](https://doi.org/10.1103/PhysRevLett.57.1761) | Several leads | bibliographic data only |
| M. Büttiker, *Scattering theory of current and intensity noise correlations in conductors and wave guides*, [Phys. Rev. B 46, 12485 (1992)](https://doi.org/10.1103/PhysRevB.46.12485) | The noise | bibliographic data only |
| Th. Martin, R. Landauer, *Wave-packet approach to noise in multichannel mesoscopic systems*, [Phys. Rev. B 45, 1742 (1992)](https://doi.org/10.1103/PhysRevB.45.1742) | The basis of wave packets | bibliographic data only |
| L. S. Levitov, H. Lee, G. B. Lesovik, *Electron counting statistics and coherent states of electric current*, [J. Math. Phys. 37, 4845 (1996)](https://doi.org/10.1063/1.531672) | The distribution of the transferred charge | bibliographic data only |
| I. Klich, *An elementary derivation of Levitov's formula*, in [*Quantum Noise in Mesoscopic Physics*, p. 397 (2003)](https://doi.org/10.1007/978-94-010-0089-5_19) | The trace formula for independent fermions | bibliographic data only |
| A. G. Abanov, D. A. Ivanov, *Allowed charge transfers between coherent conductors driven by a time-dependent scatterer*, [Phys. Rev. Lett. 100, 086602 (2008)](https://doi.org/10.1103/PhysRevLett.100.086602) | The transferred charge as a sum of independent coin tosses | bibliographic data only |
| I. Klich, L. Levitov, *Quantum noise as an entanglement meter*, [Phys. Rev. Lett. 102, 100502 (2009)](https://doi.org/10.1103/PhysRevLett.102.100502) | Noise and entropy | bibliographic data only |
| J. B. Johnson, *Thermal agitation of electricity in conductors*, [Phys. Rev. 32, 97 (1928)](https://doi.org/10.1103/PhysRev.32.97); H. Nyquist, *Thermal agitation of electric charge in conductors*, [Phys. Rev. 32, 110 (1928)](https://doi.org/10.1103/PhysRev.32.110) | Thermal noise | bibliographic data only |
| B. J. van Wees et al., *Quantized conductance of point contacts in a two-dimensional electron gas*, [Phys. Rev. Lett. 60, 848 (1988)](https://doi.org/10.1103/PhysRevLett.60.848) | The observation of the quantum of conductance | bibliographic data only |
| L. Onsager, *Reciprocal Relations in Irreversible Processes. I.*, [Phys. Rev. 37, 405 (1931)](https://doi.org/10.1103/PhysRev.37.405) | The symmetry of the thermoelectric coefficients: `StatisticalMechanics/QuantumTransport/Thermoelectric/` | bibliographic data only |
| U. Sivan, Y. Imry, *Multichannel Landauer formula for thermoelectric transport with application to thermopower near the mobility edge*, [Phys. Rev. B 33, 551 (1986)](https://doi.org/10.1103/PhysRevB.33.551) | The coefficients from the transmission | bibliographic data only |
| M. Cutler, N. F. Mott, *Observation of Anderson Localization in an Electron Gas*, [Phys. Rev. 181, 1336 (1969)](https://doi.org/10.1103/PhysRev.181.1336) | Mott's formula | bibliographic data only |
| G. D. Mahan, J. O. Sofo, *The best thermoelectric*, [Proc. Natl. Acad. Sci. USA 93, 7436 (1996)](https://doi.org/10.1073/pnas.93.15.7436) | The narrow band | bibliographic data only |
| T. E. Humphrey, R. Newbury, R. P. Taylor, H. Linke, *Reversible Quantum Brownian Heat Engines for Electrons*, [Phys. Rev. Lett. 89, 116801 (2002)](https://doi.org/10.1103/PhysRevLett.89.116801) | The same | bibliographic data only |
| R. S. Whitney, *Most Efficient Quantum Thermoelectric at Finite Power Output*, [Phys. Rev. Lett. 112, 130601 (2014)](https://doi.org/10.1103/PhysRevLett.112.130601) | The greatest power of one channel | bibliographic data only |
| G. Breit, E. Wigner, *Capture of Slow Neutrons*, [Phys. Rev. 49, 519 (1936)](https://doi.org/10.1103/PhysRev.49.519) | The resonant level | bibliographic data only |
| F. L. Curzon, B. Ahlborn, *Efficiency of a Carnot engine at maximum power output*, [Am. J. Phys. 43, 22 (1975)](https://doi.org/10.1119/1.10023) | Efficiency at the greatest power: `StatisticalMechanics/FiniteTimeEngines/` | bibliographic data only |
| C. Van den Broeck, *Thermodynamic Efficiency at Maximum Power*, [Phys. Rev. Lett. 95, 190602 (2005)](https://doi.org/10.1103/PhysRevLett.95.190602) | The same in linear response | bibliographic data only |
| M. Esposito, R. Kawai, K. Lindenberg, C. Van den Broeck, *Efficiency at Maximum Power of Low-Dissipation Carnot Engines*, [Phys. Rev. Lett. 105, 150603 (2010)](https://doi.org/10.1103/PhysRevLett.105.150603) | The same for low dissipation | bibliographic data only |
| N. Shiraishi, K. Saito, H. Tasaki, *Universal Trade-Off Relation between Power and Efficiency for Heat Engines*, [Phys. Rev. Lett. 117, 190601 (2016)](https://doi.org/10.1103/PhysRevLett.117.190601) | No power at Carnot's efficiency | bibliographic data only |
| G. Szegő, *Ein Grenzwertsatz über die Toeplitzschen Determinanten einer reellen positiven Funktion*, [Math. Ann. 76, 490 (1915)](https://doi.org/10.1007/BF01458220) | `Mathematics/SzegoLimit.lean` | bibliographic data only |

### Plasmas

| Source | Used for | Read |
|---|---|---|
| P. Debye, E. Hückel, *Zur Theorie der Elektrolyte. I*, Phys. Z. 24, 185 (1923) | Screening: `PlasmaPhysics/Screening/` | bibliographic data only |
| L. Tonks, I. Langmuir, *Oscillations in ionized gases*, [Phys. Rev. 33, 195 (1929)](https://doi.org/10.1103/PhysRev.33.195) | Plasma oscillations: `PlasmaPhysics/ColdPlasma/` | bibliographic data only |
| D. Bohm, E. P. Gross, *Theory of plasma oscillations. B. Excitation and damping of oscillations*, [Phys. Rev. 75, 1864 (1949)](https://doi.org/10.1103/PhysRev.75.1864) | Two beams | bibliographic data only |
| L. D. Landau, *On the vibrations of the electronic plasma*, J. Phys. USSR 10, 25 (1946) | Damping without collisions: `PlasmaPhysics/LandauDamping/` | bibliographic data only |
| O. Penrose, *Electrostatic instabilities of a uniform non-Maxwellian plasma*, [Phys. Fluids 3, 258 (1960)](https://doi.org/10.1063/1.1706024) | The criterion for growing modes; one half is proved | bibliographic data only |
| C. Mouhot, C. Villani, *On Landau damping*, [Acta Math. 207, 29 (2011)](https://doi.org/10.1007/s11511-011-0068-9) | The nonlinear case, which is not covered | bibliographic data only |
| H. Alfvén, *Existence of electromagnetic-hydrodynamic waves*, [Nature 150, 405 (1942)](https://doi.org/10.1038/150405d0) | Magnetohydrodynamics: `PlasmaPhysics/Magnetohydrodynamics/` | bibliographic data only |
| W. M. Elsasser, *The hydromagnetic equations*, [Phys. Rev. 79, 183 (1950)](https://doi.org/10.1103/PhysRev.79.183) | The symmetric form of the equations | bibliographic data only |
| L. Woltjer, *A theorem on force-free magnetic fields*, [Proc. Natl. Acad. Sci. USA 44, 489 (1958)](https://doi.org/10.1073/pnas.44.6.489) | Helicity | bibliographic data only |
| T. G. Cowling, *The Magnetic Field of Sunspots*, [Mon. Not. R. Astron. Soc. 94, 39 (1933)](https://doi.org/10.1093/mnras/94.1.39); Ya. B. Zeldovich, *The magnetic field in the two-dimensional motion of a conducting turbulent liquid*, Sov. Phys. JETP 4, 460 (1957) | `PlasmaPhysics/Dynamos/PlaneField.lean`, `PlaneFieldDecay.lean`; Cowling's theorem for axisymmetric fields is not covered | bibliographic data only |
| G. Backus, *A class of self-sustaining dissipative spherical dynamos*, [Ann. Phys. 4, 372 (1958)](https://doi.org/10.1016/0003-4916%2858%2990054-X) | The bound for slow flows, here in a periodic cell: `PlasmaPhysics/Dynamos/EnergyBound.lean` | bibliographic data only |
| M. Steenbeck, F. Krause, K.-H. Rädler, *Berechnung der mittleren Lorentz-Feldstärke v × B für ein elektrisch leitendes Medium in turbulenter, durch Coriolis-Kräfte beeinflußter Bewegung*, [Z. Naturforsch. A 21, 369 (1966)](https://doi.org/10.1515/zna-1966-0401) | `PlasmaPhysics/Dynamos/MeanField.lean` | bibliographic data only |
| E. C. Bullard, *The stability of a homopolar dynamo*, [Math. Proc. Camb. Phil. Soc. 51, 744 (1955)](https://doi.org/10.1017/S0305004100030814) | `PlasmaPhysics/Dynamos/Bullard.lean` | bibliographic data only |

### Shocks and growing interfaces

| Source | Used for | Read |
|---|---|---|
| J. M. Burgers, *A mathematical model illustrating the theory of turbulence*, [Adv. Appl. Mech. 1, 171 (1948)](https://doi.org/10.1016/S0065-2156%2808%2970100-5) | Burgers' equation: `FluidDynamics/Shocks/` | bibliographic data only |
| E. Hopf, *The partial differential equation uₜ + uuₓ = μuₓₓ*, [Commun. Pure Appl. Math. 3, 201 (1950)](https://doi.org/10.1002/cpa.3160030302) | Its solution, and the limit of small viscosity | bibliographic data only |
| J. D. Cole, *On a quasi-linear parabolic equation occurring in aerodynamics*, [Q. Appl. Math. 9, 225 (1951)](https://doi.org/10.1090/qam/42889) | The same solution | bibliographic data only |
| P. D. Lax, *Hyperbolic systems of conservation laws II*, [Commun. Pure Appl. Math. 10, 537 (1957)](https://doi.org/10.1002/cpa.3160100406) | Shocks and the entropy condition | bibliographic data only |
| M. Kardar, G. Parisi, Y.-C. Zhang, *Dynamic scaling of growing interfaces*, [Phys. Rev. Lett. 56, 889 (1986)](https://doi.org/10.1103/PhysRevLett.56.889) | The equation and its symmetries: `StatisticalMechanics/InterfaceGrowth/` | bibliographic data only |
| D. Forster, D. R. Nelson, M. J. Stephen, *Large-distance and long-time properties of a randomly stirred fluid*, [Phys. Rev. A 16, 732 (1977)](https://doi.org/10.1103/PhysRevA.16.732) | Invariance and exponents | bibliographic data only |
| S. F. Edwards, D. R. Wilkinson, *The surface statistics of a granular aggregate*, [Proc. R. Soc. Lond. A 381, 17 (1982)](https://doi.org/10.1098/rspa.1982.0056) | The linear equation | bibliographic data only |
| F. Family, T. Vicsek, *Scaling of the active zone in the Eden process on percolation networks and the ballistic deposition model*, [J. Phys. A 18, L75 (1985)](https://doi.org/10.1088/0305-4470/18/2/005) | The scaling form of the width | bibliographic data only |

### Stability of flows, turbulence and water waves

| Source | Used for | Read |
|---|---|---|
| C. R. Doering, P. Constantin, *Energy dissipation in shear driven turbulence*, [Phys. Rev. Lett. 69, 1648 (1992)](https://doi.org/10.1103/PhysRevLett.69.1648); *Variational bounds on energy dissipation in incompressible flows: Shear flow*, [Phys. Rev. E 49, 4087 (1994)](https://doi.org/10.1103/PhysRevE.49.4087); *III. Convection*, [Phys. Rev. E 53, 5957 (1996)](https://doi.org/10.1103/PhysRevE.53.5957) | Bounds on dissipation and heat transport: `FluidDynamics/{ShearFlows,Convection}/` | bibliographic data only |
| L. N. Howard, *Heat transport by turbulent convection*, [J. Fluid Mech. 17, 405 (1963)](https://doi.org/10.1017/S0022112063001427); *Note on a paper of John W. Miles*, [J. Fluid Mech. 10, 509 (1961)](https://doi.org/10.1017/S0022112061000317) | The first bound on the heat transport; the semicircle theorem | bibliographic data only |
| J. Serrin, *On the stability of viscous fluid motions*, [Arch. Ration. Mech. Anal. 3, 1 (1959)](https://doi.org/10.1007/BF00284160) | Stability against disturbances of any size | bibliographic data only |
| D. D. Joseph, *On the stability of the Boussinesq equations*, [Arch. Ration. Mech. Anal. 20, 59 (1965)](https://doi.org/10.1007/BF00250190) | The same for the heated layer | bibliographic data only |
| O. Reynolds, *On the dynamical theory of incompressible viscous fluids and the determination of the criterion*, [Philos. Trans. R. Soc. A 186, 123 (1895)](https://doi.org/10.1098/rsta.1895.0004) | The balance of energy of a disturbance | bibliographic data only |
| Lord Rayleigh, *On the Stability, or Instability, of certain Fluid Motions*, [Proc. Lond. Math. Soc. s1-11, 57 (1879)](https://doi.org/10.1112/plms/s1-11.1.57); *Investigation of the Character of the Equilibrium of an Incompressible Heavy Fluid of Variable Density*, [Proc. Lond. Math. Soc. s1-14, 170 (1882)](https://doi.org/10.1112/plms/s1-14.1.170) | Inflection points; a heavy fluid above a light one | bibliographic data only |
| W. Thomson (Lord Kelvin), *Hydrokinetic solutions and observations*, [Philos. Mag. 42, 362 (1871)](https://doi.org/10.1080/14786447108640585) | Wind over water: `FluidDynamics/Interfaces/` | bibliographic data only |
| G. I. Taylor, *The instability of liquid surfaces when accelerated in a direction perpendicular to their planes. I*, [Proc. R. Soc. Lond. A 201, 192 (1950)](https://doi.org/10.1098/rspa.1950.0052) | A heavy fluid above a light one | bibliographic data only |
| B. Saltzman, *Finite Amplitude Free Convection as an Initial Value Problem—I*, [J. Atmos. Sci. 19, 329 (1962)](https://doi.org/10.1175/1520-0469%281962%29019%3C0329:FAFCAA%3E2.0.CO;2) | The modes from which Lorenz took three | bibliographic data only |

### Slow flows, porous media and the cascade of energy

| Source | Used for | Read |
|---|---|---|
| G. G. Stokes, *On the Effect of the Internal Friction of Fluids on the Motion of Pendulums*, Trans. Camb. Phil. Soc. 9, part II, 8 (1851) | `FluidDynamics/SlowFlows/StokesBall.lean`, `SettlingBall.lean` | bibliographic data only |
| G. I. Taylor, *Dispersion of soluble matter in solvent flowing slowly through a tube*, [Proc. R. Soc. Lond. A 219, 186 (1953)](https://doi.org/10.1098/rspa.1953.0139); R. Aris, *On the dispersion of a solute in a fluid flowing through a tube*, [Proc. R. Soc. Lond. A 235, 67 (1956)](https://doi.org/10.1098/rspa.1956.0065) | `FluidDynamics/SlowFlows/ChannelMoments.lean`, `TaylorDispersion.lean`, for two plates | bibliographic data only |
| H. S. Hele-Shaw, *Flow of Water*, [Nature 58, 520 (1898)](https://doi.org/10.1038/058520a0) | `FluidDynamics/PorousMedia/HeleShaw.lean` | bibliographic data only |
| P. G. Saffman, G. I. Taylor, *The penetration of a fluid into a porous medium or Hele-Shaw cell containing a more viscous liquid*, [Proc. R. Soc. Lond. A 245, 312 (1958)](https://doi.org/10.1098/rspa.1958.0085) | `FluidDynamics/PorousMedia/SaffmanTaylor.lean` | bibliographic data only |
| R. E. Pattle, *Diffusion from an instantaneous point source with a concentration-dependent coefficient*, [Q. J. Mech. Appl. Math. 12, 407 (1959)](https://doi.org/10.1093/qjmam/12.4.407) | `FluidDynamics/PorousMedia/Barenblatt.lean` | bibliographic data only |
| A. N. Kolmogorov, *The local structure of turbulence in incompressible viscous fluid for very large Reynolds numbers* (1941), [Proc. R. Soc. Lond. A 434, 9 (1991)](https://doi.org/10.1098/rspa.1991.0075); N. H. Katz, N. Pavlović, *Finite time blow-up for a dyadic model of the Euler equations*, [Trans. Am. Math. Soc. 357, 695 (2005)](https://doi.org/10.1090/S0002-9947-04-03532-9) | `FluidDynamics/Turbulence/ShellModel.lean` | bibliographic data only |
| A. Cheskidov, S. Friedlander, N. Pavlović, *Inviscid dyadic model of turbulence: The fixed point and Onsager's conjecture*, [J. Math. Phys. 48, 065503 (2007)](https://doi.org/10.1063/1.2395917) | `FluidDynamics/Turbulence/` | bibliographic data only |
| L. Onsager, *Statistical hydrodynamics*, [Nuovo Cimento 6, 279 (1949)](https://doi.org/10.1007/BF02780991); P. Constantin, W. E, E. S. Titi, *Onsager's conjecture on the energy conservation for solutions of Euler's equation*, [Commun. Math. Phys. 165, 207 (1994)](https://doi.org/10.1007/BF02099744); P. Isett, *A proof of Onsager's conjecture*, [Ann. of Math. 188, 871 (2018)](https://doi.org/10.4007/annals.2018.188.3.4) | The threshold in `FluidDynamics/Turbulence/ShellOnsager.lean`; the theorems for the equations of Euler are not covered | bibliographic data only |

### Sound

| Source | Used for | Read |
|---|---|---|
| H. von Helmholtz, *Theorie der Luftschwingungen in Röhren mit offenen Enden*, [J. reine angew. Math. 57, 1 (1860)](https://doi.org/10.1515/crll.1860.57.1); J. W. Strutt (Lord Rayleigh), *On the theory of resonance*, [Phil. Trans. R. Soc. Lond. 161, 77 (1871)](https://doi.org/10.1098/rstl.1871.0006) | `FluidDynamics/Sound/Strings/StandingWaves.lean`, `Resonators/Helmholtz.lean` | bibliographic data only |
| J. W. Strutt (Lord Rayleigh), *The Theory of Sound* (1877, 1878) | `FluidDynamics/Sound/Strings/Plucked.lean` | bibliographic data only |
| S. Earnshaw, *On the mathematical theory of sound*, [Phil. Trans. R. Soc. Lond. 150, 133 (1860)](https://doi.org/10.1098/rstl.1860.0009) | Waves of finite amplitude: `FluidDynamics/Sound/Nonlinear/` | bibliographic data only |
| G. Kirchhoff, *Ueber den Einfluss der Wärmeleitung in einem Gase auf die Schallbewegung*, [Ann. Phys. 210, 177 (1868)](https://doi.org/10.1002/andp.18682100602) | `FluidDynamics/Sound/Absorption/Kirchhoff.lean` | bibliographic data only |
| A. G. Webster, *Acoustical Impedance and the Theory of Horns and of the Phonograph*, [Proc. Natl. Acad. Sci. USA 5, 275 (1919)](https://doi.org/10.1073/pnas.5.7.275) | `FluidDynamics/Sound/Horns/Webster.lean` | bibliographic data only |
| Lord Rayleigh, *On the pressure developed in a liquid during the collapse of a spherical cavity*, [Philos. Mag. 34, 94 (1917)](https://doi.org/10.1080/14786440808635681); M. S. Plesset, *The Dynamics of Cavitation Bubbles*, [J. Appl. Mech. 16, 277 (1949)](https://doi.org/10.1115/1.4009975) | `FluidDynamics/Sound/Bubbles/Rayleigh.lean`, `Collapse.lean` | bibliographic data only |
| M. Minnaert, *On musical air-bubbles and the sounds of running water*, [Philos. Mag. 16, 235 (1933)](https://doi.org/10.1080/14786443309462277) | `FluidDynamics/Sound/Bubbles/Minnaert.lean` | bibliographic data only |

### Rotating fluids, atmosphere and oceans

| Source | Used for | Read |
|---|---|---|
| V. W. Ekman, *On the influence of the earth's rotation on ocean-currents*, Ark. Mat. Astr. Fys. 2, no. 11 (1905) | The boundary layer: `FluidDynamics/Rotating/` | bibliographic data only |
| J. Proudman, *On the motion of solids in a liquid possessing vorticity*, [Proc. R. Soc. Lond. A 92, 408 (1916)](https://doi.org/10.1098/rspa.1916.0026); G. I. Taylor, *Experiments on the motion of solid bodies in rotating fluids*, [Proc. R. Soc. Lond. A 104, 213 (1923)](https://doi.org/10.1098/rspa.1923.0103) | Columns in a rotating fluid | bibliographic data only |
| W. Thomson (Lord Kelvin), *On Gravitational Oscillations of Rotating Water*, [Proc. R. Soc. Edinb. 10, 92 (1880)](https://doi.org/10.1017/S0370164600043467) | The wave along a wall | bibliographic data only |
| C.-G. Rossby, *Relation between variations in the intensity of the zonal circulation of the atmosphere and the displacements of the semi-permanent centers of action*, [J. Mar. Res. 2, 38 (1939)](https://doi.org/10.1357/002224039806649023) | Rossby waves | bibliographic data only |
| E. T. Eady, *Long Waves and Cyclone Waves*, [Tellus 1, 33 (1949)](https://doi.org/10.3402/tellusa.v1i3.8507); J. G. Charney, *The dynamics of long waves in a baroclinic westerly current*, [J. Meteorol. 4, 136 (1947)](https://doi.org/10.1175/1520-0469%281947%29004%3C0136:TDOLWI%3E2.0.CO;2) | The instability of a flow that grows with the height | bibliographic data only |
| H.-L. Kuo, *Dynamic instability of two-dimensional nondivergent flow in a barotropic atmosphere*, [J. Meteorol. 6, 105 (1949)](https://doi.org/10.1175/1520-0469%281949%29006%3C0105:DIOTDN%3E2.0.CO;2); J. G. Charney, M. E. Stern, *On the Stability of Internal Baroclinic Jets in a Rotating Atmosphere*, [J. Atmos. Sci. 19, 159 (1962)](https://doi.org/10.1175/1520-0469%281962%29019%3C0159:OTSOIB%3E2.0.CO;2) | Criteria of stability | bibliographic data only |
| R. Fjørtoft, *On the Changes in the Spectral Distribution of Kinetic Energy for Twodimensional, Nondivergent Flow*, [Tellus 5, 225 (1953)](https://doi.org/10.3402/tellusa.v5i3.8647) | Energy and enstrophy in two dimensions | bibliographic data only |

### Synchronization, reactions and patterns

| Source | Used for | Read |
|---|---|---|
| Y. Kuramoto, *Self-entrainment of a population of coupled non-linear oscillators*, [Lecture Notes in Physics 39, 420 (1975)](https://doi.org/10.1007/BFb0013365) | Kuramoto's model: `StatisticalMechanics/SelfOrganization/Synchronization/` | bibliographic data only |
| S. H. Strogatz, *From Kuramoto to Crawford: exploring the onset of synchronization in populations of coupled oscillators*, [Physica D 143, 1 (2000)](https://doi.org/10.1016/S0167-2789(00)00094-4) | The critical coupling | bibliographic data only |
| F. Dörfler, F. Bullo, *On the critical coupling for Kuramoto oscillators*, [SIAM J. Appl. Dyn. Syst. 10, 1070 (2011)](https://doi.org/10.1137/10081530X) | Locking of finitely many oscillators | bibliographic data only |
| E. Ott, T. M. Antonsen, *Low dimensional behavior of large systems of globally coupled oscillators*, [Chaos 18, 037113 (2008)](https://doi.org/10.1063/1.2930766) | An exact family of solutions | bibliographic data only |
| H. Sakaguchi, *Cooperative phenomena in coupled oscillator systems under external fields*, [Prog. Theor. Phys. 79, 39 (1988)](https://doi.org/10.1143/PTP.79.39) | Oscillators with noise | bibliographic data only |
| R. Adler, *A study of locking phenomena in oscillators*, [Proc. IRE 34, 351 (1946)](https://doi.org/10.1109/JRPROC.1946.229930) | Two oscillators | bibliographic data only |
| F. Horn, R. Jackson, *General mass action kinetics*, [Arch. Ration. Mech. Anal. 47, 81 (1972)](https://doi.org/10.1007/BF00251225) | Complex balance: `StatisticalMechanics/SelfOrganization/ReactionNetworks/` | bibliographic data only |
| F. Horn, *Necessary and sufficient conditions for complex balancing in chemical kinetics*, [Arch. Ration. Mech. Anal. 49, 172 (1972)](https://doi.org/10.1007/BF00255664) | The same | bibliographic data only |
| M. Feinberg, *Foundations of Chemical Reaction Network Theory*, [Springer (2019)](https://doi.org/10.1007/978-3-030-03858-8) | Overview | bibliographic data only |
| T. G. Kurtz, *Solutions of ordinary differential equations as limits of pure jump Markov processes*, [J. Appl. Probab. 7, 49 (1970)](https://doi.org/10.2307/3212147) | The rate equations as a limit: `StatisticalMechanics/PopulationProcesses/` | bibliographic data only |
| T. G. Kurtz, *The Relationship between Stochastic and Deterministic Models for Chemical Reactions*, [J. Chem. Phys. 57, 2976 (1972)](https://doi.org/10.1063/1.1678692) | The same for chemical reactions | bibliographic data only |
| N. G. van Kampen, *A power series expansion of the master equation*, [Can. J. Phys. 39, 551 (1961)](https://doi.org/10.1139/p61-056) | The covariance of the fluctuations | bibliographic data only |
| D. F. Anderson, G. Craciun, T. G. Kurtz, *Product-Form Stationary Distributions for Deficiency Zero Chemical Reaction Networks*, [Bull. Math. Biol. 72, 1947 (2010)](https://doi.org/10.1007/s11538-010-9517-4) | The stationary distribution of a complex balanced network | bibliographic data only |
| D. F. Anderson, G. Craciun, M. Gopalkrishnan, C. Wiuf, *Lyapunov Functions, Stationary Distributions, and Non-equilibrium Potential for Reaction Networks*, [Bull. Math. Biol. 77, 1744 (2015)](https://doi.org/10.1007/s11538-015-0102-8) | The free energy as the rate of decay of the stationary weights | bibliographic data only |
| W. O. Kermack, A. G. McKendrick, *A contribution to the mathematical theory of epidemics*, [Proc. R. Soc. Lond. A 115, 700 (1927)](https://doi.org/10.1098/rspa.1927.0118) | The epidemic | bibliographic data only |
| B. J. Birch, *Maximum likelihood in three-way contingency tables*, [J. R. Stat. Soc. B 25, 220 (1963)](https://doi.org/10.1111/j.2517-6161.1963.tb00504.x) | The unique equilibrium in a class | bibliographic data only |
| I. Prigogine, R. Lefever, *Symmetry breaking instabilities in dissipative systems. II*, [J. Chem. Phys. 48, 1695 (1968)](https://doi.org/10.1063/1.1668896) | The Brusselator | bibliographic data only |
| A. Fick, *Ueber Diffusion*, [Ann. Phys. Chem. 170, 59 (1855)](https://doi.org/10.1002/andp.18551700105) | The law of diffusion | bibliographic data only |
| A. M. Turing, *The chemical basis of morphogenesis*, [Philos. Trans. R. Soc. B 237, 37 (1952)](https://doi.org/10.1098/rstb.1952.0012) | Instability through diffusion: `StatisticalMechanics/SelfOrganization/Patterns/` | bibliographic data only |
| M. C. Cross, P. C. Hohenberg, *Pattern formation outside of equilibrium*, [Rev. Mod. Phys. 65, 851 (1993)](https://doi.org/10.1103/RevModPhys.65.851) | Overview | bibliographic data only |
| J. Swift, P. C. Hohenberg, *Hydrodynamic fluctuations at the convective instability*, [Phys. Rev. A 15, 319 (1977)](https://doi.org/10.1103/PhysRevA.15.319) | A model equation for patterns | bibliographic data only |
| A. C. Newell, J. A. Whitehead, *Finite bandwidth, finite amplitude convection*, [J. Fluid Mech. 38, 279 (1969)](https://doi.org/10.1017/S0022112069000176); L. A. Segel, *Distant side-walls cause slow amplitude modulation of cellular convection*, [J. Fluid Mech. 38, 203 (1969)](https://doi.org/10.1017/S0022112069000127); P. Collet, J.-P. Eckmann, *The time dependent amplitude equation for the Swift-Hohenberg problem*, [Commun. Math. Phys. 132, 139 (1990)](https://doi.org/10.1007/BF02278004) | `StatisticalMechanics/SelfOrganization/AmplitudeEquations/{NewellWhitehead,SwiftHohenbergAmplitude}.lean` | bibliographic data only |
| I. S. Aranson, L. Kramer, *The world of the complex Ginzburg-Landau equation*, [Rev. Mod. Phys. 74, 99 (2002)](https://doi.org/10.1103/RevModPhys.74.99) | `StatisticalMechanics/SelfOrganization/AmplitudeEquations/{Equation,Modes,MeanSquare}.lean` | bibliographic data only |
| L. Kramer, W. Zimmermann, *On the Eckhaus instability for spatially periodic patterns*, [Physica D 16, 221 (1985)](https://doi.org/10.1016/0167-2789%2885%2990059-4) | `StatisticalMechanics/SelfOrganization/AmplitudeEquations/{Eckhaus,Energy}.lean` | bibliographic data only |
| T. B. Benjamin, J. E. Feir, *The disintegration of wave trains on deep water*, [J. Fluid Mech. 27, 417 (1967)](https://doi.org/10.1017/S002211206700045X); J. T. Stuart, R. C. DiPrima, *The Eckhaus and Benjamin-Feir resonance mechanisms*, [Proc. R. Soc. Lond. A 362, 27 (1978)](https://doi.org/10.1098/rspa.1978.0118) | `StatisticalMechanics/SelfOrganization/AmplitudeEquations/BenjaminFeir.lean` | bibliographic data only |
| S. Ciliberto, P. Coullet, J. Lega, E. Pampaloni, C. Perez-Garcia, *Defects in roll-hexagon competition*, [Phys. Rev. Lett. 65, 2370 (1990)](https://doi.org/10.1103/PhysRevLett.65.2370) | `StatisticalMechanics/SelfOrganization/AmplitudeEquations/{Hexagons,HexagonStability}.lean` | bibliographic data only |
| Y. Kuramoto, T. Tsuzuki, *Persistent Propagation of Concentration Waves in Dissipative Media Far from Thermal Equilibrium*, [Prog. Theor. Phys. 55, 356 (1976)](https://doi.org/10.1143/PTP.55.356); G. I. Sivashinsky, *Nonlinear analysis of hydrodynamic instability in laminar flames—I. Derivation of basic equations*, [Acta Astronaut. 4, 1177 (1977)](https://doi.org/10.1016/0094-5765%2877%2990096-0) | `StatisticalMechanics/SelfOrganization/PhaseTurbulence/{Equation,Front}.lean` | bibliographic data only |
| B. Nicolaenko, B. Scheurer, R. Temam, *Some global dynamical properties of the Kuramoto-Sivashinsky equations: Nonlinear stability and attractors*, [Physica D 16, 155 (1985)](https://doi.org/10.1016/0167-2789%2885%2990056-9) | `StatisticalMechanics/SelfOrganization/PhaseTurbulence/OddBounded.lean` | bibliographic data only |
| Lord Rayleigh, *On convection currents in a horizontal layer of fluid, when the higher temperature is on the under side*, [Philos. Mag. 32, 529 (1916)](https://doi.org/10.1080/14786441608635602) | The onset of convection | bibliographic data only |

### Enzymes, rare switches and evolution

| Source | Used for | Read |
|---|---|---|
| K. A. Johnson, R. S. Goody, *The Original Michaelis Constant: Translation of the 1913 Michaelis–Menten Paper*, [Biochemistry 50, 8264 (2011)](https://doi.org/10.1021/bi201284u) | `StatisticalMechanics/EnzymeKinetics/MichaelisMenten.lean`, `MassAction.lean` | bibliographic data only |
| J. Monod, J. Wyman, J.-P. Changeux, *On the nature of allosteric transitions: A plausible model*, [J. Mol. Biol. 12, 88 (1965)](https://doi.org/10.1016/S0022-2836%2865%2980285-6) | `StatisticalMechanics/EnzymeKinetics/CooperativeBinding.lean` | bibliographic data only |
| J. J. Hopfield, *Kinetic Proofreading: A New Mechanism for Reducing Errors in Biosynthetic Processes Requiring High Specificity*, [Proc. Natl. Acad. Sci. 71, 4135 (1974)](https://doi.org/10.1073/pnas.71.10.4135) | `StatisticalMechanics/EnzymeKinetics/Proofreading.lean` | bibliographic data only |
| M. J. Schnitzer, S. M. Block, *Statistical Kinetics of Processive Enzymes*, [Cold Spring Harb. Symp. Quant. Biol. 60, 793 (1995)](https://doi.org/10.1101/sqb.1995.060.01.085) | `StatisticalMechanics/EnzymeKinetics/Randomness.lean` | bibliographic data only |
| H. C. Berg, E. M. Purcell, *Physics of chemoreception*, [Biophys. J. 20, 193 (1977)](https://doi.org/10.1016/S0006-3495%2877%2985544-6) | `StatisticalMechanics/EnzymeKinetics/BergPurcell.lean` | bibliographic data only |
| C. R. Doering, K. V. Sargsyan, L. M. Sander, *Extinction Times for Birth-Death Processes: Exact Results, Continuum Asymptotics, and the Failure of the Fokker–Planck Approximation*, [Multiscale Model. Simul. 3, 283 (2005)](https://doi.org/10.1137/030602800) | The time to switch and the diffusion approximation: `StatisticalMechanics/RareSwitches/` | bibliographic data only |
| F. Schlögl, *Chemical reaction models for non-equilibrium phase transitions*, [Z. Phys. 253, 147 (1972)](https://doi.org/10.1007/BF01379769) | `StatisticalMechanics/RareSwitches/Schlogl.lean` | bibliographic data only |
| P. A. P. Moran, *Random processes in genetics*, [Math. Proc. Camb. Philos. Soc. 54, 60 (1958)](https://doi.org/10.1017/S0305004100033193); M. Kimura, *Evolutionary Rate at the Molecular Level*, [Nature 217, 624 (1968)](https://doi.org/10.1038/217624a0) | `StatisticalMechanics/Evolution/Moran.lean` | bibliographic data only |
| P. D. Taylor, L. B. Jonker, *Evolutionary stable strategies and game dynamics*, [Math. Biosci. 40, 145 (1978)](https://doi.org/10.1016/0025-5564%2878%2990077-9) | `StatisticalMechanics/Evolution/Replicator.lean`, `StableStrategies.lean` | bibliographic data only |
| A. J. Lotka, *Analytical Note on Certain Rhythmic Relations in Organic Systems*, [Proc. Natl. Acad. Sci. 6, 410 (1920)](https://doi.org/10.1073/pnas.6.7.410); V. Volterra, *Fluctuations in the Abundance of a Species considered Mathematically*, [Nature 118, 558 (1926)](https://doi.org/10.1038/118558a0) | `StatisticalMechanics/Evolution/LotkaVolterra.lean`, `Competition.lean` | bibliographic data only |
| M. Eigen, *Selforganization of matter and the evolution of biological macromolecules*, [Naturwissenschaften 58, 465 (1971)](https://doi.org/10.1007/BF00623322) | `StatisticalMechanics/Evolution/Quasispecies.lean` | bibliographic data only |
| S. E. Luria, M. Delbrück, *Mutations of Bacteria from Virus Sensitivity to Virus Resistance*, [Genetics 28, 491 (1943)](https://doi.org/10.1093/genetics/28.6.491); D. E. Lea, C. A. Coulson, *The distribution of the numbers of mutants in bacterial populations*, [J. Genet. 49, 264 (1949)](https://doi.org/10.1007/BF02986080) | `StatisticalMechanics/Evolution/LuriaDelbruck.lean` | bibliographic data only |
| J. F. C. Kingman, *The coalescent*, [Stoch. Process. Appl. 13, 235 (1982)](https://doi.org/10.1016/0304-4149%2882%2990011-4) | `StatisticalMechanics/Evolution/Coalescent.lean` | bibliographic data only |

### Electrons in nanostructures

| Source | Used for | Read |
|---|---|---|
| D. V. Averin, K. K. Likharev, *Coulomb blockade of single-electron tunneling, and coherent oscillations in small tunnel junctions*, [J. Low Temp. Phys. 62, 345 (1986)](https://doi.org/10.1007/BF00683469); T. A. Fulton, G. J. Dolan, *Observation of single-electron charging effects in small tunnel junctions*, [Phys. Rev. Lett. 59, 109 (1987)](https://doi.org/10.1103/PhysRevLett.59.109); C. W. J. Beenakker, *Theory of Coulomb-blockade oscillations in the conductance of a quantum dot*, [Phys. Rev. B 44, 1646 (1991)](https://doi.org/10.1103/PhysRevB.44.1646) | `CondensedMatter/CoulombBlockade/`, `CondensedMatter/QuantumDots/SingleLevel.lean` | bibliographic data only |
| V. Fock, *Bemerkung zur Quantelung des harmonischen Oszillators im Magnetfeld*, [Z. Phys. 47, 446 (1928)](https://doi.org/10.1007/BF01390750); S. Tarucha, D. G. Austing, T. Honda, R. J. van der Hage, L. P. Kouwenhoven, *Shell Filling and Spin Effects in a Few Electron Quantum Dot*, [Phys. Rev. Lett. 77, 3613 (1996)](https://doi.org/10.1103/PhysRevLett.77.3613) | `CondensedMatter/QuantumDots/Fock.lean` | bibliographic data only |
| W. C. Stewart, *Current-voltage characteristics of Josephson junctions*, [Appl. Phys. Lett. 12, 277 (1968)](https://doi.org/10.1063/1.1651991); D. E. McCumber, *Effect of ac Impedance on dc Voltage-Current Characteristics of Superconductor Weak-Link Junctions*, [J. Appl. Phys. 39, 3113 (1968)](https://doi.org/10.1063/1.1656743); S. Shapiro, *Josephson Currents in Superconducting Tunneling: The Effect of Microwaves and Other Observations*, [Phys. Rev. Lett. 11, 80 (1963)](https://doi.org/10.1103/PhysRevLett.11.80) | `CondensedMatter/JosephsonCircuits/{Shunted,Washboard,Shapiro}.lean` | bibliographic data only |
| Y. Nakamura, Yu. A. Pashkin, J. S. Tsai, *Coherent control of macroscopic quantum states in a single-Cooper-pair box*, [Nature 398, 786 (1999)](https://doi.org/10.1038/19718); J. Koch and others, *Charge-insensitive qubit design derived from the Cooper pair box*, [Phys. Rev. A 76, 042319 (2007)](https://doi.org/10.1103/PhysRevA.76.042319); A. Blais, R.-S. Huang, A. Wallraff, S. M. Girvin, R. J. Schoelkopf, *Cavity quantum electrodynamics for superconducting electrical circuits: An architecture for quantum computation*, [Phys. Rev. A 69, 062320 (2004)](https://doi.org/10.1103/PhysRevA.69.062320) | `CondensedMatter/JosephsonCircuits/{CooperPairBox,Transmon,DispersiveReadout}.lean` | bibliographic data only |
| M. Shinada, S. Sugano, *Interband Optical Transitions in Extremely Anisotropic Semiconductors. I. Bound and Unbound Exciton Absorption*, [J. Phys. Soc. Jpn. 21, 1936 (1966)](https://doi.org/10.1143/JPSJ.21.1936) | `CondensedMatter/Excitons/{CentreOfMass,PlanarExciton}.lean` | bibliographic data only |
| J. Frenkel, *On the Transformation of light into Heat in Solids. I*, [Phys. Rev. 37, 17 (1931)](https://doi.org/10.1103/PhysRev.37.17); M. Kasha, *Energy Transfer Mechanisms and the Molecular Exciton Model for Molecular Aggregates*, [Radiat. Res. 20, 55 (1963)](https://doi.org/10.2307/3571331); Th. Förster, *Zwischenmolekulare Energiewanderung und Fluoreszenz*, [Ann. Phys. 437, 55 (1948)](https://doi.org/10.1002/andp.19484370105) | `CondensedMatter/Excitons/{FrenkelRing,Forster}.lean` | bibliographic data only |
| C. Weisbuch, M. Nishioka, A. Ishikawa, Y. Arakawa, *Observation of the coupled exciton-photon mode splitting in a semiconductor quantum microcavity*, [Phys. Rev. Lett. 69, 3314 (1992)](https://doi.org/10.1103/PhysRevLett.69.3314) | `CondensedMatter/Excitons/Polariton.lean` | bibliographic data only |
| M. N. Baibich and others, *Giant Magnetoresistance of (001)Fe/(001)Cr Magnetic Superlattices*, [Phys. Rev. Lett. 61, 2472 (1988)](https://doi.org/10.1103/PhysRevLett.61.2472); G. Binasch, P. Grünberg, F. Saurenbach, W. Zinn, *Enhanced magnetoresistance in layered magnetic structures with antiferromagnetic interlayer exchange*, [Phys. Rev. B 39, 4828 (1989)](https://doi.org/10.1103/PhysRevB.39.4828); M. Julliere, *Tunneling between ferromagnetic films*, [Phys. Lett. A 54, 225 (1975)](https://doi.org/10.1016/0375-9601%2875%2990174-7) | `CondensedMatter/Spintronics/Magnetoresistance.lean` | bibliographic data only |
| T. Valet, A. Fert, *Theory of the perpendicular magnetoresistance in magnetic multilayers*, [Phys. Rev. B 48, 7099 (1993)](https://doi.org/10.1103/PhysRevB.48.7099); G. Schmidt, D. Ferrand, L. W. Molenkamp, A. T. Filip, B. J. van Wees, *Fundamental obstacle for electrical spin injection from a ferromagnetic metal into a diffusive semiconductor*, [Phys. Rev. B 62, R4790 (2000)](https://doi.org/10.1103/PhysRevB.62.R4790) | `CondensedMatter/Spintronics/SpinDiffusion.lean` | bibliographic data only |
| Yu. A. Bychkov, E. I. Rashba, *Oscillatory effects and the magnetic susceptibility of carriers in inversion layers*, [J. Phys. C 17, 6039 (1984)](https://doi.org/10.1088/0022-3719/17/33/015); S. Datta, B. Das, *Electronic analog of the electro-optic modulator*, [Appl. Phys. Lett. 56, 665 (1990)](https://doi.org/10.1063/1.102730) | `CondensedMatter/Spintronics/Rashba.lean` | bibliographic data only |

### Beta decay, fission, pairing and fusion

| Source | Used for | Read |
|---|---|---|
| E. Fermi, *Versuch einer Theorie der β-Strahlen. I*, [Z. Phys. 88, 161 (1934)](https://doi.org/10.1007/BF01351864); F. N. D. Kurie, J. R. Richardson, H. C. Paxton, *The Radiations Emitted from Artificially Produced Radioactive Substances. I*, [Phys. Rev. 49, 368 (1936)](https://doi.org/10.1103/PhysRev.49.368) | `NuclearPhysics/BetaDecay/{Spectrum,Kurie}.lean` | bibliographic data only |
| T. D. Lee, C. N. Yang, *Question of Parity Conservation in Weak Interactions*, [Phys. Rev. 104, 254 (1956)](https://doi.org/10.1103/PhysRev.104.254); C. S. Wu, E. Ambler, R. W. Hayward, D. D. Hoppes, R. P. Hudson, *Experimental Test of Parity Conservation in Beta Decay*, [Phys. Rev. 105, 1413 (1957)](https://doi.org/10.1103/PhysRev.105.1413); J. D. Jackson, S. B. Treiman, H. W. Wyld, *Possible Tests of Time Reversal Invariance in Beta Decay*, [Phys. Rev. 106, 517 (1957)](https://doi.org/10.1103/PhysRev.106.517) | `NuclearPhysics/BetaDecay/{Correlations,Parity}.lean` | bibliographic data only |
| W. H. Furry, *On Transition Probabilities in Double Beta-Disintegration*, [Phys. Rev. 56, 1184 (1939)](https://doi.org/10.1103/PhysRev.56.1184); H. Primakoff, S. P. Rosen, *Double beta decay*, [Rep. Prog. Phys. 22, 121 (1959)](https://doi.org/10.1088/0034-4885/22/1/305); W. Rodejohann, *Neutrino-less double beta decay and particle physics*, [Int. J. Mod. Phys. E 20, 1833 (2011)](https://doi.org/10.1142/S0218301311020186) | `NuclearPhysics/DoubleBeta/` | bibliographic data only |
| N. Bohr, J. A. Wheeler, *The Mechanism of Nuclear Fission*, [Phys. Rev. 56, 426 (1939)](https://doi.org/10.1103/PhysRev.56.426) | Deformed drops: `NuclearPhysics/Fission/` | bibliographic data only |
| R. Peierls, *Critical conditions in neutron multiplication*, [Proc. Camb. Phil. Soc. 35, 610 (1939)](https://doi.org/10.1017/S030500410002137X) | `NuclearPhysics/ChainReactions/{CriticalSize,CriticalCube}.lean` | bibliographic data only |
| G. Racah, *Theory of Complex Spectra. III*, [Phys. Rev. 63, 367 (1943)](https://doi.org/10.1103/PhysRev.63.367); A. K. Kerman, *Pairing forces and nuclear collective motion*, [Ann. Phys. 12, 300 (1961)](https://doi.org/10.1016/0003-4916%2861%2990008-2) | `NuclearPhysics/Pairing/` | bibliographic data only |
| R. d'E. Atkinson, F. G. Houtermans, *Zur Frage der Aufbaumöglichkeit der Elemente in Sternen*, [Z. Phys. 54, 656 (1929)](https://doi.org/10.1007/BF01341595); G. Gamow, E. Teller, *The Rate of Selective Thermonuclear Reactions*, [Phys. Rev. 53, 608 (1938)](https://doi.org/10.1103/PhysRev.53.608); J. D. Lawson, *Some Criteria for a Power Producing Thermonuclear Reactor*, [Proc. Phys. Soc. B 70, 6 (1957)](https://doi.org/10.1088/0370-1301/70/1/303) | `NuclearPhysics/Fusion.lean` | bibliographic data only |
| H. Bateman, *The solution of a system of differential equations occurring in the theory of radioactive transformations*, Proc. Camb. Phil. Soc. 15, 423 (1910) | `NuclearPhysics/DecayChains.lean` | bibliographic data only |

### Frames, packings, granular matter and folded structures

| Source | Used for | Read |
|---|---|---|
| J. C. Maxwell, *On the calculation of the equilibrium and stiffness of frames*, [Phil. Mag. 27, 294 (1864)](https://doi.org/10.1080/14786446408643668); C. R. Calladine, *Buckminster Fuller's "Tensegrity" structures and Clerk Maxwell's rules for the construction of stiff frames*, [Int. J. Solids Struct. 14, 161 (1978)](https://doi.org/10.1016/0020-7683%2878%2990052-5) | `Elasticity/Frames/` | bibliographic data only |
| G. Laman, *On graphs and rigidity of plane skeletal structures*, [J. Eng. Math. 4, 331 (1970)](https://doi.org/10.1007/BF01534980) | `Elasticity/Frames/{Planar,Henneberg}.lean`; the sufficient direction is not proved | bibliographic data only |
| C. L. Kane, T. C. Lubensky, *Topological boundary modes in isostatic lattices*, [Nat. Phys. 10, 39 (2014)](https://doi.org/10.1038/nphys2835) | `Elasticity/TopologicalFrames/`, in one dimension | bibliographic data only |
| B. G. Chen, N. Upadhyaya, V. Vitelli, *Nonlinear conduction via solitons in a topological mechanical insulator*, [Proc. Natl. Acad. Sci. USA 111, 13004 (2014)](https://doi.org/10.1073/pnas.1405969111) | `Elasticity/TopologicalFrames/RotorChain.lean`; the motion of the soliton is not treated | bibliographic data only |
| R. Connelly, *Rigidity of packings*, [Eur. J. Combin. 29, 1862 (2008)](https://doi.org/10.1016/j.ejc.2008.01.009); A. Donev, S. Torquato, F. H. Stillinger, R. Connelly, *Jamming in hard sphere and disk packings*, [J. Appl. Phys. 95, 989 (2004)](https://doi.org/10.1063/1.1633647) | `SoftMatter/Jamming/{Basic,Forces}.lean` | bibliographic data only |
| A. J. Liu, S. R. Nagel, *Jamming is not just cool any more*, [Nature 396, 21 (1998)](https://doi.org/10.1038/23819); C. F. Moukarzel, *Isostatic Phase Transition and Instability in Stiff Granular Materials*, [Phys. Rev. Lett. 81, 1634 (1998)](https://doi.org/10.1103/PhysRevLett.81.1634) | The number of contacts: `SoftMatter/Jamming/Forces.lean` | bibliographic data only |
| S. Feng, M. F. Thorpe, E. Garboczi, *Effective-medium theory of percolation on central-force elastic networks*, [Phys. Rev. B 31, 276 (1985)](https://doi.org/10.1103/PhysRevB.31.276) | The condition of the effective medium as an input: `SoftMatter/Jamming/EffectiveMedium.lean` | bibliographic data only |
| S. McNamara, W. R. Young, *Inelastic collapse and clumping in a one-dimensional granular medium*, [Phys. Fluids A 4, 496 (1992)](https://doi.org/10.1063/1.858323); P. K. Haff, *Grain flow as a fluid-mechanical phenomenon*, [J. Fluid Mech. 134, 401 (1983)](https://doi.org/10.1017/S0022112083003419) | `SoftMatter/Granular/{Collapse,Collisions}.lean` | bibliographic data only |
| H. A. Janssen, *Versuche über Getreidedruck in Silozellen*, Z. Ver. Dtsch. Ing. 39, 1045 (1895); W. J. M. Rankine, *On the stability of loose earth*, [Phil. Trans. R. Soc. Lond. 147, 9 (1857)](https://doi.org/10.1098/rstl.1857.0003) | `SoftMatter/Granular/{Silo,Coulomb}.lean` | bibliographic data only |
| J. N. Grima, K. E. Evans, *Auxetic behavior from rotating squares*, [J. Mater. Sci. Lett. 19, 1563 (2000)](https://doi.org/10.1023/A:1006781224002); L. J. Gibson, M. F. Ashby, G. S. Schajer, C. I. Robertson, *The mechanics of two-dimensional cellular materials*, [Proc. R. Soc. Lond. A 382, 25 (1982)](https://doi.org/10.1098/rspa.1982.0087) | `Elasticity/FoldedStructures/CellularStructures.lean` | bibliographic data only |
| M. Schenk, S. D. Guest, *Geometry of Miura-folded metamaterials*, [Proc. Natl. Acad. Sci. USA 110, 3276 (2013)](https://doi.org/10.1073/pnas.1217998110) | `Elasticity/FoldedStructures/Miura.lean` | bibliographic data only |

### Soft matter

| Source | Used for | Read |
|---|---|---|
| L. Onsager, *The effects of shape on the interaction of colloidal particles*, [Ann. N.Y. Acad. Sci. 51, 627 (1949)](https://doi.org/10.1111/j.1749-6632.1949.tb27296.x) | Hard rods: `SoftMatter/LiquidCrystals/` | bibliographic data only |
| W. Maier, A. Saupe, *Eine einfache molekulare Theorie des nematischen kristallinflüssigen Zustandes*, [Z. Naturforsch. A 13, 564 (1958)](https://doi.org/10.1515/zna-1958-0716) | The free energy of the nematic phase | bibliographic data only |
| I. Fatkullin, V. Slastikov, *Critical points of the Onsager functional on a sphere*, [Nonlinearity 18, 2565 (2005)](https://doi.org/10.1088/0951-7715/18/6/008) | That all equilibrium states are uniaxial, which is not proved here | bibliographic data only |
| C. W. Oseen, *The theory of liquid crystals*, [Trans. Faraday Soc. 29, 883 (1933)](https://doi.org/10.1039/tf9332900883) | Elastic energy of the director | bibliographic data only |
| V. Fréedericksz, V. Zolina, *Forces causing the orientation of an anisotropic liquid*, [Trans. Faraday Soc. 29, 919 (1933)](https://doi.org/10.1039/tf9332900919) | The transition in a magnetic field | bibliographic data only |
| F. C. Frank, *On the theory of liquid crystals*, [Discuss. Faraday Soc. 25, 19 (1958)](https://doi.org/10.1039/df9582500019) | Elastic energy and defects | bibliographic data only |
| O. Kratky, G. Porod, *Röntgenuntersuchung gelöster Fadenmoleküle*, [Recl. Trav. Chim. Pays-Bas 68, 1106 (1949)](https://doi.org/10.1002/recl.19490681203) | The worm-like chain: `SoftMatter/Polymers/` | bibliographic data only |
| H. M. James, E. Guth, *Theory of the elastic properties of rubber*, [J. Chem. Phys. 11, 455 (1943)](https://doi.org/10.1063/1.1723785) | Chains under a force, rubber | bibliographic data only |
| P. J. Flory, J. Rehner, *Statistical mechanics of cross-linked polymer networks I. Rubberlike elasticity*, [J. Chem. Phys. 11, 512 (1943)](https://doi.org/10.1063/1.1723791) | Rubber | bibliographic data only |
| P. J. Flory, *Thermodynamics of high polymer solutions*, [J. Chem. Phys. 10, 51 (1942)](https://doi.org/10.1063/1.1723621) | Demixing | bibliographic data only |
| M. L. Huggins, *Solutions of long chain compounds*, [J. Chem. Phys. 9, 440 (1941)](https://doi.org/10.1063/1.1750930) | Demixing | bibliographic data only |
| D. Poland, H. A. Scheraga, *Phase transitions in one dimension and the helix–coil transition in polyamino acids*, [J. Chem. Phys. 45, 1456 (1966)](https://doi.org/10.1063/1.1727785) | Melting of DNA | bibliographic data only |
| M. E. Fisher, *Effect of excluded volume on phase transitions in biopolymers*, [J. Chem. Phys. 45, 1469 (1966)](https://doi.org/10.1063/1.1727787) | The exponent of the loops | bibliographic data only |
| Y. Kafri, D. Mukamel, L. Peliti, *Why is the DNA denaturation transition first order?*, [Phys. Rev. Lett. 85, 4988 (2000)](https://doi.org/10.1103/PhysRevLett.85.4988) | The exponent is larger than two, which is not proved here | bibliographic data only |
| S. Asakura, F. Oosawa, *On interaction between two bodies immersed in a solution of macromolecules*, [J. Chem. Phys. 22, 1255 (1954)](https://doi.org/10.1063/1.1740347) | The attraction: `SoftMatter/Colloids/` | bibliographic data only |
| A. Vrij, *Polymers at interfaces and the interactions in colloidal dispersions*, [Pure Appl. Chem. 48, 471 (1976)](https://doi.org/10.1351/pac197648040471) | The same | bibliographic data only |
| M. Dijkstra, J. M. Brader, R. Evans, *Phase behaviour and structure of model colloid–polymer mixtures*, [J. Phys.: Condens. Matter 11, 10079 (1999)](https://doi.org/10.1088/0953-8984/11/50/304) | When the attraction is exactly a sum over pairs | bibliographic data only |
| P. E. Rouse, *A Theory of the Linear Viscoelastic Properties of Dilute Solutions of Coiling Polymers*, [J. Chem. Phys. 21, 1272 (1953)](https://doi.org/10.1063/1.1699180) | `SoftMatter/PolymerDynamics/` | bibliographic data only |
| P. G. de Gennes, *Reptation of a Polymer Chain in the Presence of Fixed Obstacles*, [J. Chem. Phys. 55, 572 (1971)](https://doi.org/10.1063/1.1675789); M. Doi, S. F. Edwards, *Dynamics of concentrated polymer systems. Part 1*, [J. Chem. Soc., Faraday Trans. 2 74, 1789 (1978)](https://doi.org/10.1039/F29787401789) | The tube: `SoftMatter/PolymerDynamics/Reptation.lean` | bibliographic data only |
| J. M. Hammersley, K. W. Morton, *Poor Man's Monte Carlo*, [J. R. Stat. Soc. B 16, 23 (1954)](https://doi.org/10.1111/j.2517-6161.1954.tb00145.x) | The connective constant: `SoftMatter/Polymers/SelfAvoidingWalks.lean` | bibliographic data only |
| P. J. Flory, *The Configuration of Real Polymer Chains*, [J. Chem. Phys. 17, 303 (1949)](https://doi.org/10.1063/1.1747243) | The estimate of the size, in the same file | bibliographic data only |
| P. Debye, E. Hückel, *Zur Theorie der Elektrolyte. I*, Phys. Z. 24, 185 (1923) | `SoftMatter/Electrolytes/DebyeHuckel.lean`, `LimitingLaw.lean` | bibliographic data only |
| G. Gouy, *Sur la constitution de la charge électrique à la surface d'un électrolyte*, [J. Phys. Théor. Appl. 9, 457 (1910)](https://doi.org/10.1051/jphystap:019100090045700); D. L. Chapman, *A contribution to the theory of electrocapillarity*, [Philos. Mag. 25, 475 (1913)](https://doi.org/10.1080/14786440408634187); D. C. Grahame, *The Electrical Double Layer and the Theory of Electrocapillarity*, [Chem. Rev. 41, 441 (1947)](https://doi.org/10.1021/cr60130a002) | `SoftMatter/Electrolytes/GouyChapman.lean`, `CounterionLayer.lean` | bibliographic data only |
| G. S. Manning, *Limiting Laws and Counterion Condensation in Polyelectrolyte Solutions I. Colligative Properties*, [J. Chem. Phys. 51, 924 (1969)](https://doi.org/10.1063/1.1672157) | `SoftMatter/Electrolytes/Condensation.lean` | bibliographic data only |
| H. C. Hamaker, *The London–van der Waals attraction between spherical particles*, [Physica 4, 1058 (1937)](https://doi.org/10.1016/S0031-8914%2837%2980203-7); B. Derjaguin, *Untersuchungen über die Reibung und Adhäsion, IV*, [Kolloid-Z. 69, 155 (1934)](https://doi.org/10.1007/BF01433225) | `SoftMatter/Colloids/VanDerWaals.lean` | bibliographic data only |
| E. J. W. Verwey, *Theory of the Stability of Lyophobic Colloids*, [J. Phys. Colloid Chem. 51, 631 (1947)](https://doi.org/10.1021/j150453a001) | `SoftMatter/Colloids/Stability.lean`, `SoftMatter/Electrolytes/ChargedPlates.lean` | bibliographic data only |
| T. Young, *An essay on the cohesion of fluids*, [Phil. Trans. R. Soc. Lond. 95, 65 (1805)](https://doi.org/10.1098/rstl.1805.0005) | `SoftMatter/LiquidSurfaces/Drops.lean`, `Meniscus.lean` | bibliographic data only |
| Lord Rayleigh, *On the Instability of Jets*, [Proc. Lond. Math. Soc. s1-10, 4 (1878)](https://doi.org/10.1112/plms/s1-10.1.4) | `SoftMatter/LiquidSurfaces/Plateau.lean` | bibliographic data only |

### Problems beyond the present reach

The sources on Yang–Mills theory and the Navier–Stokes equations are linked where they are discussed, in [`ROADMAP.md`](ROADMAP.md).
