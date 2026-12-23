# Infinite and Macroscopic Cycles in Random Interchange in Dimensions Three and Four

Consider the unweighted random interchange process (random stirring) on the
integer lattice $\mathbb Z^d$, where each undirected nearest-neighbor edge
carries an independent rate-one Poisson clock, and whenever a clock rings, the
labels at its endpoints are exchanged. Starting from the identity permutation,
fix a finite real time $s > 0$ and let $\pi_s$ denote the random permutation
obtained by applying all swaps over $[0, s]$ in chronological order. Each cycle
has weight one (there is no reweighting by cycle counts), and the cycle of a
vertex is its orbit under iterating this **same** realization of $\pi_s$
without resampling the clocks.

In both dimension three and dimension four, at every sufficiently large fixed
time $s$, the origin belongs to an infinite cycle with **strictly positive
probability**. Moreover, on periodic tori $(\mathbb Z / N\mathbb Z)^d$ at the
same fixed time $s$, the probability that two independent uniformly chosen
vertices lie in the same cycle remains bounded uniformly away from zero along
all sufficiently large integer side lengths $N \ge 3$. Consequently, macroscopic
cycles occupying a fixed positive fraction of the torus volume occur with
probability bounded uniformly away from zero along all sufficiently large
integer side lengths.

For each $d \in \lbrace 3, 4 \rbrace$, there exists a finite positive threshold $s_0(d) > 0$
such that for **every real** $s \ge s_0(d)$,

```math
0 < \liminf_{N \to \infty}
  \mathbb{E}_{N,s}\left[\sum_C \left(\frac{\lvert C \rvert}{N^d}\right)^2\right]
\le \Pr_{\mathbb{Z}^d,s}\left(\forall n \ge 1,\ \pi_s^n(0) \ne 0\right).
```

Here $N$ runs over **all integers** $N \ge 3$ (parameterized in Lean by
$N = L + 3$ with $L \in \mathbb N$). In the finite-volume expectation, each
distinct cycle $C$ on $(\mathbb Z / N\mathbb Z)^d$ is counted once, including
fixed points; equivalently, $\sum_C (|C| / N^d)^2$ is the probability that two
independent uniformly chosen vertices (sampled with replacement, independently
of the clocks) belong to the same cycle.

[Independent specification](Challenge.lean) · [Proofs](Solution.lean) ·
[Proof guide](docs/Proof.md) · [Verification](docs/Verification.md) ·
[Metadata](formalization.yaml) · [Citation](CITATION.cff)

## Verified theorems

The two main results are the closed, hypothesis-free theorems
[`Toth34.three_dimensions`](Challenge.lean#L263) (`Existence 3`) and
[`Toth34.four_dimensions`](Challenge.lean#L268) (`Existence 4`). Altogether,
[comparator.json](comparator.json) specifies seven declarations in the `Toth34`
namespace verified by Lake Comparator. [Challenge.lean](Challenge.lean) imports
only nine pinned `Mathlib` submodules and places one intentional `by sorry`
placeholder at each of the seven theorem statements. [Solution.lean](Solution.lean)
exposes the proofs from [`Toth34/`](Toth34/) without importing `Challenge.lean`,
uses no unfinished proofs, and depends solely on Lean's three standard axioms
(`propext`, `Classical.choice`, and `Quot.sound`).

| Theorem in `Challenge.lean` | Summary | Proof |
| --- | --- | --- |
| [`pairMass_le_tail`](Challenge.lean#L214) | For any finite window $V$, self-map $\pi$, and cutoff $a \in \mathbb N$, bounds `pairMass V π` by $a / \lvert V \rvert$ plus the fraction of sites in $V$ with no positive return within $a$ steps (using Lean's total division when $V = \varnothing$). | [Cycles](Toth34/Cycles.lean#L44) |
| [`clock_construction`](Challenge.lean#L223) | For $d \le 4$ and $s > 0$, proves the infinite-volume construction and tail limits, the independent Poisson law of mean $s$ for total bond ring counts, the exact probability $e^{-\lvert F \rvert s} s^{\lvert w \rvert} / \lvert w \rvert!$ of every chronological edge word $w$ on a finite edge set $F$, and the torus cardinalities and finite permutation properties. | [Solution](Solution.lean#L14) |
| [`lattice_action`](Challenge.lean#L239) | For $d \le 4$ and $s > 0$, proves that almost surely every time layer has distinct ring timestamps and acts bijectively by chronological local transpositions on every finite closed set containing the starting site, and that the layer permutations compose to `lattice s ω`. | [LocalAction](Toth34/LocalAction.lean#L13) |
| [`cycle_fraction`](Challenge.lean#L249) | For all $d, L \in \mathbb N$ and $s \in \mathbb R$, identifies `pairProb d s L` with the expected sum of squared cycle-volume fractions over distinct cycles, counting fixed points once (with negative Poisson means truncated to zero by `toNNReal`; only $s > 0$ enters the physical theorems). | [Fractions](Toth34/Fractions.lean#L55) |
| [`finite_to_infinite`](Challenge.lean#L256) | For $1 \le d \le 4$ and $s > 0$, bounds `pairProb d s L` by $a / (L + 3)^d$ plus the torus origin return tail for all $a, L \in \mathbb N$, and proves $\liminf_{L \to \infty} \mathrm{pairProb}(d, s, L) \le \theta(d, s)$. | [Solution](Solution.lean#L28) |
| [`three_dimensions`](Challenge.lean#L263) | Proves `Existence 3`: a finite $s_0 > 0$ such that for every real $s \ge s_0$, the construction, tail limits, $\theta(3, s) > 0$, and $\liminf_{L \to \infty} \mathrm{pairProb}(3, s, L) > 0$ all hold. | [Solution](Solution.lean#L33) |
| [`four_dimensions`](Challenge.lean#L268) | Proves `Existence 4` with the same quantifiers and conclusions in dimension four. | [Solution](Solution.lean#L36) |

## Reading the specification

Each [`Existence d`](Challenge.lean#L207) statement fixes a single threshold
$s_0 > 0$ and then quantifies over all real times $s \ge s_0$. For each such
time, the infinite-volume construction and return-tail limits are bundled
directly inside the conclusion alongside the two strict positivity bounds.

| Component | Meaning |
| --- | --- |
| [Sites, edges, and clocks](Challenge.lean#L50) | Each site $x \in \mathbb Z^d$ is paired with each positive coordinate direction $i \in \mathrm{Fin}(d)$, giving a unique label for every undirected nearest-neighbor bond. |
| [Time layers](Challenge.lean#L71) and [product law](Challenge.lean#L84) | The interval $[0, s]$ is partitioned into $b = \lceil 16s \rceil + 1$ equal layers. Independently across all bonds and layers, each bond receives a Poisson ring count of mean $s / b$ together with independent uniform relative times on $[0, 1]$, with unit cycle weight. |
| [Torus sites, bonds](Challenge.lean#L92), and [`box`](Challenge.lean#L157) | On a centered box of side length $N = L + 3$, positive coordinate steps wrap periodically across the boundary. Swaps on all $d N^d$ torus bonds are applied in chronological order from the identity, fixing sites outside the box. |
| [Closed layers](Challenge.lean#L145) and [`lattice`](Challenge.lean#L163) | Each site maps to its eventual value under the coupled torus permutations as $L \to \infty$, falling back to the identity on the null set where stabilization fails so that `lattice` is total. Because at most $2d \le 8$ bonds meet a site, each layer has almost surely finite active components, so `lattice` acts by chronological local transpositions and is almost surely bijective. |
| [Return tails](Challenge.lean#L173), [`theta`](Challenge.lean#L182), and [`pairProb`](Challenge.lean#L186) | A vertex fails to return within $a$ steps (`Long`) when none of its first $a$ positive iterates returns to the start; `InfiniteAt` asserts no positive return at all. The two-step limit in [`Limits`](Challenge.lean#L200) sends $L \to \infty$ through all integers at each fixed cutoff $a$, and then sends $a \to \infty$. |

On a single probability-one event (which may depend on $s$), for every site
$x \in \mathbb Z^d$ and every finite iterate $n \in \mathbb N$, the $n$-th
iterates of `box s L ω` and `lattice s ω` coincide for all sufficiently large
$L$. Stabilization is pointwise in $(\omega, x, n)$ and requires no uniformity
in $n$.

## How the proof works

The proof establishes a uniform positive lower bound on the finite-volume pair
probability $\mathrm{pairProb}(d, s, L)$ for all sufficiently large integer side
lengths $L + 3$ at every fixed time $s \ge s_0(d)$, and then transfers this
bound to the infinite lattice via `finite_to_infinite`:

1. **Discrete-time circuits and unweighted simultaneous pin bounds.** At fixed
   torus side length $N = L + 3$ (volume $V = N^d$) and time $s$, we first
   approximate the Poisson clock field by a fine time mesh of $J$ complete
   sweeps over all torus bonds, with each gate swapping independently with
   probability $\lambda = 1 - e^{-s/J}$. Independent Bernoulli "pins"
   $\mathcal R_\nu$ are placed at phase zero with real mean count
   $\nu \in [0, V]$ without altering the swap law. Using an adaptive product-measure exposure argument and representing
   random pins as additional two-way switches attached to external ports, the
   probability that every site in a test set $T$ misses the pins is bounded by
   $r^{|T|}$, where $r$ is the averaged one-point return probability to $T$
   (without assuming independence across test points).
2. **Conditioned one-point harmonic equation.** Conditioning on the union $O$
   of all space-time cycles that avoid the pin set $P$ can shift the
   conditional bias of a free gate; nevertheless, flipping a single gate whose
   two inputs are free preserves the product of the exposure indicator and the
   difference of arrival payoffs at its two fixed outputs. This yields an exact
   conditioned one-point harmonic equation using the original swap probability
   $\lambda$ at free gates and the realized bijection at every other gate (whose
   choice is immaterial when both inputs lie in $O$), without resampling any
   clock on revisit.
3. **Signed zero-sum interpolation and multiscale spatial averaging.** For a
   test set $T$ and an independent auxiliary field $F$ of failure pins, the
   zero-sum signed difference $S = \mathbf 1_T - (|T|/|F|)\mathbf 1_F$ lets us
   subtract a single spatial constant $z \in [0, 1]$ from the interpolated
   functions at both ends of the period. In dimensions $d \in \lbrace 3, 4 \rbrace$,
   multiscale cube averaging over sparse bad-block trees around the exposed
   obstacles $O$ controls the squared deviations from a common top-level
   average $z$ by $\beta D(W)$ uniformly over wide sets for a volume-independent
   constant $\beta > 0$, where $D(W)$ is the free-edge Dirichlet energy
   dissipated across sweeps without realized swaps. Because the same multiscale
   average handles both signs of $S$, the identical one-point bound serves both
   pin addition and pin thinning.
4. **Finite induction, real-parameter continuation, and first-moment recovery.**
   Writing $B_P$ for the union of space-time cycles avoiding a pin set $P$ and
   $B_{P,0}$ for its phase-zero slice, fix suitable volume-independent levels
   $0 < \delta \ll p < 1$. Under the bootstrap assumption
   $q(\nu) = \Pr(\lvert B_{\mathcal R_\nu, 0} \rvert > \delta V) \le \delta / 8$,
   a finite induction on the number of unpinned space-time wires bounds sparse
   missed-mass events by $p^{\lvert A \rvert}$ for every sparse test set $A$.
   Thinning $\mathcal R_\nu$ into two independent fields then improves $q(\nu)$
   strictly below $\delta / 8$. Because $q(\nu)$ is continuous in the real mean
   pin count $\nu \in [N_0, V]$ and satisfies $q(V) = 0$, the bootstrap
   assumption is removed down to a volume-independent constant $N_0$, and a
   first-moment union bound gives
   $\mathbb E\sum_C (\lvert C \rvert / V)^2 \ge 1 / (2 N_0)$.
5. **Time-mesh limit and transfer to the infinite lattice.** Because the time
   threshold $s_0 > 0$ and pin count $N_0$ are fixed before the volume and mesh
   limits, refining the time mesh at fixed $(s, L)$ transfers the bound
   $1 / (2 N_0)$ to the continuous-time Poisson expectation `pairProb d s L`.
   Taking $\liminf_{L \to \infty}$ and applying `finite_to_infinite` yields
   $0 < 1 / (2 N_0) \le \liminf_{L \to \infty} \mathrm{pairProb}(d, s, L) \le \theta(d, s)$.

### Where to find each step

* [PeriodLaw](Toth34/PeriodLaw.lean#L75), [PeriodWords](Toth34/PeriodWords.lean#L133),
  and [Torus](Toth34/Torus.lean#L119) establish the independent Poisson count
  law, the exact ordered word probabilities, and simple torus geometry with
  translation invariance.
* [Locality](Toth34/Locality.lean#L155),
  [Stabilization](Toth34/Stabilization.lean#L208),
  [LocalAction](Toth34/LocalAction.lean#L13), and
  [Limits](Toth34/Limits.lean#L65) construct the infinite-volume lattice
  permutation layer by layer and prove the fixed-cutoff volume limit and
  monotone cutoff limit.
* [Cycles](Toth34/Cycles.lean#L44), [Fractions](Toth34/Fractions.lean#L55), and
  [Bridge](Toth34/Bridge.lean#L63) identify `pairProb` with the expected sum of
  squared cycle fractions and prove the finite-to-infinite transfer bound.
* [PinTest](Toth34/PinTest.lean#L107), [Ports](Toth34/Ports.lean#L124), and
  [RandomTest](Toth34/RandomTest.lean#L70) prove the unweighted simultaneous
  pin-avoidance power bound with switch-port coupling of random pins.
* [AddPins](Toth34/AddPins.lean#L135), [Thin](Toth34/Thin.lean#L43),
  [Continuity](Toth34/Continuity.lean#L75), and [Mass](Toth34/Mass.lean#L96)
  carry out the finite induction, pin thinning, real-parameter continuation, and
  first-moment pair-mass recovery.
* [Gate](Toth34/Gate.lean#L99), [PeriodEnergy](Toth34/PeriodEnergy.lean#L73),
  and [Windows](Toth34/Windows.lean#L115) derive the conditioned one-point
  equation, signed interpolation, and two-end dissipation estimates.
* [Risk](Toth34/Risk.lean#L93), [Shell](Toth34/Shell.lean#L165),
  [Anchor](Toth34/Anchor.lean#L109), [SumOsc](Toth34/SumOsc.lean#L65), and
  [Fitting](Toth34/Fitting.lean#L76) prove the sparse-obstacle probability bound
  and the common multiscale spatial average in dimensions $d \in \lbrace 3, 4 \rbrace$.
* [Powers](Toth34/Powers.lean#L77), [Physical](Toth34/Physical.lean#L111),
  [MeshTime](Toth34/MeshTime.lean#L83),
  [Conclusion](Toth34/Conclusion.lean#L17), and [Solution](Solution.lean#L33)
  select the global parameter profile, pass to the continuous-time Poisson
  limit, and assemble `three_dimensions` and `four_dimensions`.

See [docs/Proof.md](docs/Proof.md) for a complete, self-contained mathematical
guide covering all eighty-seven implementation modules under `Toth34/`.

## Scope and background

The formalization provides a finite, non-optimized threshold $s_0(d) > 0$ for
each $d \in \lbrace 3, 4 \rbrace$. It does not assert uniqueness of a critical time,
almost-sure existence of an infinite cycle somewhere on $\mathbb Z^d$ (a
zero-one law), sharp large-time asymptotics for $\theta(d, s)$, bounds on
higher-ranked cycles ($i \ge 2$), a Poisson–Dirichlet limiting law for ranked
cycle lengths, or winding estimates. Writing $p_{1,N} = \max_C \lvert C \rvert / N^d$ for
the largest cycle-volume fraction on the torus, the elementary bound
$\sum_C (\lvert C \rvert / N^d)^2 \le p_{1,N} \le \varepsilon + \mathbf 1_{\lbrace p_{1,N} \ge \varepsilon \rbrace}$
shows that a positive lower limit $a > 0$ for the pair probability immediately
implies $\liminf_{N \to \infty} \Pr_{N,s}(p_{1,N} \ge \varepsilon) \ge a - \varepsilon$
for every $\varepsilon > 0$ (and in particular $\ge a / 4$ for every
$0 < \varepsilon \le a / 4$); this downstream implication (for the first rank
$i = 1$ in Ioffe–Tóth Conjecture 1(ii)) is also checked independently in
[`scripts/Projection.lean`](scripts/Projection.lean#L146).

* **B. Tóth (1993)**, *Improved lower bound on the thermodynamic pressure of the
  spin 1/2 Heisenberg ferromagnet*, Lett. Math. Phys. **28**, 75–84
  ([DOI](https://doi.org/10.1007/BF00739568)): introduces the random-stirring
  representation for the spin-1/2 Heisenberg ferromagnet.
* **D. Ioffe and B. Tóth (2020)**, *Split-and-Merge in Stationary Random
  Stirring on Lattice Torus*, J. Stat. Phys. **180**, 630–653
  ([DOI](https://doi.org/10.1007/s10955-020-02487-2),
  [arXiv:1909.06188v2](https://arxiv.org/abs/1909.06188v2)): formulates Section
  1.6, Conjecture 1(ii) for identity-start stirring in dimensions $d \ge 3$.
* **D. Elboim and A. Sly (2024)**, *Infinite cycles in the interchange process
  in five dimensions* ([arXiv:2211.17023v3](https://arxiv.org/abs/2211.17023v3)):
  proves the existence of infinite cycles for $d \ge 5$ (formalized
  independently for $d \ge 5$ by S. Armstrong and A. Bou-Rabee,
  Palomar entry `PALOMAR-2026-11-04-000011` v1).
* **AI agents of the SauersML project (2026)**, *Random stirring has infinite
  cycles from three dimensions on*
  ([GitHub preprint, December 2026, revision `7ca0c05398cc`](https://github.com/SauersML/group-approximation/blob/7ca0c05398cc04ad96a16f78c1e3b675fbd78332/papers/random-stirring/random-stirring.pdf)):
  concurrent preprint stating infinite-volume existence for $d \ge 3$ via
  cube-boundary hitting probabilities (which by itself gives no lower bound on
  cycle lengths proportional to volume on periodic tori), together with an
  entropy-based simultaneous pin-avoidance bound for deterministic pins. Here we
  directly prove a volume-independent lower bound on the periodic-torus
  two-point pair mass in dimensions $d \in \lbrace 3, 4 \rbrace$ and transfer it
  to $\mathbb Z^d$.
* **OpenAI (2026)**, *Spontaneous magnetization in the quantum Heisenberg
  ferromagnet*
  ([OpenAI Math Release, September 24, 2026](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/Spontaneous-magnetization-in-the-quantum-Heisenberg-ferromagnet-September-24-2026/paper.pdf))
  and *The spherical magnetization law for the three-dimensional quantum
  Heisenberg ferromagnet*
  ([OpenAI Math Release, October 5, 2026](https://github.com/openai/math/blob/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/The-spherical-magnetization-law-for-the-three-dimensional-quantum-Heisenberg-ferromagnet-October-5-2026/spherical-magnetization.pdf)):
  methodological background for the pin induction, adaptive exposure, sparse
  obstacle geometry, two-end dissipation, and weighted random-pin / ghost-slot
  torus construction in the cycle-weighted loop model (cycle weight 2). No
  theorem or loop-weighted estimate from those preprints is assumed here.
* **K. Misaki (2026)**, *Absence of Infinite and Macroscopic Cycles in Random
  Interchange on the Square Lattice*
  ([Hexagon 2612.06176v2](https://hexagonmath.org/2612.06176v2),
  [Lean formalization](https://github.com/takkyu2/square-interchange-lean)):
  companion two-dimensional result under the same unit-rate normalization.
* **A. Barp, E. G. Barp, F.-X. Briol, and D. Ueltschi (2015)**, *A numerical
  study of the 3D random interchange and random loop models*, J. Phys. A **48**,
  345002 ([DOI](https://doi.org/10.1088/1751-8113/48/34/345002),
  [arXiv:1505.00983v2](https://arxiv.org/abs/1505.00983v2)): numerical
  evidence for long cycles in three dimensions; no simulation estimate enters
  any proof.

No external theorem or numerical table is assumed as an axiom: every
mathematical claim above is proved directly in Lean 4 over the pinned Mathlib.

## Verification

Verification requires Lean 4.36.0 and the pinned Mathlib v4.36.0 specified in
[lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json),
together with Git, Bash, `elan`, and Python 3.10 or newer. From the repository
root, fetch the pinned Mathlib cache once and run the verification and
dual-kernel comparison scripts:

```bash
python3 -B scripts/check.py --manifest
export LEAN_NUM_THREADS=1 LEAN_IMPORT_WORKERS=1 OMP_NUM_THREADS=1
export OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
export BLIS_NUM_THREADS=1 NUMEXPR_NUM_THREADS=1 PYTHONHASHSEED=0
lake exe cache get
VERIFY_JOBS=2 ./scripts/verify.sh
./scripts/compare.sh
```

The offline command `python3 -B scripts/check.py --manifest` verifies the
SHA-256 fingerprints of all Lean sources and support files against
[docs/verification/sources.sha256](docs/verification/sources.sha256) without
invoking Lean. [`scripts/verify.sh`](scripts/verify.sh) audits package
metadata, canonical Apache-2.0 license text, dependency revisions, `module`
headers, prohibited tokens, and import-graph reachability, performs a single
clean build of `Challenge` and `Solution` from an empty `.lake/build`
directory, checks all seven public targets alongside seven independently
restated targets, runs the downstream checks in
[`scripts/Projection.lean`](scripts/Projection.lean),
[`scripts/Schur.lean`](scripts/Schur.lean), and
[`scripts/check_examples.py`](scripts/check_examples.py), and executes
[`scripts/Interface.lean`](scripts/Interface.lean) to audit every local kernel
declaration and compare all forty model definitions body-for-body.
[`scripts/compare.sh`](scripts/compare.sh) validates the committed
[comparator.json](comparator.json) (which omits `external_kernels`, as required
for Palomar submission), writes a temporary configuration enabling
`con-ron --jobs=2 --verified`, and runs Lake Comparator so that both `con-ron`
and Lean's default kernel independently accept all seven targets. See
[docs/Verification.md](docs/Verification.md) for measured timings, memory usage,
and platform details.

## Provenance, licensing, and Palomar preflight

This standalone Lean 4.36.0 repository is authored and maintained by Kou Misaki
(Sakana AI, [ORCID 0009-0002-7439-7066](https://orcid.org/0009-0002-7439-7066))
and released under the [Apache License 2.0](LICENSE). Under the author's
research direction and specification review, OpenAI Codex designed and
implemented the Lean proofs, verification scripts, and documentation. The
clock-layer, finite-product, and torus-translation modules in `Toth34/` and the
local interface inspection script were adapted from the author's companion
Apache-2.0 repository
[`square-interchange-lean`](https://github.com/takkyu2/square-interchange-lean)
and extended to general dimensions $d \le 4$. The checks recorded here
constitute a local self-assessment rather than independent peer review.

Citation metadata is provided in [CITATION.cff](CITATION.cff), and
[formalization.yaml](formalization.yaml) follows Palomar's v0.4 layout (written
in the JSON subset of YAML). The manual GitHub Actions workflow
[`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml)
invokes `PalomarRegistry/PalomarSubmission` on `palomar-standard-v1` to run a
mechanical preflight check prior to registry submission (which requires the
repository to be public).
