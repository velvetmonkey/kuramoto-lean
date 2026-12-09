# kuramoto-lean: Lean 4 Formalization of Kuramoto Synchronization

[![Lean 4](https://img.shields.io/badge/Lean-4.31.0--rc1-blue)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-971b902-purple)](https://github.com/leanprover-community/mathlib4)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![Proofs](https://img.shields.io/badge/proofs-55%20proved%20%2F%200%20sorry-brightgreen)](Kuramoto)
[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.20468618-blue)](https://doi.org/10.5281/zenodo.20468618)
[![Companion project](https://img.shields.io/badge/companion-flywheel--universe-d4af37)](https://github.com/velvetmonkey/flywheel-universe)
[![Coordination kernel demo](https://img.shields.io/badge/demo-coordination_kernel-4a7fd4)](https://velvetmonkey.github.io/flywheel-universe/coordination-kernel.html)
[![Hebbian Kuramoto demo](https://img.shields.io/badge/demo-hebbian_kuramoto-d4af37)](https://velvetmonkey.github.io/flywheel-universe/hebbian-kuramoto.html)

This Lean 4 / Mathlib library proves finite-N Kuramoto results, from continuous synchronisation to discrete fleet clocks. The source count is 9 theorems in the seven core modules, 14 in `Frontier.lean`, 16 across the two general discrete modules, 7 in `TwoNodeConvergence.lean`, and 9 in `Kuramoto/Detuned.lean` on unequal natural frequencies and local memory. All 55 are proved without `sorry` or `admit`. The approach is geometric on T^N, distinct from the Ott-Antonsen manifold approach in taejun-song/kuramoto-lean.

This repo is the formal proof spine for the companion project [flywheel-universe](https://github.com/velvetmonkey/flywheel-universe), which studies budgeted Hebbian Kuramoto dynamics for Max-Cut under coupling-resource constraints. Two live browser demos accompany the proofs:

- **[Coordination kernel](https://velvetmonkey.github.io/flywheel-universe/coordination-kernel.html)** — proof-linked to this repo's headline theorem `floor_coupling_convergence_to_synchrony`. Cut the coupling floor and watch the guarantee go silent: a live witness that the theorem promises exactly what it claims, no more.
- **[Hebbian Kuramoto](https://velvetmonkey.github.io/flywheel-universe/hebbian-kuramoto.html)** — budgeted Hebbian Kuramoto synchronisation across several graph topologies, the Max-Cut companion dynamics.

## Headline results

Two machine-checked convergence-to-synchrony theorems, both `sorry`-free with axiom footprint `{propext, Classical.choice, Quot.sound}`:

- **`floor_coupling_convergence_to_synchrony`** (the general result). For *any* symmetric coupling matrix with a uniform positive off-diagonal floor (`W_ij ≥ w_min > 0` for `i ≠ j`), with `K > 0`, `N ≥ 2`, from any open-semicircle initial configuration (`|θ_a(0) − θ_b(0)| < π`), the order-parameter norm `‖R(θ(t))‖` converges to 1. Not just the complete graph: every uniformly-floored symmetric network.
- **`allToAll_convergence_to_synchrony`** (the complete-graph case), now also recovered as the `w_min = 1` corollary of the floor theorem (`allToAll_convergence_to_synchrony'`).

Both theorems are **precisely scoped by their hypotheses, and neither is a general Kuramoto synchronisation claim.** Indefinite coupling, coupling without a uniform floor, or initial data outside an open semicircle fall outside what is proved; the library is silent there, by design.

The full library is **55 theorem statements, all machine-checked `sorry`-free, `admit`-free, with no new axioms**. This is an exact source count on this branch: count only lines beginning `theorem ` in tracked `*.lean` files, excluding paths in `test`/`tests` and `example`/`examples` directories; lemmas and private declarations do not count. From a fresh clone, run:

```sh
git ls-files '*.lean' | awk '!/(^|\/)[Tt]ests?\// && !/(^|\/)[Ee]xamples?\//' | xargs -r grep -h -E '^theorem ' | wc -l
```

## Discrete fleet-clock: coordinator-free bounded skew

The convergence theorems above are continuous-time. `Kuramoto/Discrete.lean` proves the **discrete-time** result a real fleet of gossiping nodes actually needs: a fixed-step (Euler) update of the *same* weighted vector field keeps the fleet's phase **skew bounded, for all time, with no coordinator**.

- **`discreteFlow_bounded_skew`** — from any open-half-circle start (`diameter θ₀ < π`), under an explicit step bound `h·K·rowSum ≤ 1`, the phase skew never grows: `∀ k, diameter (discreteFlow … k) ≤ diameter θ₀`. Bounded below `π` for all discrete time, coordinator-free.
- **`discreteStep_diam_le`** — the per-step invariance lemma underneath it. The step bound is load-bearing: it is exactly what stops a rising non-extremal node from overshooting the current maximum.
- **`fleet_clock_two_nodes_bounded_skew`** — a concrete runnable `N = 2` all-to-all witness (`K = h = 1`), exercising the step bound at equality.

**Convergence, not just confinement (`Kuramoto/DiscreteConvergence.lean`).** For `N ≥ 3` and `0 < h`, the skew does not merely stay bounded, it **contracts to zero geometrically**: `discreteFlow_tendsto_zero` proves `diameter → 0` (the fleet reaches a common phase, coordinator-free), and `discreteStep_diam_contract` gives the per-step factor. The method rewrites one nonlinear step as a state-dependent **stochastic averaging** `θ(k+1) = P(θ)·θ` and applies the **Dobrushin ergodicity coefficient** — this dissolves the two barriers the continuous proof left open (the changing extremal pair, handled by bounding all pairs at once; and any Barbalat-style summability, unneeded because the contraction factor is a positive *constant*). The factor `1 − (N−2)·h·K·w_min·sinc(D₀)` is *proven* to lie in `(0,1)`, not assumed.

**Honest scope.** The general geometric convergence theorem requires `N ≥ 3`, `0 < h`. At `N = 2` its factor is exactly `0`, and the non-strict row-budget bound alone gives confinement. For two unit-coupled nodes, `two_node_flow_tendsto_zero` proves convergence under the stronger bound `hK ≤ 1/2` and an open-half-circle start. The `h = 0` case does not converge from positive skew.

Paired with [crdt-lean](https://github.com/velvetmonkey/crdt-lean)'s Strong Eventual Consistency (replicas agree on *state*, the "what"), this bounded-skew result is the "when" half of a machine-verified, coordination-free fleet clock: the spine of a trustless epoch/TTL clock for distributed systems, and the same shape that underlies swarm coordination in controlled software fleets. Axiom footprint `{propext, Classical.choice, Quot.sound}`, inline `#print axioms` pins, no `native_decide`, no `sorry`.

## Unequal drifts and local memory

`Kuramoto/Detuned.lean` adds natural frequencies `ω` to the discrete step without changing the homogeneous model. A locked state advances every phase by `h·Ω`. If `h ≠ 0`, `K > 0`, every weight is nonnegative, and each off-diagonal row sum is at most `R > 0`, `detuned_locked_diameter_ge` proves `diameter θ ≥ (max ω − min ω)/(2KR)`. This is the textbook Kuramoto drift floor for a **memoryless locked state**. A two-node locked witness with frequencies `(-1/2, 1/2)` and phases `(0, π/6)` has off-diagonal row sum 1, so its diameter `π/6` is within 5% of the certified floor `1/2`.

The local memory protocol stores one drift estimate `νᵢ` per node. It updates `θᵢ` using `ωᵢ − νᵢ + K·cᵢ` and updates `νᵢ` using `−γK·cᵢ`, where `cᵢ = Σⱼ Wᵢⱼ sin(θⱼ − θᵢ)` uses neighbour phases. For any `ω`, `memory_locked_exists` gives a zero-skew locked state with `νᵢ = ωᵢ − Ω`. If `h ≠ 0`, `γ ≠ 0`, `K > 0`, all off-diagonal weights have a positive floor (a complete graph), and `diameter θ < π`, `memory_locked_diameter_zero` proves **every** locked memory state has zero skew. `memory_separation` pairs these statements when `max ω − min ω > 0`.

This is an **equilibrium-level separation**, not a convergence theorem. The common locked rate `Ω` is not selected by the local update, and zero-skew locked states exist at every rate. The memory protocol has no proved trajectory convergence or robustness guarantee here. The homogeneous convergence result above does not cover unequal natural frequencies.

## Paper

**kuramoto-lean: A Lean 4 Library for Finite-N Kuramoto Synchronisation Dynamics**  
Ben Cassie (2026). Zenodo.  
Latest version (all versions): https://doi.org/10.5281/zenodo.20468618  
This release (v5): https://doi.org/10.5281/zenodo.22096792

## Changelog

### Unreleased (2026-12-08) — unequal drifts and local memory

Adds `Kuramoto/Detuned.lean` with 9 proved theorems: an off-diagonal row-sum drift floor for locked memoryless states, zero-skew memory equilibria, a two-node witness and a control showing why lockedness matters. These are equilibrium results; convergence of the memory protocol is open. The source count is 48 theorems.

### Development snapshot (2026-07-11) — discrete fleet-clock + convergence

Adds `Kuramoto/Discrete.lean` and `Kuramoto/DiscreteConvergence.lean`, the discrete-time line (not yet in the Zenodo paper; paper stays at 29). At this snapshot, the repo carried **39** machine-checked theorem statements under the source-count rule above, `sorry`-free, `admit`-free, footprint `{propext, Classical.choice, Quot.sound}`.

- `discreteStep_diam_le` / `discreteFlow_bounded_skew`: a fixed-step (Euler) update of the weighted vector field keeps the phase skew non-increasing, hence bounded below `π` for all time, coordinator-free, under the step bound `h·K·rowSum ≤ 1`.
- `fleet_clock_two_nodes_bounded_skew`: runnable `N = 2` witness at the step boundary.
- `discreteStep_diam_contract` / `discreteFlow_tendsto_zero`: for `N ≥ 3`, `0 < h`, the skew contracts to zero geometrically (`diameter → 0`), via a stochastic-averaging reformulation and the Dobrushin ergodicity coefficient. Contraction factor proven in `(0,1)`.
- The general contraction factor applies to `N ≥ 3`. The separate two-node theorem uses a stronger step bound.

### v3 (2026-07-10)

Adds the library's most general convergence result and recovers the earlier one as a corollary. Now **29/29 theorem statements** machine-checked `sorry`-free, `admit`-free, with no new axioms (`{propext, Classical.choice, Quot.sound}`).

- `floor_coupling_convergence_to_synchrony`: convergence to synchrony for any symmetric coupling with a uniform positive off-diagonal floor (`W_ij ≥ w_min > 0`, `i ≠ j`), generalising all-to-all coupling. From open-semicircle initial data, `‖R‖ → 1`.
- `allToAll_convergence_to_synchrony'`: the all-to-all theorem re-derived as the `w_min = 1` special case of the floor result.
- Supporting frontier lemmas proved directly: `semicircle_preserved_uniform_floor`, `phase_diffs_tend_to_zero_floor`, `floor_strict_extremal_contraction`, `floorF_min_ge_Ksin`.
- Frontier module now carries **15** fully-proved statements (was 13): 14 public theorems plus one public lemma under the v3 counting rule. The current source-count rule above counts only the 14 `theorem` lines. Paper updated (Zenodo v3, `10.5281/zenodo.21300158`).

### v2.0.0 (2026-06-09)

Closes the library's last open theorem. The library is now **27/27 theorem statements machine-checked sorry-free**, admit-free, with no new axioms (axiom footprint `{propext, Classical.choice, Quot.sound}`).

- `allToAll_convergence_to_synchrony` is now fully proved: from any open-semicircle initial condition (`|θ_a(0) − θ_b(0)| < π`), the order-parameter norm converges to 1 under all-to-all coupling, `K > 0`, `N ≥ 2`.
- New supporting lemmas: a Lipschitz-form Barbalat lemma (`barbalat_of_nonneg_lipschitz`), uniform semicircle confinement (`semicircle_preserved` / `semicircle_preserved_uniform`), a phase-diameter squeeze (`phase_diffs_tend_to_zero`), and an analysis core (`diam_tendsto_zero_of_sin_tendsto_zero`).
- Paper updated: new Section 2.8 (`Frontier.lean`) describing the four-part convergence proof; abstract, artifact, and limitations sections corrected.
- Lean v4.31.0-rc1, Mathlib `971b902`. Builds clean with `lake build`.

In v1 the frontier convergence theorem was a documented `sorry` gap; that gap is now closed.

## Background

The Kuramoto model describes N coupled oscillators whose phases evolve under mutual interaction. Originally proposed to model biological synchrony, it appears in power grid stability, distributed clocks, neural dynamics, and AI training. The model's key property is that coupling drives phases toward agreement; when coupling strength exceeds a critical threshold, global synchronisation emerges. This library formalises the mathematical foundations of that synchronisation, making the claims machine-checkable rather than proof-sketch-dependent.

## Why formal verification

A Lean 4 proof with zero sorry, zero admit, and zero new axioms is a machine-checked guarantee, not a human-readable argument. Every theorem in the core library and all 14 frontier theorems meet that standard. Every lemma name is verified to exist in the Mathlib version pinned in `lean-toolchain` before use, so the proved results cannot silently depend on incorrect API assumptions or plausible-but-wrong algebraic steps. As of 2026-06-09 the previously documented gap at `allToAll_convergence_to_synchrony` is closed; the library is fully sorry-free, with axiom footprint `{propext, Classical.choice, Quot.sound}`.

## Proof discipline

All proofs were developed using an explicit API verification step: every Mathlib lemma name was `#check`ed against the pinned Mathlib commit before appearing in a proof. Names that failed `#check` were reported and not used. This prevents the most common failure mode in AI-assisted Lean development: hallucinated API names that compile locally against a wrong version.

## Results

Summary: under the source-count rule above, the seven core modules contain 9 theorem statements; `Kuramoto/Frontier.lean` contains 14; `Kuramoto/Discrete.lean` contains 4; `Kuramoto/DiscreteConvergence.lean` contains 12; `Kuramoto/TwoNodeConvergence.lean` contains 7; and `Kuramoto/Detuned.lean` contains 9. Total coverage is 55 theorem statements, all proved without `sorry` or `admit`, with axiom footprint `{propext, Classical.choice, Quot.sound}`. The frontier includes continuous convergence to synchrony, the discrete modules prove fleet-clock confinement and contraction, and the detuned module proves an equilibrium-level separation between memoryless and local-memory locked states.

- `Kuramoto/OrderParameter.lean`: The Kuramoto order parameter satisfies `‖kuramotoR N θ‖ ≤ 1` for any positive number of oscillators and any phase configuration.

  ```lean
  theorem kuramotoR_norm_le_one (N : ℕ) (hN : 0 < N) (θ : Fin N → ℝ) :
      ‖kuramotoR N θ‖ ≤ 1
  ```

- `Kuramoto/GradientFlow.lean`: The uniform Kuramoto vector field is the negative gradient of the Kuramoto potential `V`; equivalently, each component satisfies `kuramotoF K N i θ = -(∂V/∂θ i)`.

  ```lean
  theorem kuramoto_gradient_identity
      (K : ℝ) (N : ℕ) (hN : 0 < N) (hK : 0 < K)
      (θ : Fin N → ℝ) (i : Fin N) :
      kuramotoF K N i θ =
        -(deriv (fun x => kuramotoV K N (Function.update θ i x)) (θ i))
  ```

- `Kuramoto/Contraction.lean`: Three contraction results: the `N = 2` relative velocity identity, `N = 2` pairwise contraction when the phase gap lies in `(0, π)`, and a general-N direct-coupling contraction theorem showing that a positive symmetric pair coupling pushes a pair together when the gap lies in `(0, π)`.

  ```lean
  lemma kuramoto_relative_velocity
      (K : ℝ) (θ : Fin 2 → ℝ) :
      kuramotoF K 2 0 θ - kuramotoF K 2 1 θ =
        -K * Real.sin (θ 0 - θ 1)

  theorem kuramoto_pairwise_contraction
      (K : ℝ) (hK : 0 < K) (θ : Fin 2 → ℝ)
      (hgap : 0 < θ 0 - θ 1) (hpi : θ 0 - θ 1 < Real.pi) :
      kuramotoF K 2 0 θ < kuramotoF K 2 1 θ

  theorem kuramoto_coupling_contraction
      (K : ℝ) (hK : 0 < K)
      (N : ℕ) (W : Fin N → Fin N → ℝ) (hW : ∀ i j, W i j = W j i)
      (θ : Fin N → ℝ) (i j : Fin N)
      (hWpos : 0 < W i j)
      (hgap : 0 < θ i - θ j) (hpi : θ i - θ j < Real.pi) :
      K * W i j * Real.sin (θ j - θ i)
        - K * W j i * Real.sin (θ i - θ j) < 0
  ```

- `Kuramoto/Weighted.lean`: Weighted Kuramoto dynamics with symmetric coupling. It proves the weighted gradient identity, a symmetry cancellation lemma, and algebraic Lyapunov descent: the weighted system moves downhill in its potential without invoking ODE trajectory theory.

  ```lean
  lemma weighted_gradient_identity

  lemma weightedKuramotoV_symm_cancel

  theorem weighted_lyapunov_descent
  ```

- `Kuramoto/Hebbian.lean`: Hebbian phase-plus-weight dynamics. It proves the Hebbian weight gradient identity, the phase gradient identity for the joint Lyapunov function, and joint algebraic Lyapunov descent. This formally closes the centrepiece no-ODE descent claim of the Budgeted Hebbian Kuramoto Max-Cut paper.

  ```lean
  theorem hebbian_weight_gradient_identity

  theorem hebbian_phase_gradient_identity

  theorem hebbian_joint_lyapunov_descent
  ```

- `Kuramoto/Connections.lean`: Connects the Hebbian and weighted formulations. It proves that the Hebbian Lyapunov function reduces to the weighted Kuramoto potential when `lam = 0`, and that each Hebbian weight entry has positive second derivative when `lam > 0`.

  ```lean
  lemma hebbianL_zero_lam_eq_weighted

  lemma hebbianL_convex_weight_entry
  ```

- `Kuramoto/WitnessGeometry.lean`: A small witness-geometry toy theorem proving that unequal quadratic curvatures give unequal restoring-force magnitudes at equal distance from the minimum.

  ```lean
  theorem barrier_asymmetry_direct
  ```

- `Kuramoto/Frontier.lean`: Frontier results generated by Aristotle. It extends the library with ODE existence and uniqueness via Picard-Lindelof, Lyapunov stability along trajectories, semicircle extremal contraction, phase-diameter non-expansion, synchrony characterisation, a Lyapunov lower bound, full all-to-all convergence to synchrony, and the more general floor-coupling convergence to synchrony for any uniformly-floored symmetric network. It contains 14 theorem statements, all fully proved (zero sorry).

  ```lean
  theorem kuramotoVectorField_contDiff
  theorem kuramotoVectorField_locallyLipschitz
  theorem kuramoto_ode_exists
  theorem kuramoto_ode_unique
  theorem lyapunov_derivative_eq
  theorem lyapunov_derivative_nonpos
  theorem lyapunov_nonincreasing_along_trajectory
  theorem semicircle_extremal_contraction
  lemma sin_nonneg_of_phase_between
  theorem extremal_gap_derivative_nonpos
  theorem kuramotoR_norm_eq_one_at_synchrony
  theorem weightedKuramotoV_bounded_below
  theorem allToAll_convergence_to_synchrony      -- fully proved (2026-06-09)
  theorem floor_coupling_convergence_to_synchrony -- general uniform-floor coupling (2026-07-10)
  theorem allToAll_convergence_to_synchrony'      -- all-to-all as the w_min = 1 corollary
  ```

  `allToAll_convergence_to_synchrony` is now fully proved (closed 2026-06-09). Rather than wait for Mathlib's `Flow`/`OmegaLimit`/invariance-principle infrastructure, the convergence argument was built directly from: a Lipschitz-form Barbalat lemma (`barbalat_of_nonneg_lipschitz`) turning algebraic Lyapunov descent `V' = -∑ Fᵢ²` into `∑ Fᵢ² → 0`; uniform semicircle confinement (`semicircle_preserved`, exposed via `semicircle_preserved_uniform`) giving a single `C < π` bound on the phase diameter for all forward time; and a phase-diameter squeeze (`phase_diffs_tend_to_zero`) that bounds `K·sin(D t) ≤ ∑ |Fᵢ| → 0` and then applies the analysis core `diam_tendsto_zero_of_sin_tendsto_zero` (`sin(D) → 0` with `D ∈ [0, C], C < π` forces `D → 0`). The whole theorem is axiom-clean: `{propext, Classical.choice, Quot.sound}`.

  The floor-coupling generalisation (`floor_coupling_convergence_to_synchrony`) reuses this architecture with a uniform-floor variant of each step (`semicircle_preserved_uniform_floor`, `phase_diffs_tend_to_zero_floor`, `floorF_min_ge_Ksin`, `floor_strict_extremal_contraction`), replacing the all-to-all mean-field bound with the weaker `W_ij ≥ w_min > 0` floor. All-to-all is then recovered as the `w_min = 1` corollary (`allToAll_convergence_to_synchrony'`); the axiom footprint is identical and pinned in-file via `#print axioms`.

- `Kuramoto/Discrete.lean`: Four theorems establish per-step skew confinement and its all-time fleet-clock consequence, including a two-node witness under the explicit step bound.

- `Kuramoto/DiscreteConvergence.lean`: Twelve theorems establish geometric skew contraction and convergence for `N ≥ 3` with a positive step size.

- `Kuramoto/TwoNodeConvergence.lean`: Seven theorems establish geometric skew contraction and convergence for two unit-coupled nodes when `0 < h`, `0 < K`, `hK ≤ 1/2`, and the initial diameter is below `π`.

- `Kuramoto/Detuned.lean`: Nine theorems compare locked states with unequal natural frequencies. Memoryless locked states obey the off-diagonal row-sum drift floor; a local memory protocol has zero-skew locked states, and every open-half-circle memory locked state has zero skew. The two-node witness and negative control exercise the bound and lockedness hypothesis. These are equilibrium statements, not convergence claims.

## Connections

- This library supports [flywheel-universe](https://github.com/velvetmonkey/flywheel-universe) and the Budgeted Hebbian Kuramoto Max-Cut paper: <https://doi.org/10.5281/zenodo.20469680>.
- In witness-theory terms, the gradient identities formalise observer-like coherence emerging from local gradient dynamics: local phase and weight updates jointly descend a shared Lyapunov landscape.

## Companion project: flywheel-universe

[flywheel-universe](https://github.com/velvetmonkey/flywheel-universe) is the experimental and conceptual companion to this proof library. It studies budgeted Hebbian Kuramoto dynamics with fixed sparsity support, symmetric weights, and symmetric-Frobenius projection: a constrained control/calibration algorithm for oscillator-based Ising-machine style systems. The original contribution is not a claim to beat classical Max-Cut solvers; it is the identification and testing of a joint phase-plus-weight descent mechanism under physical coupling-budget constraints, especially under amplitude heterogeneity.

This Lean repo makes the central mathematical spine of that project machine-checkable. `Weighted.lean`, `Hebbian.lean`, and `Connections.lean` prove that the weighted and Hebbian systems are negative-gradient/descent systems for explicit potentials, and that the joint phase-plus-weight Hebbian update descends the Lyapunov function algebraically without ODE machinery. `Frontier.lean` pushes beyond the core into ODE existence, Lyapunov trajectory identities, phase-diameter contraction, and full all-to-all convergence to synchrony. In short: flywheel-universe supplies the model, experiments, and demo; this repo supplies the formal proof core.

Useful links:

- Project repo: <https://github.com/velvetmonkey/flywheel-universe>
- Coordination kernel demo (proof-linked to `floor_coupling_convergence_to_synchrony`): <https://velvetmonkey.github.io/flywheel-universe/coordination-kernel.html> ([source](https://github.com/velvetmonkey/flywheel-universe/blob/main/demos/coordination-kernel.html))
- Hebbian Kuramoto demo: <https://velvetmonkey.github.io/flywheel-universe/hebbian-kuramoto.html> ([source](https://github.com/velvetmonkey/flywheel-universe/blob/main/demos/hebbian-kuramoto.html))
- Zenodo paper: <https://doi.org/10.5281/zenodo.20469680>

## Related work

- `taejun-song/kuramoto-lean`: comprehensive Lean 4 formalisation via the Ott-Antonsen manifold; it studies the continuum-limit approach, while this library focuses on finite-N geometric and Lyapunov identities.
- `facebookresearch/atlas-lean`: ATLAS autoformalized textbook library; its `FourierAnalysis` module provides AddCircle scaffolding used in early exploration.
- [`velvetmonkey/flywheel-universe`](https://github.com/velvetmonkey/flywheel-universe): Budgeted Hebbian Kuramoto dynamics for Max-Cut; the `Hebbian.lean` and `Connections.lean` modules here formally close the centrepiece descent claim of the companion paper. See the [Hebbian Kuramoto demo](https://velvetmonkey.github.io/flywheel-universe/hebbian-kuramoto.html).
- [`velvetmonkey/gradient-descent-lean`](https://github.com/velvetmonkey/gradient-descent-lean): companion Lean 4 library formalising gradient descent convergence for smooth convex optimisation -- O(1/k) and geometric rates, 18 theorems, zero sorry. Zenodo: <https://doi.org/10.5281/zenodo.20472996>.
- Zenodo paper: <https://doi.org/10.5281/zenodo.20468618>

## Acknowledgements

Proofs in this library were generated using [Aristotle](https://aristotle.harmonic.fun), an AI proof assistant for Lean 4 and Mathlib. The proof discipline -- zero sorry, every Mathlib lemma name `#check`ed before use -- was specified by the author and enforced by the Lean type checker.

## Cite this library

Use the Zenodo record for the paper: <https://doi.org/10.5281/zenodo.20468618>.

## Build

```bash
# Requires elan / Lean 4
git clone https://github.com/velvetmonkey/kuramoto-lean
cd kuramoto-lean
lake exe cache get
lake build
```

## Toolchain

- Lean: `leanprover/lean4:v4.31.0-rc1`
- Mathlib: `971b90233bf92f8f8ac41f236bcac871e13b9f8e`

## Context

This project is part of the witness-theory research programme connecting gradient descent, synchronisation, and observer dynamics.

Part of the [Lean proof corpus](https://github.com/velvetmonkey/lean), a unified index of machine-checked Lean 4 developments ([live index](https://velvetmonkey.github.io/lean)). See also the companion [flywheel-universe](https://github.com/velvetmonkey/flywheel-universe) project and its live demos ([coordination kernel](https://velvetmonkey.github.io/flywheel-universe/coordination-kernel.html), [Hebbian Kuramoto](https://velvetmonkey.github.io/flywheel-universe/hebbian-kuramoto.html)).
