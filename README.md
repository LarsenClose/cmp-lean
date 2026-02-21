# CMP Lean 4 Formalization

Partial formalization of the [Coherence Maximization Protocol](https://github.com/LarsenClose/Coherence_Maximization_Protocol) exchange criterion, membrane failure taxonomy, and openness constraint in Lean 4.

Companion to: Close, L. (2026). *Coherence Maximization Protocol: Coordination Without Constraint for Multi-Agent AI Systems.*

## What is formalized

**13 theorems, 0 sorry.**

### Priority 1: Exchange Criterion (CMP/Holon.lean)

Types: `Holon`, `HolonMorphism`, `ImplicationMorphism`, `ExactSquare`, `ExchangePath`, `Perturbation`

Key results:

| Theorem | Statement |
|---------|-----------|
| `exact_square_implication_commutes` | Any two exchange paths automatically produce terminals with identical Predicts and Falsifies fields. Implication preservation is a consequence of the exchange path definition, not an independent test. |
| `exact_square_implication_perturbation_stable` | The automatic implication commutation is itself perturbation-stable. |
| `tests_are_independent` | Implication preservation + perturbation stability do NOT entail reconstruction fidelity. Proven by counterexample: a projection path that preserves Predicts/Falsifies perfectly while mapping all Claims to True. |
| `projection_is_appeasement` | The projection counterexample is formally characterizable as appeasement: implication-preserving exchange that destroys claim content. |

**Structural finding:** The paper's three operational tests decompose into a dependent pair (implication preservation + perturbation stability, both automatic) and one genuinely independent test (reconstruction fidelity). Reconstruction fidelity failure IS appeasement, formally proven.

### Priority 2: Membrane Failure Modes (CMP/Membrane.lean)

Types: `Exchange`, `Extraction`, `Hallucination`, `Appeasement`, `MutualDistortion`, `ExchangeDefect`

| Theorem | Statement |
|---------|-----------|
| `extraction_appeasement_exclusive` | Extraction and appeasement are mutually exclusive. |
| `extraction_hallucination_exclusive` | Extraction and hallucination are mutually exclusive (given non-empty source compresses). |
| `extraction_mutual_distortion_exclusive` | Extraction and mutual distortion are mutually exclusive. |
| `appeasement_hallucination_compatible` | Appeasement and hallucination CAN co-occur: two systems can agree on fabricated content. |

**Structural finding:** The four failure modes are not fully mutually exclusive. Appeasement + hallucination can co-occur (agreed-upon confabulation), requiring a combined diagnostic.

### Priority 3: Openness Constraint (CMP/Openness.lean)

Types: `Protocol`, `FixedProtocol`, `OpenProtocol`, `MetaOpenProtocol`, `VersionHistory`

| Theorem | Statement |
|---------|-----------|
| `no_fixed_protocol` | The `FixedProtocol` type is uninhabited. No protocol satisfying CMP's structural requirements can be a fixed point. |
| `version_history_witnesses_openness` | A version history of length >= 2 witnesses the openness constraint. |

**Structural finding:** "No version is final" is not merely a design principle --- it is enforced at the type level. The v1 -> v2 -> v3 revision chain is a concrete `VersionHistory` witness.

## Building

Requires [elan](https://github.com/leanprover/elan) (the Lean version manager).

```bash
# Install elan if needed
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh

# Build
lake build
```

Toolchain is pinned to `leanprover/lean4:v4.28.0`. No Mathlib dependency.

## Project structure

```
CMP/
  Basic.lean       -- Module root documentation
  Holon.lean       -- Holon types, exchange paths, exact square, test independence
  Membrane.lean    -- Failure modes, mutual exclusivity proofs
  Openness.lean    -- Protocol revisability, FixedProtocol uninhabitability
CMP.lean           -- Library root (imports all modules)
Main.lean           -- Executable entry point
lakefile.toml       -- Lake build configuration
lean-toolchain      -- Pinned Lean version
```

## Citation

If you use this formalization, please cite:

```bibtex
@misc{close2026cmplean,
  author = {Close, Larsen},
  title = {{CMP} {Lean} 4 Formalization: Holon Exchange, Membrane Failure Modes, and Openness Constraint},
  year = {2026},
  url = {https://github.com/LarsenClose/cmp-lean},
  note = {Companion to: Coherence Maximization Protocol (Close, 2026)}
}
```

The Lean 4 theorem prover:

```bibtex
@inproceedings{demoura2021lean4,
  author = {de Moura, Leonardo and Ullrich, Sebastian},
  title = {The {Lean} 4 Theorem Prover and Programming Language},
  booktitle = {Automated Deduction -- {CADE} 28},
  year = {2021},
  publisher = {Springer},
  doi = {10.1007/978-3-030-79876-5_37}
}
```

## License

Apache 2.0. See [LICENSE](LICENSE).
