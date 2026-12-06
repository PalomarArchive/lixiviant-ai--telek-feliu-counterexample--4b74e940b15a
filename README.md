# A 5-Reaction Counterexample to the Telek–Feliu Contractibility Conjecture

This is the Lean 4 package that accompanies the note of the same title by Michael Mislan (Lixiviant Research).

M. L. Telek and E. Feliu (*Topological descriptors of the parameter region of multistationarity: Deciding upon connectivity*, PLOS Comput. Biol. 19(3): e1010970, 2023) proved that the parameter region of multistationarity of a dissipative mass-action network without relevant boundary steady states is path connected whenever the support of its critical polynomial has a strict separating hyperplane. They conjectured that the region is then contractible.

The network `N5` on species `K, X, Y`

```
2K + 3X +  Y  →  3K +  X + 2Y        K + 3X + 6Y  →  5X + 5Y
 K + 2X + 3Y  →  2K + 4Y             K +  Y       →  2X
      3X      →   K +  X +  Y
```

satisfies all of these hypotheses, and its multistationarity region is not contractible. Every statement is in `Challenge.lean` and is proved in `Solution.lean`.

## What is proved here, and what is not

**Proved in Lean.** For `N5` and the conservation matrix `W5`: stoichiometric rank one, conservativity, no relevant boundary steady states, the fact that the six flux vectors used in the critical polynomial generate the flux cone and are its extreme rays, the expansion of the critical polynomial from its determinant definition, a strict separating hyperplane of its support, the closure property of its negative locus, nonemptiness of the multistationarity region `Ω`, and the main theorem

```lean
theorem TelekFeliu.N5_not_contractible : ¬ ContractibleSpace ↥(N5.Omega W5)
```

Here `Network.Omega` is the literal set of parameters `(κ, c)` with `κ > 0` for which `N v(κ, x) = 0`, `W x = c` has at least two positive solutions, with the subspace topology of `ℝ⁵ × ℝ²`. `ContractibleSpace` is Mathlib's. Mass-action rates, steady states and the Jacobian are defined for arbitrary networks; no reduced one-variable model appears in a statement.

**Not proved in Lean.**

- Theorems 2 and 3 of Telek and Feliu. Path connectedness of `Ω(N5)` is therefore obtained in the note by citing those theorems; this package verifies their hypotheses.
- Remark 3.1 of the note (the convex hulls of the positive and negative supports meet), which is read off from the expansion proved in `crit5_eq`.
- Panel (c) of Figure 1 of the note, a numerical illustration that no proof uses.

`formalization.yaml` records the same boundary statement by statement.

## Paper ↔ Lean

| Note | Lean declaration | Content |
|---|---|---|
| (3), Section 2.1 | `N5`, `W5` | the network and its conservation matrix |
| Section 1.1 | `Network.rate`, `Network.IsSteadyState`, `Network.Omega` | mass-action kinetics, steady states, the region `Ω` |
| Lemma 2.1(i) | `N5_rank_one`, `N5_conservative`, `W5_conservation` | rank one, `(1,1,1) N = 0`, `W N = 0` |
| Lemma 2.1(ii) | `N5_no_relevant_boundary_steady_states` | no relevant boundary steady states |
| Lemma 2.1(iii) | `E5`, `E5_flux`, `E5_generates`, `E5_extreme` | the six extreme rays of the flux cone |
| Lemma 2.1(iii), (6) | `Network.jac`, `crit5`, `critCoeff`, `crit5_eq` | the critical polynomial |
| Lemma 2.1(iii) | `sepH`, `sepLam`, `N5_strict_separating_hyperplane` | strict separating hyperplane |
| after Lemma 2.1 | `N5_closure_property` | closure of the negative locus |
| Theorem 2.5 | `N5_Omega_nonempty` | `Ω` is nonempty |
| Theorems 1.2, 2.5 | `N5_not_contractible` | `Ω` is not contractible |

The proof library follows Section 2 of the note:

| Note | Module | Main declarations |
|---|---|---|
| Lemma 2.4 (winding) | `TelekFeliuProof/Slit.lean` | `slit_obstruction` |
| (7), (8), Lemma 2.2 | `TelekFeliuProof/Core.lean` | `Fs_split`, `Ncross`, `Hmono`, `wall_excl`, `wall_some` |
| (9), Proposition 2.3, (10), Table 1, Theorem 2.5 | `TelekFeliuProof/Main.lean` | `pi1`, `pi2`, `pi1_ne_zero`, `mem_of_witness`, `seg1` … `seg5`, `N5_not_contractible` |
| Lemma 2.1 | `TelekFeliuProof/Extras.lean` | the hypothesis checks |

In `Core.lean` the polynomials `U` and `V` of the note are called `Np` and `Hp`.

## Build and check

Use the Lean release selected by `lean-toolchain` and the Mathlib revision pinned in `lake-manifest.json`.

```sh
lake exe cache get
lake build
lake build Challenge
```

`lake build` compiles the proof library and `Solution.lean` with warnings treated as errors. `lake build Challenge` compiles the statement file, which emits one deliberate `sorry` warning per theorem. `comparator.json` lists the twelve theorems and the permitted axioms `propext`, `Classical.choice`, `Quot.sound` for the [comparator](https://github.com/leanprover/comparator).

No file other than `Challenge.lean` contains `sorry`, and no file uses `native_decide` or declares an axiom.

## License

Apache-2.0. See [LICENSE](LICENSE).
