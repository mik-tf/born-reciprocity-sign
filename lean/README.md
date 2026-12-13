# Lean 4 development

A Lean 4 development of the algebraic core of Theorem 1 of the paper: the reciprocity algebra is the centraliser of Born's unit in sp(omega), and its type is u(g), the contraction so(g) x| Sym_g, or gl(n) according to the sign of kappa. Lean v4.36.0 (see `lean-toolchain`), core library only, no Mathlib. No `sorry`, no `native_decide`, no new `axiom`.

The n x n real matrices are replaced by an arbitrary associative ring `B` with an anti-involution `τ` (the transpose: additive, reverses products, squares to the identity), and 2n x 2n matrices by 2 x 2 block matrices `Blk B`. Every statement therefore holds for every such ring, in particular for n x n real matrices with the transpose.

## Build and check

```
lake build
lake env leanchecker BornLean.Basic BornLean.Centralizer BornLean.Hyperbolic BornLean.Elliptic BornLean.Parabolic BornLean.Trace BornLean.Axioms
ulimit -s unlimited && lake env leanchecker BornLean
```

`lake build` compiles everything in seconds on a build host; building `BornLean.Axioms` prints the axioms of 23 headline theorems: only `propext`, `Classical.choice` and `Quot.sound` (`Psi_inj` uses none). `leanchecker` replays the compiled proofs in an independent kernel: each of the seven submodules is checked on its own, and the root module `BornLean` needs a larger stack (with the default stack it stops with a segmentation fault, exit code 139). Logs: `evidence/leanchecker.log` and `evidence/leanchecker_root_bigstack.log`.

`evidence/comparator.log` is a run of the Lean comparator (configuration and sources in `evidence/comparator/`): it builds `Challenge`, which states the 23 checked theorems with `sorry` in place of the proofs (hence its 23 `declaration uses sorry` warnings), builds `Solution`, which proves them, checks that the two statements agree for each theorem, and ends with `Your solution is okay!` and exit code 0.

## Files

- `BornLean/Basic.lean`: the class `Anti` (the transpose), block matrices with product, bracket and transpose; `Scalar k` (k central and fixed by the transpose); Born's unit `Jk k`, the symplectic form `Om g`, membership in sp(omega) (`InSp`), commuting with `Jk k` (`Comm`), the blocks `rec k P R` = [[P, -kR], [R, P]], and the conditions `So` (P in so(g)) and `Sym` (R in Sym_g).
- `BornLean/Centralizer.lean`: Theorem 1(a) without the dimension count. `centralizer_iff`: M is in sp(omega) and commutes with `Jk k` exactly when M = `rec k P R` with P in so(g) and R in Sym_g. `rec_mul`, `rec_br` and `rec_br_mem`: the product and bracket of two such blocks, and closure of the algebra under the bracket.
- `BornLean/Hyperbolic.lean`: kappa = -mu^2 < 0. `Phi(M) = M.a + mu M.c`; `Phi_br` (bracket preserving), `Phi_inj` and `Phi_surj` (bijective onto all of `B`, that is gl(n)).
- `BornLean/Elliptic.lean`: kappa = mu^2 > 0. The complexification `Cx B` and u(g) (`ug_iff`); `Psi(M) = (M.a, mu M.c)`, that is A + i mu B; `Psi_br`, `Psi_mem_u`, `Psi_inj` and `Psi_surj` (bijective onto u(g)).
- `BornLean/Parabolic.lean`: kappa = 0. The projection to so(g) preserves brackets and is onto (`par_proj_br`, `par_proj_mem`, `par_proj_surj`); its kernel Sym_g is abelian and an ideal (`par_kernel_abelian`, `par_kernel_ideal`, `par_kernel_ideal_sym`): the semidirect contraction.
- `BornLean/Trace.lean`: for any map t that respects differences and scalars, the block trace of a product of two blocks is 2(t(PP') - kappa t(RR')) (`tb_rec_mul`); at kappa = 0 the blocks with P = 0 pair to zero with everything (`tb_radical_par`).
- `BornLean/Axioms.lean`: `#print axioms` for the headline theorems.

## What is assumed

- The facts that come free for real numbers are explicit named hypotheses: kappa, mu and their inverses are `Scalar` (central and fixed by the transpose); kappa = mu^2 or kappa = -mu^2 is built into the statements; in the hyperbolic case g is symmetric and invertible (`hg`, `hgi`, `h1`, `h2`), 2 is invertible (`hh`, `hhh`) and mu is invertible (`hνμ` with ν = 1/(2 mu)); in the elliptic case mu is invertible (`hm`). In `Trace.lean` the trace is any map t given with the hypotheses `hsub` and `hsc`.
- The existence of mu = sqrt(|kappa|) and the signature (n+, n-) of g are not formalized; u(g) stands for u(n+, n-).
- Not formalized: the dimension n^2, Theorem 1(c), the group-level statements, Theorem 2, Proposition 3, Theorem 4, Propositions 5 to 7, Lemma 8, Appendix A, and all spectral and analytic statements.
