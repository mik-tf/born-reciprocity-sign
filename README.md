# The sign of Born's reciprocity constant and the Howe dual of the Lorentz group

Author: Michaël Perreault

Version 1.1, 2026-12-08.

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24618048.svg)](https://doi.org/10.5281/zenodo.24618048)

Born's reciprocity needs a scale b with units of force. Every treatment we found takes kappa = 1/b^2 > 0. We ask whether the sign matters. We read Born's unit as the element 1 (x) m_kappa, with det m_kappa = kappa, of the sl(2,R) in the Howe dual pair (O(g), SL(2,R)). Its Hamiltonian is Born's operator g(x,x) + kappa g(p,p). We prove that the n^2-dimensional reciprocity algebra (16 for n=4) is exactly the centraliser of this element, for every nondegenerate g. So its type is the adjoint-orbit type of m_kappa: u(n+,n-) for kappa > 0, the contraction so(n+,n-) x| Sym for kappa = 0, and gl(n,R) for kappa < 0. Born's operator is a conformal time generator of de Alfaro, Fubini and Furlan, with discriminant -16 kappa, so the three signs are their three classes. On Lorentz-covariant lowest-weight sectors, which we assume and do not derive, their spectra carry over: discrete and bounded below for kappa > 0, [0,inf) for kappa = 0, the whole real line for kappa < 0, the last two absolutely continuous. We also prove two smaller results. There is no position-position cocycle term except at n=2, kappa=0. At hbar=0 the spectrum condition selects kappa=0, for representations that are not trivial on the phase-space translations and for spacetime translations not taken along an eigenline of m_kappa at kappa < 0. We also check, in the explicit n=4 Fock model, the known decomposition of the lowest-weight sectors; there is no Lorentz-scalar ground state there, a case of the standard fact that no nonzero vector is fixed by a boost. The tools are classical, and so are the table of algebras and the spectra. For kappa != 0 the two types are Berger's symmetric pairs, and for kappa > 0 the algebra is Low's u(1,3) at n=4. A Born-type element of this sl(2,R) already appears in two-time physics. The link of the complex, dual and split-complex numbers to sl(2,R) is in Kisil's work. In our searches of arXiv and INSPIRE (to 2026-11-28, with query counts and start dates in Scope and prior art) we found nothing that does what follows, and what we offer as new is narrower. Born's constant is the determinant kappa = det m_kappa of the dual element whose Hamiltonian is Born's operator. It is also the norm of Born's unit in those number systems. The sign of this determinant sorts the reciprocity algebra. This is an elementary lemma, claimed as a placement and not as a classification. The cocycle and hbar=0 results are also offered as new, on the same basis. The effect on clocks is about $10^{-30}$ at best. Version 1.1 adds a remark on the hyperbolic tier on all of L^2(R^n) with the exact constant -2 sqrt(|kappa|) and multiplicity; see the Version history.

Source: [paper.md](paper.md). Text: CC BY 4.0 ([LICENSE-paper.md](LICENSE-paper.md)). Code in `code/`: MIT ([LICENSE](LICENSE)).

Archive contents: `paper.md` and the PDF; `code/` (two Python scripts with their outputs).

## Re-run

Python 3; `pip install -r code/requirements.txt` (sympy 1.12), then run `python3 code/core_checks.py` and `python3 code/max_force_check.py`.

## Cite as

Perreault, M. The sign of Born's reciprocity constant and the Howe dual of the Lorentz group, version 1.1. https://github.com/mik-tf/born-reciprocity-sign (DOI: [10.5281/zenodo.24618048](https://doi.org/10.5281/zenodo.24618048) (all versions; v1.0 is [10.5281/zenodo.24618049](https://doi.org/10.5281/zenodo.24618049))). See [CITATION.cff](CITATION.cff).
