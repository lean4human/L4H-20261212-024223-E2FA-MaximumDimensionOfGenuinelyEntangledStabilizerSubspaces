# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Maximum dimension of genuinely entangled stabilizer subspaces

## Original statement

    For every integer $N\ge 2$ and every prime $d$, is the largest complex dimension of a genuinely multipartite entangled stabilizer subspace of $(\mathbb C^d)^{\otimes N}$ equal to
    
    $$
    d^{N-k_{\min}(N,d)},\qquad
    k_{\min}(N,d)=\left\lceil
    \frac{1+\sqrt{1+8\left\lceil\frac{N-1}{d-1}\right\rceil}}{2}
    \right\rceil.
    $$
    
    Prove the conjecture by establishing that the proposed dimension is attained and bounds the dimension of every such subspace, or give a counterexample.

## Source or original work

    Owidiusz Makuta, Błażej Kuzaka, and Remigiusz Augusiak, Fully non-positive-partial-transpose genuinely entangled subspaces, Quantum, volume seven, article 915, 2023. Page six, Section Three point One, Conjecture Two and Equation Forty-Two. The cited text is the second arXiv version.

## Definitions and assumptions

    Write $\omega=\exp(2\pi i/d)$. On the standard basis of $\mathbb C^d$, the local Pauli operators are $X e_j=e_{j+1}$ and $Z e_j=\omega^j e_j$, with indices modulo $d$. The generalized Pauli group consists of the matrices $\omega^r\bigotimes_{j=1}^N X^{a_j}Z^{b_j}$ with all exponents taken modulo $d$.
    
    A stabilizer is an abelian subgroup $S$ of this group whose only scalar matrix is the identity. Its stabilizer subspace is the full common fixed space $V=\{v\mid Gv=v\text{ for every }G\in S\}$. A nonzero such $V$ is genuinely multipartite entangled if every nonzero vector in $V$ is nonfactorizable across every partition of the parties into two nonempty sets.
