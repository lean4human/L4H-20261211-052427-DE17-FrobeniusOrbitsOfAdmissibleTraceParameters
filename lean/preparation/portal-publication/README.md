# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Frobenius orbits of admissible trace parameters

## Original statement

    For every odd integer $m\ge 5$, let $K=\mathbb F_{2^m}$ and $T_m(x)=\sum_{i=0}^{m-1}x^{2^i}$. Let
    $$
    S_m=\{w\in K^\times:T_m(w)=T_m(w^{-1})=0\}.
    $$
    Determine the action of the field automorphisms of $K$ on $S_m$. Show that they are indexed bijectively by $0\le j<m$ via $w\mapsto w^{2^j}$, and that they preserve $S_m$. Determine the orbit decomposition by establishing the following fixed-point formula for every integer $j\ge 0$. Define polynomials over $\mathbb F_2$ by
    $$
    L_m(X)=\sum_{i=0}^{m-1}X^{2^i},
    \qquad
    R_m(X)=\sum_{i=0}^{m-1}X^{2^{m-1}-2^i}.
    $$
    With $d=\gcd(m,j)$, establish
    $$
    \bigl|\{w\in S_m:w^{2^j}=w\}\bigr|
    =\deg \gcd\bigl(X^{2^d}-X,L_m(X),R_m(X)\bigr).
    $$
    For each divisor $e$ of $m$, the fixed-point count for $j=e$ is the sum over divisors $r\mid e$ of $r$ times the number of Frobenius orbits of length $r$. The fixed-point formula therefore determines the number of orbits of every length.

## Source or original work

    Daniele Bartoli and Pantelimon Stănică, Reduced APN permutations and a disproof of the Galois-ring lifting conjecture, arXiv version three, 2026. Section Eight, Conclusion, page twenty-three, final paragraph. The hypotheses and trace conditions are specified in Theorem Two dot Four on page five.

## Definitions and assumptions

    The absolute trace takes values in the prime subfield $\mathbb F_2\subseteq K$. Automorphisms act on the parameters by evaluation. The greatest common divisor of three polynomials is taken over $\mathbb F_2$.
