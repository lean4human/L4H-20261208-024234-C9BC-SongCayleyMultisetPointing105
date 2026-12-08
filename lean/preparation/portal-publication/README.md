# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Multiset pointings for Cayley avoiders of 1^m 2 1^ℓ (Song, Problem 10.5)

## Original statement

    For every pair of nonnegative integers $m,\ell$ with $r=m+\ell\ge1$, let $F=\operatorname{Cay}(1^m2\,1^\ell)$ be the linear species of Cayley permutations avoiding this scattered pattern. Do multiset pointings suffice to express the recursion of $F$? Prove or refute the following uniform form.
    
    $$
    F\cong 1+\sum_{s\ge1}\left(\sum_{j=0}^{\min(s,r-1)} F^{\langle j\rangle}\right)\odot E_s.
    $$
    
    Here $\odot$ is the ordinal product. On a chain of size $n$, a summand with $s>0$ has a pointed avoider on the initial segment of size $n-s$ and the unique $E_s$-structure on the final segment of size $s$. The $1$ summand has a unique structure on the empty chain. The bijections must commute with all increasing relabelings.
    
    For a chain $U$, $F^{\langle j\rangle}[U]=F[U]\times\operatorname{MSet}_j(U)$, where roots may repeat. A chain of size $p$ has $\binom{p+j-1}{j}$ pointings of order $j$ and one empty pointing at order zero. With $F(x)$ the exponential generating series, the required derivative expansion is
    $$
    F^{\langle 0\rangle}(x)=F(x),\qquad
    F^{\langle j\rangle}(x)=\sum_{i=1}^j \frac{\binom{j-1}{j-i}}{i!}\,x^i F^{(i)}(x)\quad(j\ge1).
    $$

## Source or original work

    Sebastian Song, arXiv:2612.04388v1, §10.4, Problem 10.5, p. 22. Definition 4.1 and Proposition 4.3 give the order-two operation and its coefficients. Proposition 5.6 gives the species equation for 1121. The uniform equation states the full-family version of the question suggested by the paragraph following Problem 10.5.

## Definitions and assumptions

    The pair (m, ℓ) ranges over m, ℓ ≥ 0 with m + ℓ > 0, including m = 0 or ℓ = 0. A word on a finite chain uses exactly the alphabet {1,…,k} for some k, with k = 0 for the empty word. Occurrences use strictly increasing positions and preserve inequalities and equalities of the letters. Series and formal derivatives are over ℚ. The Lean sum includes i = 0 with coefficient zero when j > 0.
