# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Kimberling–Moses Conjecture 19 on the limiting proportion of lower-branch terms

## Original statement

    Let $a,b:\mathbb{N}_0\to\mathbb{Z}_{>0}$ be strictly increasing sequences whose ranges partition the positive integers. Suppose $b(0)=1$ and
    $$
    a(n)=b(n)+b(2n) \qquad (n\ge 0).
    $$
    Put $s_i=b(3i+1)$ for $i\ge 0$. Theorem 17 gives $4i+2\le s_i\le 4i+3$. Kimberling and Moses conjecture the following limit for the proportion of lower-branch terms.
    $$
    \lim_{N\to\infty}\frac{\#\{i\in\{0,\ldots,N-1\}:s_i=4i+2\}}{N}
    =\frac25.
    $$

## Source or original work

    Clark Kimberling and Peter J. C. Moses, Complementary Equations with Advanced Subscripts, Journal of Integer Sequences 24 (2021), Article 21.3.3. §5, printed p. 15, equation (16) and Conjecture 19. The equation and Theorem 17 appear on pp. 12–13.

## Definitions and assumptions

    $\mathbb{N}_0=\{0,1,2,\ldots\}$. The recurrence holds at every index. For $N>0$ the denominator counts all $N$ terms of the prefix $s_0,\ldots,s_{N-1}$.
