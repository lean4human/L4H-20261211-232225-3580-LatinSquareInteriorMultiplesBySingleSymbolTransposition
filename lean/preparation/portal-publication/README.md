# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Can a single symbol transposition attain every interior multiple of the Latin-square order?

## Original statement

    For every integer $n\ge 5$ and every integer $k$ with $2\le k\le n-3$, do there exist a row permutation $\pi$ of $\{0,\ldots,n-1\}$ and an integer $d$ with $1\le d\le n-1$ such that
    $$\Sigma(L_\pi)+F_\pi(d-1)+F_\pi(d)=kn?$$
    
    Equivalently, can every such $kn$ be attained as the total column-ascent count of a cyclic Latin square after permuting its rows and then applying exactly one transposition of two distinct symbols throughout the square? Proposition Four dot Fourteen identifies $d$ with the difference between the larger and smaller swapped symbols.

## Source or original work

    Madjid Mirzavaziri and Daniel Yaqubi, Latin Eulerian Numbers. Page ten, the question immediately following Proposition Four dot Fourteen.

## Definitions and assumptions

    Index the rows, columns, and symbols by $\{0,\ldots,n-1\}$ with their usual order. A Latin square uses every symbol exactly once in each row and in each column. The cyclic square has entries $C(i,c)=(i+c)\bmod n$, and $L_\pi(i,c)=C(\pi(i),c)$. For a square $L$, set
    $$\Sigma(L)=\#\{(i,c):0\le i<n-1,\ 0\le c<n,\ L(i,c)<L(i+1,c)\}.$$
    For $0\le e\le n-1$, define
    $$M_\pi(e)=\#\{i:0\le i<n-1,\ (\pi(i+1)-\pi(i))\bmod n=e\},\qquad f_\pi(e)=M_\pi((n-e)\bmod n)-M_\pi(e).$$
    Here the residue modulo $n$ is taken in $\{0,\ldots,n-1\}$. For $0\le r\le n-1$, set $F_\pi(r)=\sum_{e=1}^{r} f_\pi(e)$, with $F_\pi(0)=0$. The target multiples are precisely the multiples of $n$ strictly between $n$ and $(n-1)^2-1$.
