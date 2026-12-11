# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The Adinkra two-rank conjecture for the all-ones codeword

## Original statement

    For every connected Adinkra whose associated doubly even binary code contains the all-ones vector, does its signed Laplacian $L$ satisfy
    $$\operatorname{rank}_{\mathbb{F}_2}(L\bmod 2)<\frac{|V|}{2}?$$
    Equivalently, does at least one of the first $|V|/2$ integral Smith invariant factors of $L$ exceed one?

## Source or original work

    Kevin Iga, Caroline Klivans, Jordan Kostiuk, and Chi Ho Yuen, Eigenvalues and Critical Groups of Adinkras, arXiv:2202.02821v1, February 6, 2022. Section Nine, Conjecture Two, printed page thirty-three, also PDF page thirty-three.

## Definitions and assumptions

    Let $N\ge 1$ and let $C\le \mathbb{F}_2^N$ be a linear subspace such that the Hamming weight of every $c\in C$ is divisible by four. The Hamming weight is the number of nonzero coordinates. Assume $\mathbf{1}=(1,\ldots,1)\in C$.
    
    The associated colored graph is the $N$-cube quotient with vertex set $V=\mathbb{F}_2^N/C$. For each color $i$, the color-$i$ edge at $x+C$ joins it to $x+e_i+C$, where $e_i$ is the unit vector in coordinate $i$. This is a finite, nonempty, simple bipartite graph. Each vertex has one incident edge of each color, and each pair of distinct colors forms disjoint four-cycles. Use any edge signature $\mu:E\to\{1,-1\}$ for which each such cycle contains an odd number of negative edges, and any integer height function with adjacent heights differing by one.
    
    The signed Laplacian is $L=NI-A$, with $A_{uv}=\mu(\{u,v\})$ when $u$ and $v$ are adjacent and $A_{uv}=0$ otherwise. The signs give identical entries modulo two, so the reduced matrix is the Laplacian of the unsigned quotient graph over $\mathbb{F}_2$. Each color gives a perfect matching, so $|V|$ is even.
