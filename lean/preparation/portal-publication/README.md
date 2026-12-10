# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    González D’León–Wachs Question 7.1 on equal-color specialization for complete graphs

## Original statement

    Find a uniform formula for $F_{n,r}(t)$ for all $n\ge1$ and $r>2$. Prove the following coefficient formula.
    $$
    P_r(z)=\sum_{j=0}^{r-2}\binom{r-2}{j}\frac{z^j}{(j+1)!},
    \qquad
    F_{n,r}(t)=(n-1)![z^{n-1}]\frac{\exp((1-nt)z)}{P_r(tz)^n}.
    $$ The coefficient $[z^{n-1}]$ is taken in $\mathbb{Q}[t][[z]]$. The denominator has constant coefficient one.

## Source or original work

    Rafael S. González D’León and Michelle L. Wachs, Weighted Bond Posets and a New Chromatic Symmetric Function, arXiv:2608.08692v1 (2026), DOI 10.48550/arXiv.2608.08692. Question 7.1 and equations (7.1)–(7.4), §7.1, p. 54. The weighted partitions and refinement are defined in §5.1, pp. 28–31.

## Definitions and assumptions

    Let $n\ge 1$ and $r>2$ be integers and let $K_n$ be the complete graph on $[n]$. An element of $\Pi^r_{K_n}$ is a set partition of $[n]$ in which each block $B$ is assigned a tuple $\nu_B\in\mathbb{Z}_{\ge0}^r$ with $\sum_{i=1}^r\nu_B(i)=|B|-1$. All blocks induce connected subgraphs of $K_n$. A weighted partition is below another if its underlying partition refines the other and, for each upper block $B$, the sum of the weights of the lower blocks contained in $B$ is coordinatewise at most the weight of $B$. Write $\hat 0$ for the all-singleton partition with zero weights, $\mu_{\Pi^r_{K_n}}$ for the incidence Möbius function, and $|\pi|$ for the number of blocks. Setting the first $r$ variables of equation (7.1) to $t$ and the others to zero gives
    $$
    F_{n,r}(t)=\Psi_{K_n}(\underbrace{t,\ldots,t}_{r},0,0,\ldots)
              =\sum_{\pi\in\Pi^r_{K_n}}\mu_{\Pi^r_{K_n}}(\hat 0,\pi)\,t^{n-|\pi|}.
    $$
