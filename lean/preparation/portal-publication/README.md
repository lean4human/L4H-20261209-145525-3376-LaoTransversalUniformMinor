# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    A graph criterion for a U₂,₄ minor of a transversal matroid (Lao, Question 7.0.2)

## Original statement

    Let \(G\) be a finite bipartite graph with a designated ground side \(L\) and presentation side \(R\). Write \(T(G)\) for the transversal matroid presented by \(G\) on \(L\). For \(S\subseteq L\), let \(N_G(S)\) be the set of all vertices in \(R\) adjacent to at least one vertex of \(S\).
    
    Prove that \(T(G)\) has a minor isomorphic to the rank-two uniform matroid \(U_{2,4}\) on four elements if and only if there are disjoint sets \(X,C\subseteq L\), with \(|X|=4\), satisfying the following conditions.
    
    - For \(B=N_G(C\cup X)\), one has \(|B|=|C|+2\).
    - For every two-element subset \(P\subseteq X\), there is a bijection \(f_P:C\cup P\to B\) such that each \(x\in C\cup P\) is adjacent to \(f_P(x)\) in \(G\).

## Source or original work

    Hin Lon Lao, Dynamics of Transversal Matroids, PhD dissertation, York University, arXiv:2611.02586v1 (2026). Chapter 7, Question 7.0.2 and its following paragraph, printed p. 104 (PDF p. 112).

## Definitions and assumptions

    Both sides are finite, and either may be empty. The entire side \(L\) is the ground set of \(T(G)\), including isolated vertices as loops. A set \(I\subseteq L\) is independent in \(T(G)\) exactly when it admits an injection into \(R\) along the edges of \(G\). A minor is obtained by deletion and contraction. The set \(B\) uses all edges of the given graph, and the edge-respecting bijection may depend on \(P\).
