# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Operational equivalence of incompatible unbiased qubit pairs (Torii–Takakura–Imamura, Proposition 7 generalization)

## Original statement

    Let $\mathcal D(\mathbb C^2)$ be the set of positive semidefinite $2\times2$ complex matrices of trace one. For a Bloch vector $v\in\mathbb R^3$ with $\|v\|\le 1$, the unbiased binary observable $A^v$ has effects
    $$
    A^v(s)=\tfrac12(I+s\,v\cdot\sigma),\qquad s\in\{-1,1\},
    $$
    where $\sigma=(\sigma_x,\sigma_y,\sigma_z)$ is the Pauli triple.
    
    For $S\subseteq\mathcal D(\mathbb C^2)$, a pair $A=(A^{a_1},A^{a_2})$ is $S$-compatible if there exists a four-outcome POVM $G=(G_{st})_{s,t\in\{-1,1\}}$, with each $G_{st}\succeq0$ and $\sum_{s,t}G_{st}=I$, such that for all $\rho\in S$ and all signs $s,t$,
    $$
    \operatorname{Tr}\!\left(\rho\sum_u G_{su}\right)=\operatorname{Tr}(\rho A^{a_1}(s)),
    \qquad
    \operatorname{Tr}\!\left(\rho\sum_u G_{ut}\right)=\operatorname{Tr}(\rho A^{a_2}(t)).
    $$
    The sums over $u$ run over both signs. A pair is incompatible if it fails this condition for $S=\mathcal D(\mathbb C^2)$.
    
    Let $A=(A^{a_1},A^{a_2})$ and $B=(A^{b_1},A^{b_2})$ be two incompatible pairs. Is it true that
    $$
    \bigl[\forall S\subseteq\mathcal D(\mathbb C^2),\
     A\text{ is }S\text{-compatible}\ \Longleftrightarrow\
     B\text{ is }S\text{-compatible}\bigr]
     \ \Longleftrightarrow\
     \bigl[\exists \pi\in\mathfrak S_2,\ \exists\varepsilon_1,\varepsilon_2\in\{-1,1\},\
     b_i=\varepsilon_i a_{\pi(i)}\text{ for }i=1,2\bigr]?
    $$
    The Bloch lengths may vary independently in the closed unit ball, subject to the two incompatibility assumptions.

## Source or original work

    Kensei Torii, Ryo Takakura and Ryotaro Imamura, Comparing quantum incompatibility of device sets from an operational perspective, Phys. Rev. A 112, 062228 (2025), DOI 10.1103/s6mc-lnvl. Text consulted was arXiv:2509.08284v2 (8 January 2026). §V, p. 13, paragraph beginning “Concrete analysis of higher-dimensional systems”, sentences beginning “Future work will also address the generalization of Proposition 7”.

## Definitions and assumptions

    Each of $a_1,a_2,b_1,b_2$ is in the closed unit ball of $\mathbb R^3$. Both pairs are incompatible on the full qubit state space. The same arbitrary set of states $S$ is used on both sides, and the joint POVM may depend on $S$ and on the pair.
