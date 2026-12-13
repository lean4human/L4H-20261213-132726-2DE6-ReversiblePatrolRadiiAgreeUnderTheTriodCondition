# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do the minimum capture radii agree for reversible patrols on trees?

## Original statement

    Let $G$ be a finite tree. A cop announces a finite walk in $G$ as a patrol and starts at its first vertex. A robber who knows the patrol then chooses a starting vertex. In each round the robber stays put or takes one edge of $G$ before the cop moves. The cop stays put or moves one step forward or backward along the patrol, within the bounds of the walk. The cop has no information about the robber's position. The robber sees the cop's current vertex and learns the cop's next move only when it is made. For a capture radius $\rho\in\mathbb{N}$, capture occurs if the two players are at graph distance at most $\rho$ at placement or after either player's move.
    
    Write $\tilde{\rho}(G)$ for the least radius at which the cop can guarantee eventual capture, and $\tilde{\rho}_1(G)$ for the least radius at which the cop can ensure eventual capture with probability one.
    
    An induced triod $T$ in $G$ is an induced tree with three leaves and a unique vertex of degree three, its origin. Its size $\ell_3(T)$ is the distance from the origin to the closest leaf. Its eccentricity in $G$ is
    $$
    \operatorname{ecc}_G(T) = \max_{u\in V(G)} \min_{v\in V(T)} d_G(u,v).
    $$
    Let $\mathcal{L}_G$ be the largest size of an induced triod in $G$. Among the induced triods of size $\mathcal{L}_G$, let $t_G$ be the minimum eccentricity in $G$. If $G$ is a path, set both parameters to zero.
    
    Does every such tree with
    $$
    \left\lfloor\frac{t_G}{2}\right\rfloor = \left\lfloor\frac{\mathcal{L}_G}{2}\right\rfloor
    $$
    satisfy $\tilde{\rho}_1(G)=\tilde{\rho}(G)$?

## Source or original work

    Wit Kowal, Cops and Robbers with Reversible Patrol: Minimum Capture Radius on Trees, arXiv:2612.04414v3, page 5, Section 4, first paragraph.

## Definitions and assumptions

    Patrol positions are indexed by occurrence along the walk, so repeated visits to one vertex may have different indices. The robber may use the history of observed cop vertices and its own positions. A sure win is witnessed by one legal cop trace that works against all legal robber strategies and starting vertices. For a probability-one win, a single probability law on legal cop traces must work for each such strategy and starting vertex, with probability one taken separately for each choice.
