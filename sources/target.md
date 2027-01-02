# Mathematical Target Statement

## Definitions and Assumptions

A **pseudoline** is a simple closed curve in the real projective plane $\mathbb{RP}^2$ whose complement is connected.

An **arrangement** (of pseudolines) is a finite set $\mathcal{A}$ of at least three pseudolines in $\mathbb{RP}^2$ such that:
1. every two distinct pseudolines in $\mathcal{A}$ intersect in exactly one point, where they cross transversely; and
2. no single point of $\mathbb{RP}^2$ lies on all pseudolines of $\mathcal{A}$.

The members of $\mathcal{A}$ are called its **lines**; they need not be straight, and the arrangement need not be stretchable (equivalent to an arrangement of straight lines).

A **vertex** of $\mathcal{A}$ is a point of $\mathbb{RP}^2$ lying on at least two lines of $\mathcal{A}$. For each line $\ell \in \mathcal{A}$, the number of vertices on $\ell$ is counted as the number of distinct points on $\ell$ that are vertices of $\mathcal{A}$, without multiplicity.

Let $K \ge 2$ be an integer (no arrangement has at most one vertex on every line). For fixed $K$, consider all arrangements $\mathcal{A}$ of any finite size $|\mathcal{A}| \ge 3$ in which every line contains at most $K$ vertices, together with all choices of three distinct vertices $P, Q, R$ of $\mathcal{A}$. The three vertices $P, Q, R$ may or may not lie on a common line of $\mathcal{A}$, and any pair among them may or may not be joined by a line of $\mathcal{A}$. Define
$$L_{\mathcal{A}}(P, Q, R) = \{ \ell \in \mathcal{A} : \ell \cap \{P, Q, R\} \neq \emptyset \},$$
so that each line is counted once if it passes through at least one of $P, Q, R$, even if it passes through two or three of them. Define
$$f(K) = \max |L_{\mathcal{A}}(P, Q, R)|,$$
where the maximum is taken over all arrangements $\mathcal{A}$ with at most $K$ vertices on every line and all triples of distinct vertices $P, Q, R$ of $\mathcal{A}$.

## Exact Claim

Let K >= 2 be an integer, and let f(K) be the largest number of pseudolines, each counted once, through at least one of three distinct vertices, over all finite arrangements of at least three pseudolines in RP^2 with no point on all of them, every two meeting in exactly one point and crossing there, and at most K distinct vertices on every pseudoline. Then f(K) = 2K+1 for even K >= 4, f(K) = 2K for odd K >= 3, and f(2) = 3.
