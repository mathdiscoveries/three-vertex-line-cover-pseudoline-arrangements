# Proof of the Exact Formula for $f(K)$

> This package omits the external script described here.

**Theorem.** *Let $f(K)$ be the largest number of lines through at least one of three distinct vertices when every line has at most $K$ vertices. Then $f(K) = 2K+1$ for even $K \ge 4$, $f(K) = 2K$ for odd $K \ge 3$, and $f(2) = 3$.*

---

## 1. Preliminaries, Spherical Lifting, and $K = 2$

Let $\mathcal{A}$ be a finite arrangement of at least three pseudolines in $\mathbb{RP}^2$ such that every line $\ell \in \mathcal{A}$ contains at most $K$ distinct vertices, denoted $v(\ell) \le K$. For any vertex $X$ of $\mathcal{A}$, let $\deg(X) = |\{\ell \in \mathcal{A} : X \in \ell\}| \ge 2$.

### Lemma 1.1 (Spherical lifting and basic degree bounds)
1. Under the antipodal double cover $\pi : S^2 \to \mathbb{RP}^2$, the preimage $\tilde{\ell} = \pi^{-1}(\ell)$ of every pseudoline $\ell$ is a single antipodally invariant simple closed curve on $S^2$, and $S^2 \setminus \tilde{\ell}$ is the disjoint union of two antipodal open topological disks (hemispheres) $H$ and $-H$ with common boundary $\tilde{\ell}$.
2. Two distinct pseudolines $\ell_1, \ell_2 \in \mathcal{A}$ meeting at $X \in \mathbb{RP}^2$ lift to curves $\tilde{\ell}_1, \tilde{\ell}_2$ crossing transversely at the antipodal pair $\pi^{-1}(X) = \{X^+, X^-\}$ and nowhere else.
3. Every line $\ell \in \mathcal{A}$ has $v(\ell) \ge 2$ (so $K \ge 2$).
4. Every vertex $X$ of $\mathcal{A}$ satisfies $\deg(X) \le K$.

*Proof.*
(1) If $\pi^{-1}(\ell)$ had two disjoint connected components, each would project homeomorphically onto $\ell$, so $\ell$ would lift to a closed loop in $S^2$ and hence be null-homotopic in $\mathbb{RP}^2$; a null-homotopic simple closed curve in $\mathbb{RP}^2$ bounds a disk and therefore separates $\mathbb{RP}^2$, contradicting that $\mathbb{RP}^2 \setminus \ell$ is connected. Thus $\tilde{\ell}$ is a single simple closed curve invariant under $x \mapsto -x$. By the Jordan–Schoenflies theorem on $S^2$, $S^2 \setminus \tilde{\ell}$ consists of two disjoint open topological disks $H$ and $H'$ with common boundary $\tilde{\ell}$. If $-H = H$ (and hence $-H' = H'$), then $\pi(H)$ and $\pi(H')$ would be two disjoint nonempty open subsets partitioning $\mathbb{RP}^2 \setminus \ell$, again contradicting connectivity of $\mathbb{RP}^2 \setminus \ell$. Therefore $H' = -H$.

(2) Immediate from $\ell_1 \cap \ell_2 = \{X\}$ and transversality of the local diffeomorphism $\pi$.

(3) Fix $\ell \in \mathcal{A}$. Since $|\mathcal{A}| \ge 3$ and no point lies on all lines of $\mathcal{A}$, not all lines in $\mathcal{A} \setminus \{\ell\}$ can meet $\ell$ at the same point. Hence $\ell$ contains at least two distinct intersection points with other lines of $\mathcal{A}$, giving $v(\ell) \ge 2$.

(4) Fix a vertex $X$. Since no point lies on all lines of $\mathcal{A}$, there exists $\ell \in \mathcal{A}$ with $X \notin \ell$. Each of the $\deg(X)$ lines through $X$ meets $\ell$ in a vertex, and these $\deg(X)$ vertices are pairwise distinct (two lines through $X$ cannot meet again on $\ell$). Hence $\deg(X) \le v(\ell) \le K$. $\square$

### Proof for $K = 2$
Suppose $K = 2$. By Lemma 1.1(4), every vertex $X$ satisfies $2 \le \deg(X) \le 2$, so $\deg(X) = 2$. Pick any line $\ell \in \mathcal{A}$. Every line in $\mathcal{A} \setminus \{\ell\}$ meets $\ell$ at a vertex, and because every vertex has degree $2$, distinct lines in $\mathcal{A} \setminus \{\ell\}$ meet $\ell$ at distinct vertices. Thus $|\mathcal{A}| - 1 = v(\ell) \le 2$, giving $|\mathcal{A}| \le 3$. Hence $|L_{\mathcal{A}}(P, Q, R)| \le |\mathcal{A}| \le 3$. Conversely, three non-concurrent straight lines (e.g., $x = 0$, $y = 0$, and the line at infinity $\ell_\infty$) form an arrangement with $3$ vertices, $2$ vertices on each line, and all $3$ lines covered by its $3$ vertices. Therefore $f(2) = 3$.

---

## 2. Setup for $K \ge 3$ and Degenerate Cases

Now fix $K \ge 3$, an arrangement $\mathcal{A}$ with $v(\ell) \le K$ for all $\ell \in \mathcal{A}$, and three distinct vertices $P, Q, R$ of $\mathcal{A}$. Write $L = L_{\mathcal{A}}(P, Q, R)$ and $N = |L|$.

### Case 1: $P, Q, R$ are collinear
Suppose a line $\ell_0 \in \mathcal{A}$ passes through all three of $P, Q, R$. No other line of $\mathcal{A}$ can contain two of $P, Q, R$ (it would meet $\ell_0$ twice). Partition $L \setminus \{\ell_0\}$ into three disjoint families $A, B, C$ of lines through $P, Q, R$ respectively, with sizes $a = |A|$, $b = |B|$, $c = |C|$. Because $P, Q, R$ are vertices and $\ell_0$ accounts for only one line through each, $a, b, c \ge 1$ and $N = 1 + a + b + c$.

Lift to $S^2$ and choose one of the two open hemispheres $H$ of $S^2 \setminus \tilde{\ell}_0$; its closure $\overline{H} = H \cup \tilde{\ell}_0$ is a closed topological disk with boundary circle $\partial \overline{H} = \tilde{\ell}_0$. Choose lifts $P^+, Q^+, R^+ \in \tilde{\ell}_0$ so that, up to relabeling $Q, R$ or reversing the boundary orientation, the six lifts appear in cyclic order
$$P^+, \, Q^+, \, R^+, \, P^-, \, Q^-, \, R^-$$
around $\tilde{\ell}_0$ (where $X^- = -X^+$). Every line $\ell \in A$ lifts to a curve $\tilde{\ell}$ crossing $\tilde{\ell}_0$ transversely at $\{P^+, P^-\}$ and nowhere else, so $\tilde{\ell} \cap \overline{H}$ is a simple chord in $\overline{H}$ joining $P^+$ to $P^-$ whose interior lies in $H$. Since lines of $A$ meet only at $P$, these $a$ chords are pairwise disjoint in $H$. Each chord divides $\overline{H}$ into two closed disks meeting along the chord: one containing the open boundary arc $\Gamma_1$ from $P^+$ to $P^-$ passing through $Q^+$ and $R^+$, and the other containing the opposite arc $\Gamma_2$ passing through $Q^-$ and $R^-$. Ordering the chords by inclusion of their $\Gamma_1$-side closed disks gives a linear order $a_1, a_2, \dots, a_a$ in which $a_i$ separates $\Gamma_1$ from $a_{i+1}, \dots, a_a$ and $\Gamma_2$.

Similarly, the $b$ chords of $B$ join $Q^+$ to $Q^-$ and are linearly ordered $b_1, b_2, \dots, b_b$ from the boundary arc $\Delta_1$ (containing $R^+$ and $P^-$) toward the opposite arc $\Delta_2$ (containing $P^+$ and $R^-$).

Now let $\gamma$ be the chord of any line $c \in C$, parameterized from $R^+$ to $R^-$. Since $R^+ \in \Gamma_1$ and $R^- \in \Gamma_2$, and $\gamma$ crosses each $a_i$ once transversely, once $\gamma$ exits the closed region between $\Gamma_1$ and $a_i$ it can never re-enter it. Hence $\gamma$ crosses $a_1, a_2, \dots, a_a$ in strictly increasing order along $\gamma$. Since $R^+ \in \Delta_1$ and $R^- \in \Delta_2$, $\gamma$ likewise crosses $b_1, b_2, \dots, b_b$ in strictly increasing order along $\gamma$.

Call a point in $H$ a *triple point* if it lies on one chord from each of $A, B, C$, and let $\tau(\ell)$ denote the number of triple points on $\ell$. Suppose some chord $\gamma \in C$ passes through a triple point $X = \gamma \cap a_1 \cap b_j$ on $a_1$ and also through a triple point $Y = \gamma \cap b_1 \cap a_i$ on $b_1$. Along $\gamma$ from $R^+$ to $R^-$:
- $X = \gamma \cap a_1 \le \gamma \cap a_i = Y$ (as $1 \le i$);
- $Y = \gamma \cap b_1 \le \gamma \cap b_j = X$ (as $1 \le j$).

Hence $X = Y = a_1 \cap b_1$. Because distinct chords of $C$ are disjoint in $H$, at most one $c \in C$ passes through $a_1 \cap b_1$. Each $c \in C$ contributes at most $1$ to $\tau(a_1)$ and at most $1$ to $\tau(b_1)$, and at most one $c \in C$ contributes to both; therefore
$$\tau(a_1) + \tau(b_1) \le c + 1.$$

On the other hand, $a_1$ contains the vertex $P = a_1 \cap \ell_0$, $b$ distinct intersections with $B$ (none equal to $P$ since $P \notin B$), and $c$ distinct intersections with $C$ (none equal to $P$), with exactly $\tau(a_1)$ coincidences between the $B$-intersections and $C$-intersections. Thus
$$K \ge v(a_1) \ge 1 + b + c - \tau(a_1) \implies \tau(a_1) \ge b + c + 1 - K.$$
Symmetrically, $\tau(b_1) \ge a + c + 1 - K$. Adding gives
$$a + b + 2c + 2 - 2K \le \tau(a_1) + \tau(b_1) \le c + 1 \implies N = 1 + a + b + c \le 2K.$$

### Case 2: $P, Q, R$ are non-collinear and at least one single-centre family is empty
Assume from now on that no line of $\mathcal{A}$ contains all three of $P, Q, R$. Define indicator variables $e_{PQ}, e_{QR}, e_{RP} \in \{0, 1\}$ where $e_{PQ} = 1$ iff $\mathcal{A}$ contains a joining line $\ell_{PQ}$ through $P$ and $Q$ (and similarly for $e_{QR}, e_{RP}$), and let $j = e_{PQ} + e_{QR} + e_{RP} \in \{0, 1, 2, 3\}$.

Partition the remaining lines of $L$ into three pairwise disjoint families:
- $A$: lines through $P$ avoiding $Q, R$, with $a = |A|$;
- $B$: lines through $Q$ avoiding $P, R$, with $b = |B|$;
- $C$: lines through $R$ avoiding $P, Q$, with $c = |C|$.

Then $N = a + b + c + j$. If $a = 0$, every line in $L$ passes through $Q$ or $R$, so by Lemma 1.1(4),
$$N = |\{\ell \in \mathcal{A} : Q \in \ell\} \cup \{\ell \in \mathcal{A} : R \in \ell\}| \le \deg(Q) + \deg(R) \le 2K.$$
The same holds if $b = 0$ or $c = 0$. Henceforth assume $a, b, c \ge 1$.

---

## 3. Sign Classes and the Spherical Restriction Lemmas

Fix arbitrary lifts $P^+, Q^+, R^+ \in S^2$ of $P, Q, R$, and write $P^- = -P^+$, $Q^- = -Q^+$, $R^- = -R^+$. Fix an orientation of $S^2$ (called the *standard orientation*).

For each $\ell \in A$, neither $Q^+$ nor $R^+$ lies on $\tilde{\ell}$. Define the sign $\sigma(\ell) \in \{+1, -1\}$ by setting $\sigma(\ell) = +1$ if $Q^+$ and $R^+$ lie in the same open hemisphere of $S^2 \setminus \tilde{\ell}$, and $\sigma(\ell) = -1$ if they lie in opposite open hemispheres. Define $\sigma(\ell)$ cyclically for $\ell \in B$ (using $R^+, P^+$) and $\ell \in C$ (using $P^+, Q^+$). This partitions
$$A = A_+ \sqcup A_-, \qquad B = B_+ \sqcup B_-, \qquad C = C_+ \sqcup C_-,$$
with sizes $a_\pm = |A_\pm|$, $b_\pm = |B_\pm|$, $c_\pm = |C_\pm|$. Call a point $X \in \mathbb{RP}^2$ a *triple point* if it is the intersection of one line from $A$, one from $B$, and one from $C$, and let $t(\ell)$ be the total number of triple points on $\ell$.

### Lemma 3.1 (Triple-point sign identity)
At every triple point $X = \ell_A \cap \ell_B \cap \ell_C$ with $\ell_A \in A$, $\ell_B \in B$, $\ell_C \in C$,
$$\sigma(\ell_A) \, \sigma(\ell_B) \, \sigma(\ell_C) = -1.$$

*Proof.* Let $\pi^{-1}(X) = \{X^+, X^-\}$. The three curves $\tilde{\ell}_A, \tilde{\ell}_B, \tilde{\ell}_C$ meet pairwise transversely at $\{X^+, X^-\}$ and nowhere else, cutting $S^2$ into six open lunes with vertices $X^+, X^-$. Because each curve separates the two open arcs of either other curve, the six open arcs from $X^+$ to $X^-$ appear in cyclic order around $X^+$ (up to renaming opposite arcs and reversing cyclic order) as
$$\alpha_1, \, \beta_1, \, \gamma_1, \, \alpha_2, \, \beta_2, \, \gamma_2,$$
where $\tilde{\ell}_A \setminus \{X^\pm\} = \alpha_1 \cup \alpha_2$ ($\alpha_2 = -\alpha_1$), $\tilde{\ell}_B \setminus \{X^\pm\} = \beta_1 \cup \beta_2$ ($\beta_2 = -\beta_1$), and $\tilde{\ell}_C \setminus \{X^\pm\} = \gamma_1 \cup \gamma_2$ ($\gamma_2 = -\gamma_1$).

Since $X \notin \{P, Q, R\}$, we have $P^+ \in \alpha_1 \cup \alpha_2$, $Q^+ \in \beta_1 \cup \beta_2$, $R^+ \in \gamma_1 \cup \gamma_2$. Set $s_A = +1$ if $P^+ \in \alpha_1$ and $-1$ if $P^+ \in \alpha_2$, and similarly define $s_B, s_C \in \{+1, -1\}$.
- $\tilde{\ell}_A$ separates $\{\beta_1, \gamma_1\}$ from $\{\beta_2, \gamma_2\}$, so $Q^+, R^+$ lie on the same side of $\tilde{\ell}_A$ iff $s_B = s_C$, i.e., $\sigma(\ell_A) = s_B s_C$.
- $\tilde{\ell}_B$ separates $\{\gamma_1, \alpha_2\}$ from $\{\gamma_2, \alpha_1\}$, so $R^+, P^+$ lie on the same side of $\tilde{\ell}_B$ iff $s_C = -s_A$, i.e., $\sigma(\ell_B) = -s_C s_A$.
- $\tilde{\ell}_C$ separates $\{\alpha_1, \beta_1\}$ from $\{\alpha_2, \beta_2\}$, so $P^+, Q^+$ lie on the same side of $\tilde{\ell}_C$ iff $s_A = s_B$, i.e., $\sigma(\ell_C) = s_A s_B$.

Multiplying gives $\sigma(\ell_A)\sigma(\ell_B)\sigma(\ell_C) = -s_A^2 s_B^2 s_C^2 = -1$. $\square$

Thus triple points occur only in the four admissible sign patterns (called *restrictions*):
$$R_1 = (A_-, B_+, C_+), \quad R_2 = (A_+, B_-, C_+), \quad R_3 = (A_+, B_+, C_-), \quad R_4 = (A_-, B_-, C_-).$$
For a restriction $R_m$ and a line $\ell$ belonging to one of its three classes, let $\tau_m(\ell)$ denote the number of triple points on $\ell$ formed by lines in $R_m$. Because the two restrictions containing a given sign class use disjoint sign classes from the other two families, every line $\ell$ in a sign class shared by $R_i$ and $R_j$ satisfies
$$t(\ell) = \tau_i(\ell) + \tau_j(\ell).$$

### Lemma 3.2 (Intrinsic spherical ordering and the six pair inequalities)
Let $(P', Q', R')$ be lifts of $(P, Q, R)$ to an oriented $2$-sphere $S^2$, and let $\mathcal{U} \subseteq A$, $\mathcal{V} \subseteq B$, $\mathcal{W} \subseteq C$ be nonempty subsets of sizes $p = |\mathcal{U}| \ge 1$, $q = |\mathcal{V}| \ge 1$, $r = |\mathcal{W}| \ge 1$ such that:
- every $u \in \mathcal{U}$ separates $Q'$ from $R'$ on $S^2$;
- every $v \in \mathcal{V}$ separates $R'$ from $P'$ on $S^2$;
- every $w \in \mathcal{W}$ separates $P'$ from $Q'$ on $S^2$.

For each $u \in \mathcal{U}$, let $H_{Q'}(u)$ be the open hemisphere of $S^2 \setminus \tilde{u}$ containing $Q'$ (and $-R'$), orient $\tilde{u}$ as the boundary of $H_{Q'}(u)$ (keeping $H_{Q'}(u)$ on its left), and let $\vec{u}^+$ denote the open arc of $\tilde{u}$ from $P'$ to $-P'$ with $H_{Q'}(u)$ on its left. Define $H_{R'}(v), \vec{v}^+$ (from $Q'$ to $-Q'$) and $H_{P'}(w), \vec{w}^+$ (from $R'$ to $-R'$) cyclically.

Then:
1. For all $u \in \mathcal{U}$, $v \in \mathcal{V}$, $w \in \mathcal{W}$, the arcs $\vec{u}^+$, $\vec{v}^+$, $\vec{w}^+$ intersect pairwise in single points, and every triple point $u \cap v \cap w$ lifts uniquely to a point in $\vec{u}^+ \cap \vec{v}^+ \cap \vec{w}^+$.
2. The binary relation $u \prec u' \iff \vec{u'}^+ \subset -H_{Q'}(u)$ is a strict total order $u_1 \prec u_2 \prec \dots \prec u_p$ on $\mathcal{U}$ (independent of $\mathcal{V}, \mathcal{W}$), and cyclically $v_1 \prec \dots \prec v_q$ on $\mathcal{V}$ (via $\vec{v'}^+ \subset -H_{R'}(v)$) and $w_1 \prec \dots \prec w_r$ on $\mathcal{W}$ (via $\vec{w'}^+ \subset -H_{P'}(w)$) are strict total orders.
3. Let $\tau(\ell)$ be the number of triple points on $\ell$ in $\mathcal{U} \times \mathcal{V} \times \mathcal{W}$. Then the six pair inequalities hold (including when $p = 1$, $q = 1$, or $r = 1$, in which case $u_1 = u_p$, $v_1 = v_q$, or $w_1 = w_r$):
$$\begin{aligned}
\tau(v_q) + \tau(w_1) &\le p + 1, & \tau(v_1) + \tau(w_r) &\le p + 1, \\
\tau(w_r) + \tau(u_1) &\le q + 1, & \tau(w_1) + \tau(u_p) &\le q + 1, \\
\tau(u_p) + \tau(v_1) &\le r + 1, & \tau(u_1) + \tau(v_q) &\le r + 1.
\end{aligned}$$

*Proof.*
(1) Take $u \in \mathcal{U}$ and $v \in \mathcal{V}$. The oriented arc $\vec{u}^+$ runs from $P' \in -H_{R'}(v)$ (right side of $\tilde{v}$) to $-P' \in H_{R'}(v)$ (left side of $\tilde{v}$), and meets $\tilde{v}$ at a unique point $y$ (since $\tilde{u} \cap \tilde{v} = \{y, -y\}$ and $-\vec{u}^+$ is the opposite open arc of $\tilde{u} \setminus \{P', -P'\}$). Because $\vec{u}^+$ crosses $\tilde{v}$ transversely from right to left at $y$, the oriented curve $\tilde{v}$ crosses $\vec{u}^+$ from left to right at $y$. Since $H_{Q'}(u)$ (containing $Q'$) is on the left of $\vec{u}^+$ and $-H_{Q'}(u)$ (containing $-Q'$) is on the right of $\vec{u}^+$, at $y$ the oriented curve $\tilde{v}$ passes from the $Q'$-hemisphere into the $(-Q')$-hemisphere. As $\tilde{v}$ meets $\tilde{u}$ only at $\{y, -y\}$, the open arc of $\tilde{v} \setminus \{Q', -Q'\}$ containing $y$ must start at $Q'$ and end at $-Q'$, which is $\vec{v}^+$. Thus $\vec{u}^+ \cap \vec{v}^+ = \{y\}$. By cyclic symmetry, $\vec{v}^+ \cap \vec{w}^+$ and $\vec{w}^+ \cap \vec{u}^+$ are singletons as well. If $u, v, w$ meet at a triple point $X$, then $\pi^{-1}(X)$ has a unique element $X^+ \in \vec{u}^+$; since $\vec{u}^+ \cap \tilde{v} = \vec{u}^+ \cap \vec{v}^+$ and $\vec{u}^+ \cap \tilde{w} = \vec{u}^+ \cap \vec{w}^+$, we have $X^+ \in \vec{u}^+ \cap \vec{v}^+ \cap \vec{w}^+$.

(2) Fix any $u \in \mathcal{U}$ (using $p \ge 1$). For every $v \in \mathcal{V}$, let $y_u(v)$ be the unique point of $\vec{u}^+ \cap \vec{v}^+$. Because $\vec{u}^+$ starts at $P' \in -H_{R'}(v)$, crosses $\tilde{v}$ once at $y_u(v)$, and ends at $-P' \in H_{R'}(v)$, the open sub-arc of $\vec{u}^+$ strictly before $y_u(v)$ lies in $-H_{R'}(v)$, and the open sub-arc strictly after $y_u(v)$ lies in $H_{R'}(v)$. For any two distinct $v, v' \in \mathcal{V}$, the curves $\tilde{v}$ and $\tilde{v}'$ meet only at $\{Q', -Q'\}$, so the connected open arc $\vec{v'}^+$ is disjoint from $\tilde{v}$ and hence lies entirely inside either $-H_{R'}(v)$ or $H_{R'}(v)$. Since $y_u(v') \in \vec{v'}^+$, we obtain the equivalence
$$v \prec v' \iff \vec{v'}^+ \subset -H_{R'}(v) \iff y_u(v') \in -H_{R'}(v) \iff y_u(v') <_{\vec{u}^+} y_u(v),$$
where $<_{\vec{u}^+}$ is the linear order along the simple arc $\vec{u}^+$ from $P'$ to $-P'$. Because the points $\{y_u(v) : v \in \mathcal{V}\}$ are pairwise distinct on $\vec{u}^+$, $<_{\vec{u}^+}$ is a strict total order on them, so $\prec$ is a strict total order $v_1 \prec v_2 \prec \dots \prec v_q$ on $\mathcal{V}$, independent of the choice of $u \in \mathcal{U}$, and **every** $\vec{u}^+$ crosses $\vec{v}_q^+, \vec{v}_{q-1}^+, \dots, \vec{v}_1^+$ in strictly decreasing order $v_q, v_{q-1}, \dots, v_1$.

Repeating the same argument for $\mathcal{W}$ along $\vec{u}^+$: each $w \in \mathcal{W}$ has $P' \in H_{P'}(w)$ and $-P' \in -H_{P'}(w)$, so the sub-arc of $\vec{u}^+$ before $z_u(w) \in \vec{u}^+ \cap \vec{w}^+$ lies in $H_{P'}(w)$ and the sub-arc after $z_u(w)$ lies in $-H_{P'}(w)$. Hence for distinct $w, w' \in \mathcal{W}$,
$$w \prec w' \iff \vec{w'}^+ \subset -H_{P'}(w) \iff z_u(w') \in -H_{P'}(w) \iff z_u(w) <_{\vec{u}^+} z_u(w').$$
Thus $\prec$ is a strict total order $w_1 \prec w_2 \prec \dots \prec w_r$ on $\mathcal{W}$, and **every** $\vec{u}^+$ crosses $\vec{w}_1^+, \vec{w}_2^+, \dots, \vec{w}_r^+$ in strictly increasing order $w_1, w_2, \dots, w_r$. By cyclic symmetry, $\prec$ is also a strict total order $u_1 \prec \dots \prec u_p$ on $\mathcal{U}$.

(3) Suppose $u \in \mathcal{U}$ passes through a triple point $X^+ = \vec{u}^+ \cap \vec{v}_q^+ \cap \vec{w}_k^+$ on $v_q$ and also through a triple point $Y^+ = \vec{u}^+ \cap \vec{v}_j^+ \cap \vec{w}_1^+$ on $w_1$. Along $\vec{u}^+$ from $P'$ to $-P'$:
- since $v_q$ is the first $\mathcal{V}$-crossing on $\vec{u}^+$ (even if $q = 1$), $X^+ = y_u(v_q) \le_{\vec{u}^+} y_u(v_j) = Y^+$;
- since $w_1$ is the first $\mathcal{W}$-crossing on $\vec{u}^+$ (even if $r = 1$), $Y^+ = z_u(w_1) \le_{\vec{u}^+} z_u(w_k) = X^+$.

Hence $X^+ = Y^+ = \vec{v}_q^+ \cap \vec{w}_1^+$. Because distinct lines of $\mathcal{U}$ meet only at $P$, at most one $u \in \mathcal{U}$ passes through $\vec{v}_q^+ \cap \vec{w}_1^+$. Each $u \in \mathcal{U}$ contributes at most $1$ to $\tau(v_q)$ and at most $1$ to $\tau(w_1)$, and at most one $u \in \mathcal{U}$ contributes to both, giving $\tau(v_q) + \tau(w_1) \le p + 1$.

Likewise, since $v_1$ is the last $\mathcal{V}$-crossing and $w_r$ is the last $\mathcal{W}$-crossing on every $\vec{u}^+$, any $u \in \mathcal{U}$ having triple points on both $v_1$ and $w_r$ must pass through $\vec{v}_1^+ \cap \vec{w}_r^+$, yielding $\tau(v_1) + \tau(w_r) \le p + 1$. Applying cyclic symmetry to $\mathcal{V}$ and $\mathcal{W}$ yields all six pair inequalities. (Note: when $p = 1$, $u_1 = u_p$ is simultaneously first and last among $\mathcal{U}$-crossings on every $\vec{v}^+$ and $\vec{w}^+$, so all six arguments remain valid verbatim; moreover, no auxiliary joining lines are ever introduced, so no degeneracy from an auxiliary line passing through a third centre can arise.) $\square$

### Lemma 3.3 (Consistent marked lines across restrictions)
When all six sign classes $A_\pm, B_\pm, C_\pm$ are nonempty, apply Lemma 3.2 to each of the four restrictions using the following lifted triples and orientations of $S^2$:
- $R_1 = (A_-, B_+, C_+)$: lifts $(-P^+, Q^+, R^+)$ with the **standard** orientation of $S^2$;
- $R_2 = (A_+, B_-, C_+)$: lifts $(P^+, -Q^+, R^+)$ with the **standard** orientation of $S^2$;
- $R_3 = (A_+, B_+, C_-)$: lifts $(P^+, Q^+, -R^+)$ with the **standard** orientation of $S^2$;
- $R_4 = (A_-, B_-, C_-)$: lifts $(P^+, Q^+, R^+)$ with the **opposite** orientation of $S^2$.

Then each of the four tuples satisfies the separation hypotheses of Lemma 3.2, and **every one of the six sign classes receives the exact same strict total order $\prec$ — and hence the exact same minimum and maximum lines — in both restrictions that contain it.**

*Proof.* Flipping one lift in $(P^+, Q^+, R^+)$ reverses the signs of the other two families and preserves the sign of the flipped vertex's family, so in all four cases each of the three classes separates the other two lifted centres.

Check the two types of shared sign classes for $A$ (the proofs for $B$ and $C$ are identical by cyclic symmetry):
1. **$A_+$ in $R_2 = (P^+, -Q^+, R^+)$ vs. $R_3 = (P^+, Q^+, -R^+)$ (both standard orientation):**
   For any $a \in A_+$, the hemisphere $H^{(3)}(a)$ contains $Q^+$ and $R^+$, whereas $H^{(2)}(a)$ contains $-Q^+$ and $-R^+$, so $H^{(2)}(a) = -H^{(3)}(a)$. On $\tilde{a} \setminus \{P^+, P^-\}$, the arc $\vec{a}^{(3)+}$ runs from $P^+$ to $P^-$ with $H^{(3)}(a)$ on its left, while the antipodal arc $-\vec{a}^{(3)+}$ runs from $P^-$ to $P^+$ with $H^{(3)}(a)$ on its left — hence, traversed in reverse from $P^+$ to $P^-$, $-\vec{a}^{(3)+}$ has $H^{(3)}(a)$ on its right, i.e., $-H^{(3)}(a) = H^{(2)}(a)$ on its left. Therefore $\vec{a}^{(2)+} = -\vec{a}^{(3)+}$ as point sets. For any $a, a' \in A_+$, applying the antipodal map gives
   $$a \prec^{(2)} a' \iff \vec{a'}^{(2)+} \subset -H^{(2)}(a) \iff -\vec{a'}^{(3)+} \subset H^{(3)}(a) \iff \vec{a'}^{(3)+} \subset -H^{(3)}(a) \iff a \prec^{(3)} a'.$$
   Hence $\prec^{(2)}$ and $\prec^{(3)}$ coincide identically on $A_+$.

2. **$A_-$ in $R_1 = (-P^+, Q^+, R^+)$ (standard orientation) vs. $R_4 = (P^+, Q^+, R^+)$ (opposite orientation):**
   For any $a \in A_-$, both $H^{(1)}(a)$ and $H^{(4)}(a)$ are the same open hemisphere containing $Q^+$ and $-R^+$. In $R_1$, $\vec{a}^{(1)+}$ is the arc of $\tilde{a}$ from $-P^+ = P^-$ to $P^+$ with $H^{(1)}(a)$ on its left (standard orientation). In $R_4$ (opposite orientation), $\vec{a}^{(4)+}$ is the arc of $\tilde{a}$ from $P^+$ to $P^-$ with $H^{(4)}(a)$ on its left in the opposite orientation, which is the right in the standard orientation — i.e., traversed from $P^-$ to $P^+$, it has $H^{(4)}(a) = H^{(1)}(a)$ on its left in the standard orientation. Thus $\vec{a}^{(4)+} = \vec{a}^{(1)+}$ as point sets, and $H^{(4)}(a) = H^{(1)}(a)$, so
   $$a \prec^{(4)} a' \iff \vec{a'}^{(4)+} \subset -H^{(4)}(a) \iff \vec{a'}^{(1)+} \subset -H^{(1)}(a) \iff a \prec^{(1)} a'.$$
   Hence $\prec^{(1)}$ and $\prec^{(4)}$ coincide identically on $A_-$.

By cyclic symmetry, $\prec^{(1)} = \prec^{(3)}$ on $B_+$, $\prec^{(2)} = \prec^{(4)}$ on $B_-$, $\prec^{(1)} = \prec^{(2)}$ on $C_+$, and $\prec^{(3)} = \prec^{(4)}$ on $C_-$. $\square$

---

## 4. Vertex Lower Bounds and the Empty Sign-Class Case

For any line $\ell \in A$, examine the distinct vertices on $\ell$ arising from $L$:
- the centre $P$ ($1$ vertex; no line of $B \cup C$ passes through $P$, and $P \notin \ell_{QR}$ by non-collinearity);
- if $e_{QR} = 1$, the intersection $\ell \cap \ell_{QR}$ ($1$ vertex; no $b \in B$ meets $\ell_{QR}$ away from $Q \notin \ell$, and no $c \in C$ meets $\ell_{QR}$ away from $R \notin \ell$, so $\ell \cap \ell_{QR}$ is distinct from $P$ and from all intersections of $\ell$ with $B \cup C$);
- $b$ pairwise distinct intersections with $B$ and $c$ pairwise distinct intersections with $C$, overlapping in exactly $t(\ell)$ triple points.

Therefore, for every $\ell \in A$, and cyclically for $\ell \in B$ and $\ell \in C$:
$$\begin{aligned}
\ell \in A &: \quad K \ge v(\ell) \ge 1 + e_{QR} + b + c - t(\ell) \implies t(\ell) \ge 1 + e_{QR} + b + c - K, \\
\ell \in B &: \quad K \ge v(\ell) \ge 1 + e_{RP} + a + c - t(\ell) \implies t(\ell) \ge 1 + e_{RP} + a + c - K, \\
\ell \in C &: \quad K \ge v(\ell) \ge 1 + e_{PQ} + a + b - t(\ell) \implies t(\ell) \ge 1 + e_{PQ} + a + b - K.
\end{aligned} \tag{1}$$

### Case 3: At least one of the six sign classes $A_\pm, B_\pm, C_\pm$ is empty
By symmetry of $\{P, Q, R\}$ and of flipping lifts, assume $A_- = \emptyset$, so $a_+ = a \ge 1$. Since $b, c \ge 1$, at least one of $b_+, b_-$ is positive and at least one of $c_+, c_-$ is positive.

- **Subcase 3a: $b_+ \ge 1$ and $c_- \ge 1$.**
  Consider the restriction $R_3 = (A_+, B_+, C_-)$, whose three classes are all nonempty. Because $A_- = \emptyset$, no triple point can belong to $R_1 = (A_-, B_+, C_+)$ or $R_4 = (A_-, B_-, C_-)$. Consequently, every triple point on any line $b \in B_+$ or $c \in C_-$ belongs to $R_3$, so $\tau_3(b) = t(b)$ for all $b \in B_+$ and $\tau_3(c) = t(c)$ for all $c \in C_-$. Applying Lemma 3.2 to $R_3$ (with lifts $(P^+, Q^+, -R^+)$) gives marked lines $v_q \in B_+$ and $w_1 \in C_-$ satisfying
  $$t(v_q) + t(w_1) = \tau_3(v_q) + \tau_3(w_1) \le a_+ + 1 = a + 1.$$
  Combining with (1) gives
  $$(1 + e_{RP} + a + c - K) + (1 + e_{PQ} + a + b - K) \le a + 1 \implies a + b + c + e_{RP} + e_{PQ} + 1 \le 2K.$$
  Since $e_{QR} \le 1$, we obtain $N = a + b + c + e_{PQ} + e_{QR} + e_{RP} \le 2K$.

- **Subcase 3b: $b_- \ge 1$ and $c_+ \ge 1$.**
  Identical to Subcase 3a using $R_2 = (A_+, B_-, C_+)$ (with lifts $(P^+, -Q^+, R^+)$), yielding $N \le 2K$.

- **Subcase 3c: Neither Subcase 3a nor Subcase 3b holds.**
  Since $b_++b_- \ge 1$ and $c_++c_- \ge 1$, either $b_+ = c_+ = 0$ (so only $A_+, B_-, C_-$ are nonempty) or $b_- = c_- = 0$ (so only $A_+, B_+, C_+$ are nonempty). In both cases every triple of nonempty classes has sign product $+1 \neq -1$, so by Lemma 3.1 there are no triple points at all ($t(\ell) = 0$ for all $\ell \in A \cup B \cup C$). Picking one line from each of $A, B, C$ and adding the three inequalities in (1) with $t = 0$ yields
  $$3 + j + 2(a + b + c) \le 3K \implies 2N = 2(a + b + c + j) \le 3K - 3 + j \le 3K.$$
  Since $K \ge 3$, $N \le \lfloor 3K/2 \rfloor < 2K$.

Thus, whenever any sign class is empty, $N \le 2K$.

---

## 5. All Six Sign Classes Nonempty: Upper Bound and Parity Exclusion

Now assume all six sign classes $A_\pm, B_\pm, C_\pm$ are nonempty. For each restriction $R_m$ ($m = 1, 2, 3, 4$), let $(p_m, q_m, r_m)$ be the sizes of its $A$-, $B$-, and $C$-classes, and let $t_m = p_m + q_m + r_m$. Because each of the six sign classes appears in exactly two restrictions,
$$\sum_{m=1}^4 t_m = 2(a_+ + a_- + b_+ + b_- + c_+ + c_-) = 2(a + b + c).$$

Apply Lemma 3.2 and Lemma 3.3 to each restriction $R_m$. Write $a_{\min}^+, a_{\max}^+ \in A_+$ for the $\prec$-minimum and $\prec$-maximum lines of $A_+$ (equal if $a_+ = 1$), and similarly $a_{\min}^-, a_{\max}^- \in A_-$, $b_{\min}^\pm, b_{\max}^\pm \in B_\pm$, and $c_{\min}^\pm, c_{\max}^\pm \in C_\pm$. By Lemma 3.3, these same lines serve as the marked minimum and maximum lines in both restrictions of their sign class.

In each restriction $R_m$, denote its six marked entries by $a_1^{(m)}, a_{\text{last}}^{(m)}, b_1^{(m)}, b_{\text{last}}^{(m)}, c_1^{(m)}, c_{\text{last}}^{(m)}$. Lemma 3.2(3) gives the six pair inequalities:
$$\begin{aligned}
\tau_m(b_{\text{last}}^{(m)}) + \tau_m(c_1^{(m)}) &\le p_m + 1, & \tau_m(b_1^{(m)}) + \tau_m(c_{\text{last}}^{(m)}) &\le p_m + 1, \\
\tau_m(c_{\text{last}}^{(m)}) + \tau_m(a_1^{(m)}) &\le q_m + 1, & \tau_m(c_1^{(m)}) + \tau_m(a_{\text{last}}^{(m)}) &\le q_m + 1, \\
\tau_m(a_{\text{last}}^{(m)}) + \tau_m(b_1^{(m)}) &\le r_m + 1, & \tau_m(a_1^{(m)}) + \tau_m(b_{\text{last}}^{(m)}) &\le r_m + 1.
\end{aligned} \tag{2}$$

Adding the six inequalities in (2) and dividing by $2$ gives, for each $m \in \{1, 2, 3, 4\}$,
$$\tau_m(a_1^{(m)}) + \tau_m(a_{\text{last}}^{(m)}) + \tau_m(b_1^{(m)}) + \tau_m(b_{\text{last}}^{(m)}) + \tau_m(c_1^{(m)}) + \tau_m(c_{\text{last}}^{(m)}) \le t_m + 3. \tag{3}$$

Summing (3) over $m = 1, 2, 3, 4$ and using Lemma 3.3 to pair the two restrictions of each sign class (so $\tau_2(a_{\min}^+) + \tau_3(a_{\min}^+) = t(a_{\min}^+)$, etc.; if a sign class has size $1$, its unique line is counted twice on the left, matching the two roles $a_{\min}$ and $a_{\max}$), we obtain
$$\sum_{\ell \in \{a_{\min}^\pm, a_{\max}^\pm\}} t(\ell) + \sum_{\ell \in \{b_{\min}^\pm, b_{\max}^\pm\}} t(\ell) + \sum_{\ell \in \{c_{\min}^\pm, c_{\max}^\pm\}} t(\ell) \le \sum_{m=1}^4 (t_m + 3) = 2(a + b + c) + 12. \tag{4}$$

Applying (1) to each of the $12$ marked roles (four in $A$, four in $B$, four in $C$) bounds the left-hand side of (4) from below by
$$4(1 + e_{QR} + b + c - K) + 4(1 + e_{RP} + a + c - K) + 4(1 + e_{PQ} + a + b - K) = 12 + 4j + 8(a + b + c) - 12K.$$

Comparing with (4) gives
$$12 + 4j + 8(a + b + c) - 12K \le 2(a + b + c) + 12 \implies 3(a + b + c) + 2j \le 6K.$$
Substituting $a + b + c = N - j$ yields
$$3N \le 6K + j. \tag{5}$$

### Immediate consequences of (5)
- Since $j \le 3$, we have $3N \le 6K + 3$, so $N \le 2K + 1$ in all cases.
- If any joining line is missing ($j \le 2$), then $3N \le 6K + 2$, and since $N$ is an integer, $N \le 2K$.

### Equality analysis when $N = 2K + 1$
Suppose $N = 2K + 1$. Then (5) forces $j = 3$ (all three joining lines $\ell_{PQ}, \ell_{QR}, \ell_{RP}$ belong to $\mathcal{A}$), $a + b + c = 2K - 2$, and equality in every step leading to (5):
1. All $24$ pair inequalities in (2) (six in each of $R_1, R_2, R_3, R_4$) are **equalities**.
2. All $12$ applications of (1) to the marked roles are **equalities**; using $e_{PQ} = e_{QR} = e_{RP} = 1$ and $a + b + c = 2K - 2$, this means:
   - $t(\ell) = b + c + 2 - K = K - a$ for $\ell \in \{a_{\min}^\pm, a_{\max}^\pm\}$;
   - $t(\ell) = a + c + 2 - K = K - b$ for $\ell \in \{b_{\min}^\pm, b_{\max}^\pm\}$;
   - $t(\ell) = a + b + 2 - K = K - c$ for $\ell \in \{c_{\min}^\pm, c_{\max}^\pm\}$.

#### Step 5.1: Equal sign classes and $K = p + q + r + 1$
In a single restriction $R_m$ with class sizes $(p_m, q_m, r_m)$, adding the last four equalities of (2), subtracting the first two, and dividing by $2$ gives
$$\tau_m(a_1^{(m)}) + \tau_m(a_{\text{last}}^{(m)}) = q_m + r_m - p_m + 1.$$
Summing this identity over the two restrictions $R_2 = (A_+, B_-, C_+)$ and $R_3 = (A_+, B_+, C_-)$ that contain $A_+$ yields
$$t(a_{\min}^+) + t(a_{\max}^+) = (b_- + c_+ - a_+ + 1) + (b_+ + c_- - a_+ + 1) = b + c - 2a_+ + 2.$$
Since $t(a_{\min}^+) = t(a_{\max}^+) = K - a$ (even when $a_+ = 1$, where $a_{\min}^+ = a_{\max}^+$) and $b + c + 2 = 2K - a$, we get
$$2(K - a) = 2K - a - 2a_+ \implies a = 2a_+.$$
Hence $a_+ = a_- = a/2$. By symmetry, $b_+ = b_- = b/2$ and $c_+ = c_- = c/2$. Setting $p = a_+$, $q = b_+$, $r = c_+$ (all $\ge 1$), every restriction $R_m$ has the same class sizes $(p, q, r)$, and
$$2K - 2 = a + b + c = 2p + 2q + 2r \implies K = p + q + r + 1 \ge 4.$$

#### Step 5.2: Parity of $K$
For each $m \in \{1, 2, 3, 4\}$, let $x_m = \tau_m(a_1^{(m)})$ (the triple-point count of $a_{\min}^-$ for $m \in \{1, 4\}$ and of $a_{\min}^+$ for $m \in \{2, 3\}$), and set $S = q + r - p + 1$. Solving the six equalities of (2) in $R_m$ in terms of $x_m$ gives:
$$\begin{aligned}
\tau_m(a_1^{(m)}) &= x_m, & \tau_m(a_{\text{last}}^{(m)}) &= S - x_m, \\
\tau_m(c_{\text{last}}^{(m)}) &= q + 1 - x_m, & \tau_m(b_1^{(m)}) &= p - q + x_m, \\
\tau_m(b_{\text{last}}^{(m)}) &= r + 1 - x_m, & \tau_m(c_1^{(m)}) &= p - r + x_m.
\end{aligned}$$
Moreover, $K - a = q + r - p + 1 = S$, $K - b = p + r - q + 1$, and $K - c = p + q - r + 1$.

Now take any pair of distinct restrictions $R_i, R_j$ ($1 \le i < j \le 4$); they share exactly one sign class, and by Lemma 3.3 they share the same $\prec$-minimum marked line in that class:
- $R_2, R_3$ share $a_{\min}^+$: $\quad x_2 + x_3 = t(a_{\min}^+) = K - a = S$.
- $R_1, R_4$ share $a_{\min}^-$: $\quad x_1 + x_4 = t(a_{\min}^-) = K - a = S$.
- $R_1, R_3$ share $b_{\min}^+$: $\quad (p - q + x_1) + (p - q + x_3) = t(b_{\min}^+) = p + r - q + 1 \implies x_1 + x_3 = S$.
- $R_2, R_4$ share $b_{\min}^-$: $\quad (p - q + x_2) + (p - q + x_4) = t(b_{\min}^-) = p + r - q + 1 \implies x_2 + x_4 = S$.
- $R_1, R_2$ share $c_{\min}^+$: $\quad (p - r + x_1) + (p - r + x_2) = t(c_{\min}^+) = p + q - r + 1 \implies x_1 + x_2 = S$.
- $R_3, R_4$ share $c_{\min}^-$: $\quad (p - r + x_3) + (p - r + x_4) = t(c_{\min}^-) = p + q - r + 1 \implies x_3 + x_4 = S$.

From $x_1 + x_2 = x_1 + x_3 = x_2 + x_3 = S$, we obtain $2x_1 = S$ (and $x_1 = x_2 = x_3 = x_4 = S/2$). Since $x_1 = \tau_1(a_{\min}^-)$ is an integer, $S = q + r - p + 1$ is even, so $q + r - p$ is odd, and
$$K = p + q + r + 1 = (q + r - p + 1) + 2p = 2(x_1 + p)$$
is **even** with $K \ge 4$.

Combining Cases 1–3 and Section 5 proves the complete upper bound:
- $f(2) \le 3$;
- $f(K) \le 2K$ for every odd $K \ge 3$;
- $f(K) \le 2K + 1$ for every even $K \ge 4$.

---

## 6. Sharp Constructions (Lower Bounds)

We realize all matching lower bounds by straight-line arrangements in $\mathbb{RP}^2$ (affine coordinates $(x, y)$ together with the line at infinity $\ell_\infty$, i.e. $z = 0$ in homogeneous coordinates $(x:y:z)$). In each construction below, the three distinct centres are
$$O = (0:0:1), \qquad P_\infty = (1:0:0), \qquad Q_\infty = (0:1:0),$$
and every line of the arrangement passes through at least one of $O, P_\infty, Q_\infty$ (while no point lies on all lines, since $O \notin \ell_\infty$, $P_\infty \notin \{x = 0\}$, $Q_\infty \notin \{y = 0\}$).

### 6.1. Even $K = 2m + 2$ ($m \ge 1$): $2K + 1 = 4m + 5$ lines
Choose any $m$ distinct positive real numbers $0 < u_1 < u_2 < \dots < u_m$, and form the arrangement $\mathcal{A}_{\text{even}}(m)$ of $4m + 5 = 2K + 1$ straight lines:
- three joining lines: $x = 0$, $y = 0$, $\ell_\infty$;
- two diagonals through $O$: $y = x$, $y = -x$;
- $2m$ vertical lines through $Q_\infty$: $x = u_i$ and $x = -u_i$ ($i = 1, \dots, m$);
- $2m$ horizontal lines through $P_\infty$: $y = u_i$ and $y = -u_i$ ($i = 1, \dots, m$).

All $4m + 5$ lines are distinct and covered by $\{O, P_\infty, Q_\infty\}$ (each of which has degree $\ge 4$, hence is a vertex). Count the distinct vertices on each line:
1. **$\ell_\infty$:** meets $y = 0, y = \pm u_i$ at $P_\infty$; meets $x = 0, x = \pm u_i$ at $Q_\infty$; meets $y = x$ at $(1:1:0)$; meets $y = -x$ at $(1:-1:0)$. Total: $4 \le 2m + 2 = K$.
2. **$x = 0$:** meets $\ell_\infty, x = \pm u_i$ at $Q_\infty$; meets $y = 0, y = \pm x$ at $O$; meets $y = \pm u_i$ at $(0, \pm u_i)$ ($2m$ distinct points). Total: $1 + 1 + 2m = 2m + 2 = K$.
3. **$y = 0$:** by $x \leftrightarrow y$ symmetry, $P_\infty$, $O$, and $(\pm u_i, 0)$. Total: $2m + 2 = K$.
4. **$y = x$:** meets $\ell_\infty$ at $(1:1:0)$; meets $x = 0, y = 0, y = -x$ at $O$; for each $i = 1, \dots, m$, meets both $x = u_i$ and $y = u_i$ at $(u_i, u_i)$ and meets both $x = -u_i$ and $y = -u_i$ at $(-u_i, -u_i)$. Total: $1 + 1 + 2m = 2m + 2 = K$.
5. **$y = -x$:** meets $\ell_\infty$ at $(1:-1:0)$, $O$, and $(u_i, -u_i), (-u_i, u_i)$ (each triple with $x = \pm u_i, y = \mp u_i$). Total: $1 + 1 + 2m = 2m + 2 = K$.
6. **$x = s u_k$ ($s \in \{+1, -1\}$, $1 \le k \le m$):** meets $\ell_\infty, x = 0, x = \pm u_j$ at $Q_\infty$; meets $y = 0$ at $(s u_k, 0)$; meets $y = \pm u_j$ at $(s u_k, \pm u_j)$ ($2m$ points); meets $y = x$ at $(s u_k, s u_k)$ and $y = -x$ at $(s u_k, -s u_k)$, both already counted among $(s u_k, \pm u_k)$. Total: $1 + 1 + 2m = 2m + 2 = K$.
7. **$y = s u_k$ ($s \in \{+1, -1\}$, $1 \le k \le m$):** by $x \leftrightarrow y$ symmetry, $2m + 2 = K$.

Thus every line has at most $K$ vertices, proving $f(K) \ge 2K + 1$ for every even $K \ge 4$.

### 6.2. Every $K \ge 3$: $2K$ lines
Choose any $K - 2 \ge 1$ distinct positive real numbers $0 < u_1 < u_2 < \dots < u_{K-2}$, and form the arrangement $\mathcal{A}_{\text{all}}(K)$ of $2K$ straight lines:
- three joining lines: $x = 0$, $y = 0$, $\ell_\infty$;
- one diagonal through $O$: $y = x$;
- $K - 2$ vertical lines through $Q_\infty$: $x = u_i$ ($i = 1, \dots, K - 2$);
- $K - 2$ horizontal lines through $P_\infty$: $y = u_i$ ($i = 1, \dots, K - 2$).

All $2K$ lines are distinct and covered by $\{O, P_\infty, Q_\infty\}$ (each of degree $\ge 3$). Count the distinct vertices on each line:
1. **$\ell_\infty$:** $P_\infty$, $Q_\infty$, $(1:1:0)$. Total: $3 \le K$.
2. **$x = 0$:** $Q_\infty$, $O$, $(0, u_i)$ for $i = 1, \dots, K - 2$. Total: $1 + 1 + (K - 2) = K$.
3. **$y = 0$:** $P_\infty$, $O$, $(u_i, 0)$ for $i = 1, \dots, K - 2$. Total: $K$.
4. **$y = x$:** $(1:1:0)$, $O$, and $(u_i, u_i)$ (each triple with $x = u_i, y = u_i$) for $i = 1, \dots, K - 2$. Total: $K$.
5. **$x = u_k$ ($1 \le k \le K - 2$):** $Q_\infty$, $(u_k, 0)$, and $(u_k, u_j)$ for $j = 1, \dots, K - 2$ (with $y = x$ meeting at $(u_k, u_k)$, already counted). Total: $K$.
6. **$y = u_k$ ($1 \le k \le K - 2$):** by $x \leftrightarrow y$ symmetry, $K$.

Thus every line has at most $K$ vertices, proving $f(K) \ge 2K$ for every $K \ge 3$ (and in particular for every odd $K \ge 3$).

Combining Sections 1–6 establishes $f(K) = 2K + 1$ for even $K \ge 4$, $f(K) = 2K$ for odd $K \ge 3$, and $f(2) = 3$. $\square$

---

## 7. Independent Computational Verification Summary

The standalone the external script performs the following exact checks (total runtime $\approx 12$s):
1. **Exact rational projective verification ($K = 2, \dots, 20$):** Using exact integer homogeneous coordinates in $\mathbb{P}^2(\mathbb{Q})$ (both integer $u_i = i$ and non-uniform rational parameters $u_i$), verifies vertex counts on every line, non-triviality, and three-centre coverage for the $K = 2$ triangle, the $2K$ construction for all $K \in \{3, \dots, 20\}$, and the $2K + 1$ construction for all even $K \in \{4, 6, \dots, 20\}$.
2. **Direct allowable-sequence (wiring-diagram) exhaustive search (zero Levi extension):** Confirms $(K=2, N=3)$ SAT, $(K=2, N=4)$ UNSAT, $(K=3, N=6)$ SAT, and $(K=3, N=7)$ UNSAT directly over allowable sequences.
3. **Exhaustive Levi/Delannoy-path Z3 search over all wiring diagrams covered by three vertices:** By Levi's extension lemma, cutting $\mathbb{RP}^2$ along a pseudoline $\ell^*$ through $P$ and $Q$ reduces every arrangement covered by $P, Q, R$ either to a $1$-quadrant ($R \in \ell^*$) or $4$-quadrant ($R \notin \ell^*$) system of non-crossing monotone Delannoy paths on the $(A, B)$-grid (including when $e_{QR} = 0$ or $e_{RP} = 0$, by Jordan-curve parity). Unpruned Z3 solving confirms:
   - $(K=3, N=7)$, $(K=4, N=10)$, and $(K=5, N=11)$: **0 solutions** (collinear and non-collinear);
   - $(K=7, N=15)$ with the balance condition imposed ($j = 3$, equal sign classes): **0 solutions** (completes in $< 0.1$s, no timeout);
   - Exhaustive equality enumeration for $(K=4, N=9)$ (unique triple-point pattern with $p = q = r = 1$) and $(K=6, N=13)$ (unique triple-point pattern with $(p, q, r) = (1, 2, 2)$), plus balanced $(K=8, N=17)$ (two patterns with $(p, q, r) \in \{(1, 3, 3), (2, 2, 3)\}$): every solution satisfies $j = 3$, equal sign classes, $K = p + q + r + 1$, all six pair equalities in all four restrictions, and constant $x_m$.
4. **Explicit wiring-diagram realization:** Sweeps the $K = 4$ ($N = 9$, $13$ vertices) and $K = 6$ ($N = 13$, $29$ vertices) constructions in $\mathbb{P}^2(\mathbb{Q})$ to verify their explicit allowable sequences.
