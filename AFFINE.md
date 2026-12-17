# A direct proof of the local density estimate used in Section 5

The [article](paper.pdf) uses [Pikhurko, Yang and Zhu, Corollary 1.4](https://arxiv.org/abs/2610.11757). The formalization adapts their finite-field method to the following specific input. The construction below proves what is needed for these parameters. The general Turán density theorem lies outside its scope.

Fix $0<\delta\le 1/2$. Suppose $t$ is sufficiently large in terms of $\delta$ and $r\ge t^5$. On every set of $n$ vertices there is a family $G$ of $r$-sets such that

$$
|G|\ge (1/2-\delta)\,\frac{t}{r+1}\binom nr,\qquad
\left|\{A\in G:A\subseteq S\}\right|\le t
\quad\text{for every } |S|=r+1.
$$

Call the latter condition a cap of $t$. The finite estimate is in [AffineAll.lean](formal/AffineAll.lean). [AffineDensity.lean](formal/AffineDensity.lean) specializes it to $(1024t)^{t+2}\le r+1$ and proves the precise input of [Transfer.lean](formal/Transfer.lean).

## One round on an auxiliary set

Write $\epsilon=\delta/8$, so $0<\epsilon\le 1/16$. Choose an integer $U\ge1$ with $\epsilon^3 U\ge1$. Take $t\ge 3U$ with $\epsilon t\ge 12U$. Put $N=r^2t$. Take $q$ to be the largest power of three at most $r/U$ and $K$ a field of size $q$. Write $\lambda=r/q$ and $h=\lceil(1+\epsilon)\lambda\rceil$. Then

$$
U\le\lambda<3U,\qquad
\frac1{q-1}\le\epsilon,\qquad
\frac{N}{q^3}\le\epsilon,\qquad
\frac{\lambda}{(h-\lambda)^2}\le\epsilon .
$$

Indeed $q>r/t\ge t^4$, $N/q^3=\lambda^3t/r\le 1/t$, and $\epsilon^3\lambda\ge1$. See [FieldCap](formal/FieldCap.lean), [CapRoom](formal/CapRoom.lean) and [CapCut](formal/CapCut.lean).

Start with **any** family $B$ of $r$-sets on $N$ labels. We will retain at least $(1-3\epsilon)|B|/q$ members with a cap of $2h$. All averages below are over finite uniform spaces. At each step choose an outcome at least as good as the average number of survivors, keeping the previous choices fixed.

1. Choose independent uniform columns $X_i\in K^r$. Retain $A$ when its columns are a basis. For any fixed nonzero coefficient vector the sum of its columns with these coefficients is uniform. The expected number of nonzero null vectors is therefore at most one. A singular matrix has at least $q-1$ such vectors. The loss is at most $1/(q-1)$ of the current family. See [ColumnRank](formal/ColumnRank.lean).
2. Choose independent uniform lifts $Y_i\in K^3$. For a retained $A$, let $f_A$ be the linear map sending $X_i$ to $Y_i$ on $A$. Require $Y_j\ne f_A(X_j)$ for every $j$ outside $A$. The union bound gives a loss of at most $N/q^3$. See [Extra](formal/Extra.lean).
3. Choose a uniform target $a\in K^r$. Require that the coordinate vector of $a$ in the basis indexed by $A$ has fewer than $h$ zeros. The vector is uniform, and the zero count has mean $\lambda$ and variance at most $\lambda$. Its upper tail is at most $\lambda/(h-\lambda)^2$. See [Spread](formal/Spread.lean) and [Short](formal/Short.lean).
4. Fix a nonsquare $d\in K$ and set $H(u,v,w)=u^2-dv^2-w$. Choose a common $z\in K$ and keep $A$ when $H(f_A(a))=z$. Some level keeps at least a $1/q$ fraction of the survivors.

The first three steps lose in total at most $3\epsilon |B|$ members. This gives the claimed size, formalized in [Rich](formal/Rich.lean).

## Why a simplex contains at most twice the zero budget

Take an $(r+1)$-set containing a retained $A$ and write it as $A\cup\{j\}$. Each retained face gives a coordinate vector for $a$, padded by zero at its omitted index. Let $b$ be its coordinate at $j$. The lift of this representation is

$$ f_A(a)+b\big(Y_j-f_A(X_j)\big). $$

The direction is nonzero by step 2. On this line the level equation has at most two solutions for $b$. If either of the first two directional coordinates is nonzero, the quadratic coefficient is nonzero since $d$ is a nonsquare. Otherwise the equation is linear with nonzero slope. For a fixed $b$ the padded vector is unique since the $A$ columns form a basis. Any omitted index must be one of its at most $h$ zeros. This proves the cap $2h$. See [Interpolate](formal/Interpolate.lean), [Paraboloid](formal/Paraboloid.lean), [Omissions](formal/Omissions.lean) and [Gate](formal/Gate.lean).

## Disjoint rounds and arbitrary orders

Run the construction on the remaining uncovered $r$-sets for up to $u=\lfloor t/(2h)\rfloor$ rounds. The resulting union has cap at most $t$. Stop as soon as its density reaches $\rho=(1-7\epsilon)t/(2r)$. Before that point at least a $1-\rho$ fraction is available. The bounds $hq\le (1+2\epsilon)r$ and $2h\le\epsilon t$ give $u/q\ge (1-3\epsilon)t/(2r)$. Since $\rho\le\epsilon$, the total guaranteed density if all rounds are needed is at least

$$
\frac{u(1-3\epsilon)}q(1-\rho)
\ \ge\ (1-3\epsilon)^2(1-\epsilon)\frac{t}{2r}\ \ge\ \rho .
$$

See [RepeatCap](formal/RepeatCap.lean) and [CapYield](formal/CapYield.lean).

Assign the original $n$ vertices independent uniform labels from the $N$ labels. A given $r$-set has a label collision with probability at most $r^2/N=1/t\le\epsilon$. Choose a labelling with at least the average number of injective $r$-sets. Randomly permute the labels and pull back the auxiliary family on the injective sets. Some permutation gives density at least $(1-\epsilon)\rho\ge(1/2-\delta)t/(r+1)$. On an $(r+1)$-set with distinct labels the cap is inherited. When two labels coincide, only the faces omitting one of those two indices can be injective. This also covers orders below $r$, where the cardinality bound is zero. See [Blow](formal/Blow.lean) and [Enlarge](formal/Enlarge.lean).

The two final theorem statements in [Full.lean](formal/Full.lean) have no density assumption.
