## 1. Main result

There is a genuinely subcubic deterministic algorithm for the rank-2 problem as stated, including arbitrary unary weights. The strongest general bound I can establish is

\[
\boxed{T_3(L)=L^{9/4+o(1)}.}
\]

The distinction between arbitrary unary weights and the purely bilinear problem turns out to be important.

| Problem                                            |      Deterministic upper bound |    Conditional lower bound |
| -------------------------------------------------- | -----------------------------: | -------------------------: |
| Rank-2 triangle, arbitrary unary weights           |               \(L^{9/4+o(1)}\) |             \(L^{2-o(1)}\) |
| Rank-2 triangle, zero unary weights                |                 \(L^{2+o(1)}\) |             \(L^{2-o(1)}\) |
| Rank-2 triangle, one set with affine unary weights |                 \(L^{2+o(1)}\) |             \(L^{2-o(1)}\) |
| Rank-2 \(4\)-clique                                |                 \(L^{3+o(1)}\) |         At least 3SUM-hard |
| Rank-2 \(g\)-clique, arbitrary coefficients        | \(L^{g-\Omega(\sqrt g)+o(1)}\) | Contains bounded \(g\)-SUM |
| Rank-2 \(g\)-clique, factorizable coefficients     |              \(L^{3g/4+o(1)}\) | Contains bounded \(g\)-SUM |

Here the lower bound for triangles assumes the standard integer 3SUM conjecture, and the generalizations treat \(g\) as fixed.

In particular, for your three proposed exponents,

- **\(2\)** is achievable in substantial special cases. I cannot establish it for unrestricted unary weights.
- **\(3/2\)** would refute the 3SUM conjecture.
- **\(6/5\)** would also refute the 3SUM conjecture.

There is an interesting gap of precisely \(1/4\) in the exponent between the general geometric upper bound and the conditional lower bound.

I'll derive these results and then compare the algorithmic paradigms.

---

## 2. The geometric reduction

Write \(r_a=r(a)\), \(q_a=q(a)\), \(u_a=u(a)\), and similarly for the other sets.

For every pair \((a,b)\), construct three integers

\[
\begin{aligned}
X*{ab}&=c*{CA}q*a+c*{BC}q*b,\\
Y*{ab}&=c*{CA}r_a+c*{BC}r*b,\\
Z*{ab}&=c\_{AB}(r_aq_b+q_ar_b)+u_a+u_b+K.
\end{aligned}
\]

The original equation becomes

\[
X*{ab}r_c+Y*{ab}q*c+Z*{ab}+u_c=0.
\]

Consequently, construct

- \(L^2\) points \(P*{ab}=(X*{ab},Y*{ab},Z*{ab})\in\mathbb R^3\),
- \(L\) planes \(H_c\) given by
  \[
  H_c=\{(X,Y,Z):r_cX+q_cY+Z+u_c=0\}.
  \]

We have the exact equivalence

\[
\boxed{
F(a,b,c)=0
\iff
P\_{ab}\in H_c.
}
\]

This is an unbalanced instance of Hopcroft's point-hyperplane incidence problem.

The reduction takes \(O(L^2)\) time and introduces no approximation or modular collisions.

### 2.1 Applying deterministic geometric cuttings

The standard offline point-hyperplane incidence bound in fixed dimension \(d\), obtainable through deterministic cuttings and duality, is

\[
T_d(m,n)=
\left(
(mn)^{d/(d+1)}+m+n
\right)(m+n)^{o(1)}.
\]

Here \(m\) denotes the number of points and \(n\) the number of hyperplanes.

Substituting \(d=3\), \(m=L^2\), and \(n=L\),

\[
\begin{aligned}
T_3(L^2,L)
&=
\left((L^3)^{3/4}+L^2+L\right)L^{o(1)}\\
&=L^{9/4+o(1)}.
\end{aligned}
\]

Thus

\[
\boxed{T\_{\mathrm{triangle}}(L)=L^{2.25+o(1)}.}
\]

### 2.2 Deriving the exponent explicitly

It is useful to derive the bound because it reveals exactly where the extra quarter exponent arises.

Construct a \(1/s\)-cutting of the \(L\) planes in three dimensions. The standard cutting theorem gives

- \(O(s^3)\) simplicial cells,
- at most \(L/s\) planes crossing each cell's interior,
- construction and conflict-list cost \(\widetilde O(Ls^2)\).

The query points can be distributed through a hierarchical cutting.

Choose

\[
s=L^{5/8}.
\]

The resulting parameters are

\[
\begin{aligned}
\#\text{cells}&=O(L^{15/8}),\\
\#\text{planes per cell}&=O(L^{3/8}),\\
\text{average points per cell}&=O(L^{1/8}).
\end{aligned}
\]

To handle uneven point distributions, divide the points inside each cell into groups of at most

\[
t=L^{1/8}.
\]

The total number of groups is bounded by

\[
O\left(s^3+\frac{L^2}{t}\right)
=O(L^{15/8}).
\]

Within each group, dualize again. We now have at most \(t\) planes and \(L/s\) query points. A full cutting of these \(t\) planes, together with point location, costs

\[
\widetilde O\left(t^3+\frac Ls\right)
=\widetilde O(L^{3/8}).
\]

Multiplying by the number of groups gives

\[
\widetilde O\left(L^{15/8}L^{3/8}\right)
=
\widetilde O(L^{18/8})
=
\widetilde O(L^{9/4}).
\]

The first cutting also costs

\[
\widetilde O(Ls^2)
=
\widetilde O(L^{9/4}).
\]

The exponents therefore balance exactly.

This argument uses classical deterministic cutting machinery, principally the efficient hierarchical cuttings developed by Chazelle. Allowing subpolynomial overhead also permits constructions using repeated deterministic \(\varepsilon\)-nets with polylogarithmic branching.

### 2.3 Exact equality and degeneracies

There is a technical issue worth addressing here. A plane might touch a cell boundary without crossing its interior, and the desired query point might lie precisely on that boundary.

This can be handled explicitly.

For every simplicial child cell, evaluate a candidate plane on the cell's vertices.

- If both positive and negative values occur, retain the plane in the interior conflict list.
- If every value is strictly positive or every value is strictly negative, discard it.
- Otherwise, the plane's intersection with the closed simplex is exactly the face spanned by its zero-valued vertices.

Mark such faces and check query points assigned to the cell for membership in them.

There are only constantly many faces per simplex in fixed dimension. This preserves the asymptotic complexity and handles coincident planes, repeated points, and lower-dimensional intersections.

All the original coordinates and coefficients have \(O(\log L)\) bits. Fixed-dimensional determinant predicates and intersections of a constant number of input hyperplanes can be implemented with exact rational arithmetic and polylogarithmic bit overhead. One can use fresh cuttings of the original conflict planes at recursive stages to avoid accumulating geometric coordinate complexity.

The subcubic bound therefore applies to the integer problem in your question.

---

## 3. Why removing the unary weights gives a quadratic algorithm

Suppose first that \(u_c=0\) for all \(c\in C\). The equation reduces to

\[
X*{ab}r_c+Y*{ab}q*c+Z*{ab}=0.
\]

We now have \(L\) points

\[
p_c=(r_c,q_c)\in\mathbb R^2
\]

and \(L^2\) lines

\[
\ell*{ab}:X*{ab}x+Y*{ab}y+Z*{ab}=0.
\]

The planar incidence bound gives

\[
\begin{aligned}
T_2(L,L^2)
&=
\left((L^3)^{2/3}+L^2+L\right)L^{o(1)}\\
&=L^{2+o(1)}.
\end{aligned}
\]

Hence

\[
\boxed{T\_{\mathrm{pure\ bilinear}}(L)=L^{2+o(1)}.}
\]

This extends considerably further.

### Affine unary weights

If, for just one of the three sets,

\[
u_c=\alpha r_c+\beta q_c+\gamma,
\]

then the equation becomes

\[
(X*{ab}+\alpha)r_c+
(Y*{ab}+\beta)q*c+
(Z*{ab}+\gamma)=0.
\]

The same planar algorithm applies.

More generally, it suffices that the lifted points

\[
(r_c,q_c,u_c)
\]

lie in any affine subspace of dimension at most two. This includes, for example, a set with constant \(q_c\) and completely arbitrary \(u_c\).

Even a union of \(L^{o(1)}\) affine planes is sufficient for a near-quadratic bound by solving the corresponding subproblems independently.

### Another quadratic special case

Let

\[
M=\left|\{P\_{ab}:a\in A,b\in B\}\right|
\]

be the actual number of distinct pair points.

After deduplicating the pair points, the running time becomes

\[
L^{2+o(1)}+(ML)^{3/4+o(1)}.
\]

Therefore,

\[
\boxed{M\le L^{5/3}\implies T(L)=L^{2+o(1)}.}
\]

This can be useful when the coordinates have additional additive structure.

### What obstructs the generalization?

An arbitrary unary weight contributes an independent third coordinate. The lifted points \((r_c,q_c,u_c)\) may occupy a genuinely three-dimensional configuration.

The exact rank-2 promise on the edge matrices imposes no restriction on that third coordinate.

This explains the loss in the ordinary geometric approach. It does not establish that the loss is unavoidable for algorithms exploiting the additional structure of the \(L^2\) pair points.

---

## 4. A very direct 3SUM lower bound

The exact matrix-rank requirement does not prevent a reduction from 3SUM.

Consider a tripartite 3SUM instance consisting of lists

\[
x_1,\ldots,x_L,\qquad
y_1,\ldots,y_L,\qquad
z_1,\ldots,z_L.
\]

We want to decide whether

\[
x_i+y_j+z_k=0.
\]

Set all three edge coefficients equal to one, and assign

\[
r(a_i)=r(b_i)=r(c_i)=L+i,
\qquad q(a_i)=q(b_i)=q(c_i)=1.
\]

Choose unary weights

\[
\begin{aligned}
u(a_i)&=x_i-2r(a_i),\\
u(b_j)&=y_j-2r(b_j),\\
u(c_k)&=z_k-2r(c_k).
\end{aligned}
\]

Set \(K=0\).

For every edge,

\[
w\_{AB}(a_i,b_j)=r(a_i)+r(b_j),
\]

and analogously for the other edges.

The complete triangle weight is therefore

\[
\begin{aligned}
F(a_i,b_j,c_k)
&=2r(a_i)+2r(b_j)+2r(c_k)\\
&\quad+x_i-2r(a_i)\\
&\quad+y_j-2r(b_j)\\
&\quad+z_k-2r(c_k)\\
&=x_i+y_j+z_k.
\end{aligned}
\]

### Every edge matrix has exact rank two

The matrix is

\[
W=\mathbf r\mathbf 1^\top+\mathbf 1\mathbf r^\top.
\]

It has rank at most two. For two distinct row values \(r_1,r_2\) and two distinct column values \(s_1,s_2\), the corresponding minor is

\[
\det
\begin{pmatrix}
r_1+s_1&r_1+s_2\\
r_2+s_1&r_2+s_2
\end{pmatrix}
=(r_1-r_2)(s_2-s_1)\ne0.
\]

Hence its rank is exactly two.

The reduction takes linear time and preserves \(O(\log L)\)-bit inputs, including the \(O(L^3)\) unary-weight bound for the corresponding bounded-integer 3SUM problem.

Thus

\[
\boxed{\text{3SUM}\le\_{\mathrm{fg}}\text{Rank-2 Zero-Weight Triangle}.}
\]

Under the standard bounded-integer 3SUM conjecture, this proves

\[
\boxed{T(L)\ge L^{2-o(1)}.}
\]

One can obtain the same hardness for the purely bilinear problem by taking \(r\) to be the original 3SUM values, \(q=1\), all coefficients equal to one, and all unary weights zero. The resulting triangle weight is twice the original sum. Distinct input values ensure exact rank two in each matrix.

Consequently, the quadratic upper bound for the purely bilinear case is conditionally optimal.

This also means that an \(L^{3/2+o(1)}\) or \(L^{6/5+o(1)}\) algorithm for your general problem would constitute a major breakthrough in fine-grained complexity.

---

## 5. Comparing the algorithmic paradigms

### 5.1 Algebraic geometry and polynomial partitioning

This gives the strongest general bound established above.

| Geometric formulation                                      |                 Time |
| ---------------------------------------------------------- | -------------------: |
| Fix \(a\), solve \(L\)-by-\(L\) point-plane incidence      |     \(L^{5/2+o(1)}\) |
| Combine all \((a,b)\) pairs, solve unbalanced 3D incidence | **\(L^{9/4+o(1)}\)** |
| Combine all pairs with a planar lifted vertex set          |   **\(L^{2+o(1)}\)** |

The key improvement comes from processing all \(L^2\) pair queries together.

The most promising remaining geometric question is whether their particular pair-generated structure enables an improvement over generic unbalanced point-plane incidence.

---

### 5.2 Fast multipoint evaluation and resultants

Define the polynomial

\[
P(X,Y,Z)=
\prod\_{c\in C}
(r_cX+q_cY+Z+u_c).
\]

The problem is exactly

\[
\exists(a,b)\quad P(X*{ab},Y*{ab},Z\_{ab})=0.
\]

Over a field whose characteristic exceeds the maximum absolute complete triangle weight, this is an exact equivalence.

The immediate difficulty is that a degree-\(L\) polynomial in three variables has

\[
\binom{L+3}{3}=\Theta(L^3)
\]

possible coefficients.

But batching provides a subcubic algorithm.

#### Block construction

Partition \(C\) into blocks of size \(b\), and construct

\[
P*j(X,Y,Z)=
\prod*{c\in C_j}
(r_cX+q_cY+Z+u_c).
\]

Each block polynomial has \(O(b^3)\) coefficients.

Using fast fixed-dimensional multivariate polynomial multiplication and multipoint evaluation, each block costs

\[
(b^3+L^2)^{1+o(1)}
\]

to construct and evaluate at all pair points.

The relevant theoretical machinery is the Kedlaya–Umans family of fast multivariate multipoint-evaluation algorithms.

There are \(L/b\) blocks, yielding

\[
T(b)=
\left(Lb^2+\frac{L^3}{b}\right)L^{o(1)}.
\]

Balancing the terms,

\[
Lb^2=\frac{L^3}{b}
\quad\Longrightarrow\quad
b=L^{2/3}.
\]

Therefore,

\[
\boxed{T\_{\mathrm{FME}}(L)=L^{7/3+o(1)}.}
\]

For the stated \(O(L^3)\) weight range, a sufficiently large prime field can also be constructed deterministically within this time budget using deterministic primality testing and known unconditional prime-gap bounds.

A literal square-root batching choice \(b=L^{1/2}\) gives \(L^{5/2+o(1)}\).

| Block size  | Resulting exponent |
| ----------- | -----------------: |
| \(L^{1/2}\) |            \(5/2\) |
| \(L^{2/3}\) |            \(7/3\) |
| \(L\)       |              \(3\) |

Resultants give another representation of the same product. The challenge is evaluating that implicitly represented product without paying for its full trivariate coefficient space.

The geometric cutting algorithm achieves a stronger bound because it restricts which factors need consideration at each query.

---

### 5.3 Fast matrix multiplication and tensor rank

Ordinary matrix rank is insufficient for the exact-weight predicate.

For example, consider

\[
r_i=i,\qquad q_i=i+1.
\]

Then the edge weights are

\[
w\_{ij}=2ij+i+j,
\]

an exact rank-2 matrix.

Introduce the generating-function matrix

\[
M(z)_{ij}=z^{w_{ij}}.
\]

We obtain

\[
M(z)
=
\operatorname{diag}(z^i)
\left[z^{2ij}\right]\_{i,j}
\operatorname{diag}(z^j).
\]

The central matrix is Vandermonde over \(\mathbb Q(z)\). Consequently,

\[
\boxed{\operatorname{rank}\_{\mathbb Q(z)}M(z)=L.}
\]

The rank has increased from two to full rank.

The same phenomenon occurs directly with equality indicators. Adding unary contributions \(-i(i+1)\) and \(-j(j+1)\) produces

\[
2ij+i+j-i(i+1)-j(j+1)=-(i-j)^2.
\]

Its zero indicator is the identity matrix, which also has rank \(L\).

#### Generating-function matrix multiplication

The conventional weighted-triangle method places monomials on the edges and computes the required coefficient of

\[
\operatorname{tr}
\left(M*{AB}(z)M*{BC}(z)M\_{CA}(z)\right).
\]

If the relevant polynomial degree range is \(W\), the direct fast matrix multiplication implementation costs approximately

\[
\widetilde O(WL^\omega).
\]

With \(W=\Theta(L^3)\), this is substantially worse than enumeration.

Rectangular matrix multiplication may help under additional decompositions or sparsity promises. The input rank alone supplies no corresponding rank bound on the transformed matrices.

---

### 5.4 Modular projection, lattice methods and FFT

There is a useful exact normalization of your problem.

Write

\[
a=c*{AB},\qquad b=c*{BC},\qquad c=c\_{CA},
\qquad D=abc.
\]

Define scaling factors

\[
d_A=ac,\qquad d_B=ab,\qquad d_C=bc.
\]

For each vertex \(x\) in set \(i\), define

\[
R_x=d_i r_x,\qquad
Q_x=d_i q_x,\qquad
U_x=D u_x-R_xQ_x.
\]

Expanding gives

\[
\boxed{
DF=
(R_a+R_b+R_c)(Q_a+Q_b+Q_c)
+U_a+U_b+U_c+DK.
}
\]

This turns the entire triangle problem into a three-set sum problem in \(\mathbb Z^3\), with the sum required to lie on a particular quadratic surface.

This normalization is useful for understanding precisely when FFT helps.

Let \(B_R,B_Q,B_U\) denote the widths of the respective possible coordinate-sum ranges. Three-dimensional convolution solves the problem in

\[
\widetilde O(L+B_RB_QB_U).
\]

Consequently, a near-quadratic algorithm follows whenever

\[
B_RB_QB_U\le L^{2+o(1)}.
\]

The unrestricted bit-length assumption does not guarantee this volume bound.

#### Modular filtering

Over a prime \(p\nmid D\), the same formulation permits a three-dimensional finite-group convolution of size \(p^3\).

For primes around \(P\), a nonzero \(O(\log L)\)-bit triangle weight is divisible by at most

\[
O\left(\frac{\log L}{\log P}\right)
\]

such primes.

Averaging over the primes in \([P,2P]\), the expected number of false-positive triples is therefore

\[
O\left(\frac{L^3\log L}{P}\right).
\]

This is attractive for \(P\approx L\), where the average number of false positives is near quadratic.

The difficulty is that the direct modular convolution then has size

\[
P^3\approx L^3.
\]

Even optimistically ignoring the additional cost of extracting witnesses from the convolution, balancing the two expressions gives

\[
P^3\approx\frac{L^3}{P}
\quad\Longrightarrow\quad
P\approx L^{3/4},
\]

and hence the familiar exponent

\[
L^{9/4}.
\]

This is a useful cost-model observation, not an independent proof of a deterministic reporting algorithm.

There is also a logical issue with combining modular decisions. A positive answer modulo every prime does not establish an integer solution, because different triples may witness different primes. For example, possible sums of \(5\) and \(7\) give positive decisions modulo \(5\) and modulo \(7\) while neither sum is zero.

Lattice and modular methods become more promising when additional arithmetic structure provides efficient candidate enumeration. Arbitrary vertex lists do not provide such a guarantee.

---

### 5.5 The proposed Heisenberg VOA crossing contraction

The proposed calculation is

\[
\rho=\frac1{\sqrt2},
\qquad S'=\rho S,
\]

followed by

\[
2^{0.50S'}
=
2^{S/(2\sqrt2)}
\approx 2^{0.353553S}.
\]

The arithmetic of the exponent is correct.

The substantive question is the validity and applicability of the contraction theorem.

**As a universal contraction bound for arbitrary explicitly represented tensors, it fails an input-size test.**

Consider a \(2\times2\) square tensor network with bond dimension \(D\) on each of its four edges. Its total shared edge entropy is

\[
S=4\log_2 D.
\]

The claimed running time would be

\[
2^{S/(2\sqrt2)}
=D^{\sqrt2}.
\]

Let one tensor be an arbitrary \(D\times D\) matrix \(M\) and the other three be all-ones matrices \(J\).

The contraction equals

\[
\operatorname{tr}(MJJJ)
=D^2\sum*{i,j}M*{ij}.
\]

An exact algorithm must inspect every entry of arbitrary \(M\) in the worst case, requiring at least \(D^{2-o(1)}\) time in a standard model.

Since

\[
\sqrt2<2,
\]

the claimed universal contraction estimate cannot cover arbitrary dense tensors without further qualifications.

A theorem restricted to specially represented tensors could evade this objection. Applying such a theorem here would require establishing all of the following.

1. An explicit tensor representation of the complete integer equality predicate.
2. A proof that its tensors belong to the restricted class.
3. A bound on the actual total shared edge bits \(S\).
4. The cost of constructing and transforming the tensors.
5. The cost of extracting the exact zero-weight coefficient.
6. A proof that crossing contraction preserves the required arithmetic and introduces no unaccounted bond dimensions.

The full-rank Vandermonde example above makes the third point particularly important.

#### What the proposed exponent would imply conditionally

Suppose one could construct an admissible network with

\[
S=\sigma\log_2 L+o(\log L)
\]

and perform \(L^{\mu+o(1)}\) contractions, each satisfying the proposed bound.

The resulting contraction cost would be

\[
L^{\mu+\sigma/(2\sqrt2)+o(1)}.
\]

For a single contraction, the required bit budgets would be

| Desired exponent |         Maximum \(\sigma\) |
| ---------------- | -------------------------: |
| \(2\)            |    \(4\sqrt2\approx5.657\) |
| \(3/2\)          |    \(3\sqrt2\approx4.243\) |
| \(6/5\)          | \(12\sqrt2/5\approx3.394\) |

These are useful necessary budget calculations under that hypothesis.

Any valid end-to-end implementation achieving an exponent below two would also have to overcome the explicit 3SUM reduction.

I would therefore treat this contraction proposal as an independent theorem requiring proof before using it as an algorithmic upper bound.

---

## 6. Generalizing to rank-2 \(g\)-Clique

There is a stronger general result than fixing \(g-3\) vertices and repeatedly applying the triangle algorithm.

The important parameter is the rank of the **coefficient matrix crossing a partition of the vertices**.

### 6.1 Partition the variables

Partition the \(g\) sets into two groups \(I,J\), with

\[
|I|=k,\qquad |J|=g-k,\qquad k\le g/2.
\]

Let

\[
C*{I,J}=(c*{ij})\_{i\in I,j\in J}
\]

be the matrix of coefficients crossing the partition, and suppose

\[
h=\operatorname{rank}(C\_{I,J}).
\]

Factor it as

\[
C\_{I,J}=UV^\top,
\]

where \(U\) and \(V\) each have \(h\) columns.

For a tuple \(x\) from group \(I\), collect its coordinates into vectors \(r_I,q_I\). Let \(F_I(x)\) contain all internal contributions, including unary weights.

Define \(F_J(y)\) analogously.

The complete equation becomes

\[
\begin{aligned}
F(x,y)
={}&F_I(x)+F_J(y)+K\\
&+(U^\top r_I)\cdot(V^\top q_J)\\
&+(U^\top q_I)\cdot(V^\top r_J).
\end{aligned}
\]

Therefore each left tuple determines a point

\[
P_x=
\left(
U^\top r_I,\,
U^\top q_I,\,
F_I(x)
\right)
\in\mathbb Q^{2h+1},
\]

and each right tuple determines a hyperplane in the same dimension.

The numbers of points and hyperplanes are

\[
m=L^k,\qquad n=L^{g-k}.
\]

Applying the incidence theorem in dimension \(d=2h+1\) gives

\[
\boxed{
T\_{g,k,h}(L)=
L^{\max\left\{
k,\,
g-k,\,
g\frac{2h+1}{2h+2}
\right\}+o(1)}.
}
\]

This is a general reusable bound. It accounts for arbitrary internal interactions inside the two groups.

### 6.2 Arbitrary coefficients

Since \(h\le k\),

\[
T\_{g,k}(L)
\le
L^{\max\left\{
g-k,\,
g-\frac{g}{2k+2}
\right\}+o(1)}.
\]

Equivalently,

\[
\boxed{
T\_{g,k}(L)
\le
L^{g-\min\left\{
k,\frac{g}{2k+2}
\right\}+o(1)}.
}
\]

Already choosing \(k=1\) proves

\[
T_g(L)\le
L^{\max\{g-1,3g/4\}+o(1)}.
\]

In particular,

\[
\boxed{T_g(L)\le L^{g-1+o(1)}\qquad(g\ge4).}
\]

To optimize over \(k\), balance

\[
k\approx\frac{g}{2k+2}.
\]

Solving,

\[
k\approx\frac{\sqrt{1+2g}-1}{2}.
\]

With integer rounding, this gives the general geometric bound

\[
\boxed{
T_g(L)\le
L^{g-\sqrt{g/2}+O(1)+o(1)}.
}
\]

Here the \(O(1)\) accounts for rounding and the constant-order difference in the balancing expression.

Some explicit exponents follow.

| \(g\) | Brute force | Best guaranteed geometric exponent from this split |
| ----: | ----------: | -------------------------------------------------: |
|     3 |       \(3\) |                                       \(9/4=2.25\) |
|     4 |       \(4\) |                                              \(3\) |
|     5 |       \(5\) |                                              \(4\) |
|     6 |       \(6\) |                                              \(5\) |
|     7 |       \(7\) |                               \(35/6\approx5.833\) |
|     8 |       \(8\) |                               \(20/3\approx6.667\) |
|    10 |      \(10\) |                               \(25/3\approx8.333\) |
|    12 |      \(12\) |                                             \(10\) |
|    16 |      \(16\) |                                             \(14\) |

Thus the answer to whether the generalization admits a strictly faster exponent than \(L^g\) is unequivocally **yes**.

### 6.3 Factorizable coefficients

Suppose the coefficients have the form

\[
c\_{ij}=\lambda_i\lambda_j
\]

or, more generally, admit a rank-one crossing matrix across a suitably balanced partition.

Then \(h=1\) independently of the group sizes.

The incidence dimension remains three, and using a balanced partition gives

\[
T_g(L)
\le
L^{\max\{\lceil g/2\rceil,3g/4\}+o(1)}.
\]

For \(g\ge3\),

\[
\boxed{T_g(L)=O(L^{3g/4+o(1)}).}
\]

This is a substantially stronger asymptotic saving.

More generally, any balanced split with crossing rank bounded by a constant \(h\) gives

\[
\boxed{
T_g(L)\le
L^{g(1-1/(2h+2))+o(1)}.
}
\]

This suggests optimizing the partition by its actual crossing rank, rather than considering group size alone.

### 6.4 Fast matrix multiplication for larger \(g\)

There is another upper bound worth including when \(g\) becomes large.

For \(g=3t\), partition the vertices into three groups of \(t\) vertices each. Each group becomes a supervertex set of size

\[
N=L^t.
\]

Internal group contributions can be assigned to the corresponding supervertices, while all interactions between two groups form a superedge weight.

The result is an ordinary weighted triangle problem on three sets of size \(N\).

If the total relevant weight range is \(W\), polynomial matrix multiplication gives

\[
T_g(L)\le \widetilde O(WL^{\omega g/3}).
\]

Under the stated \(W=O(L^3)\) range,

\[
\boxed{
T_g(L)\le L^{\omega g/3+3+o(1)}.
}
\]

For arbitrary \(g\), fixing the remainder after dividing \(g\) by three gives

\[
T_g(L)\le
L^{g-(3-\omega)\lfloor g/3\rfloor+3+o(1)}.
\]

For sufficiently large fixed \(g\), this improves on the unrestricted geometric bound. Its saving grows linearly with \(g\), though it has a substantial additive cost from the weight range.

The strongest bound among these approaches is obtained by minimizing over the geometric partitions and the grouped matrix multiplication algorithm.

---

## 7. Conditional lower bounds for \(g\)-Clique

The 3SUM reduction extends directly to \(g\)-SUM.

Given \(g\) lists with input values \(x\_{i,j}\), set

\[
r*{i,j}=L+j,\qquad q*{i,j}=1.
\]

For arbitrary fixed nonzero coefficients, define

\[
\lambda*i=\sum*{k\ne i}c\_{ik},
\]

using the symmetric interpretation of the coefficients, and choose

\[
u*{i,j}=x*{i,j}-\lambda*i r*{i,j}.
\]

Then

\[
\begin{aligned}
&\sum*{i<j}c*{ij}(r_iq_j+q_ir_j)
+\sum_i u_i\\
&=\sum_i\lambda_i r_i+
\sum_i(x_i-\lambda_i r_i)\\
&=\sum_i x_i.
\end{aligned}
\]

Every edge matrix still has exact rank two.

Therefore,

\[
\boxed{
g\text{-SUM}\le\_{\mathrm{fg}}
\text{Rank-2 }g\text{-Clique}
}
\]

for the corresponding allowed integer range.

Under a \(g\)-SUM conjecture with matching input bounds, the resulting conditional lower bound is

\[
L^{\lceil g/2\rceil-o(1)}.
\]

There is an important range qualification here. If all original \(g\)-SUM numbers are restricted to \(O(L^3)\), scalar FFT already gives an \(L^{3+o(1)}\) algorithm for fixed \(g\). Consequently, the usual larger-universe \(g\)-SUM conjecture cannot simply be imported for every \(g\).

The reduction itself remains valid, and the 3SUM lower bound continues to apply by padding the remaining vertex groups with zero contributions.

### Relation to Hopcroft's problem

The rank-2 triangle formulation also contains balanced instances of three-dimensional point-plane incidence.

Take a neutral vertex in \(B\) with zero coordinates and unary weight. Encode an input plane

\[
\alpha x+\beta y+z+\gamma=0
\]

as an \(A\)-vertex with

\[
r_a=\beta,\qquad q_a=\alpha,\qquad u_a=\gamma,
\]

and encode an input point \((x,y,z)\) as a \(C\)-vertex with

\[
r_c=x,\qquad q_c=y,\qquad u_c=z.
\]

With unit coefficients, the triangle equation is exactly the incidence equation.

Independent dummy coordinates with sufficiently large positive unary penalties can enforce the exact rank-two promise and equal set sizes without introducing additional solutions.

This establishes a geometric connection, although the 3SUM reduction provides the stronger relevant conditional lower bound for the triangle problem.

---

## 8. Where the genuinely interesting unresolved problem lies

The central mathematical structure can be expressed in a particularly compact form.

After the normalization in Section 5.4, define

\[
\mathcal A,\mathcal B,\mathcal C\subseteq\mathbb Z^3
\]

and the fixed quadratic surface

\[
\mathcal H=
\{(x,y,z):xy+z+DK=0\}.
\]

The problem is precisely

\[
\boxed{
(\mathcal A+\mathcal B+\mathcal C)\cap\mathcal H
\ne\varnothing.
}
\]

Equivalently, it is incidence between the pair-sum set

\[
\mathcal A+\mathcal B
\]

and the \(L\) translates

\[
\{\mathcal H-c:c\in\mathcal C\}.
\]

A common quadratic coordinate transformation linearizes these translates into the planes used earlier.

The generic geometric algorithm expands the pair-sum set into \(L^2\) points. At that stage it largely forgets that these points were generated from only \(2L\) original vectors.

**That pair-sum structure is the main remaining opportunity for a near-quadratic algorithm.**

The problem has three especially relevant features.

1. The input contains only \(O(L)\) independent vertex records.
2. The \(L^2\) geometric queries arise from a common additive construction.
3. All the queried surfaces are translates of a single quadratic surface.

An algorithm exploiting these properties simultaneously might improve on generic point-plane incidence. The ordinary rank argument, generic multipoint evaluation, and generic cutting analysis do not yet provide that improvement.

## Final assessment

For unrestricted unary weights, the rigorous bounds established here are

\[
\boxed{
L^{2-o(1)}
\ \underset{\text{3SUM conjecture}}{\le}\
T\_{\mathrm{Rank2\text{-}ZWT}}(L)
\ \le\
L^{9/4+o(1)}.
}
\]

For the purely bilinear problem, the bounds match up to subpolynomial factors under the same conjecture,

\[
\boxed{
T\_{\mathrm{pure\ bilinear}}(L)=L^{2+o(1)}
\quad\text{conditionally optimal}.
}
\]

For arbitrary fixed \(g\), a reusable unconditional upper bound is

\[
\boxed{
T*g(L)\le
L^{
g-\displaystyle\max*{1\le k\le\lfloor g/2\rfloor}
\min\left(k,\frac{g}{2k+2}\right)
+o(1)
}.
}
\]

The rank-two structure therefore decisively breaks the cubic triangle barrier and the \(L^g\) enumeration barrier.

The remaining triangle question is whether the exponent can be reduced from \(9/4\) to \(2\) for arbitrary unary weights. I do not have a proof closing that gap. The stronger proposed exponents \(3/2\) and \(6/5\) face an explicit fine-grained hardness reduction, even on a particularly simple exact-rank-two subclass.
