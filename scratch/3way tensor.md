There is a distinction here that changes the answer substantially. The ordinary tensor rank, the rank of a matrix-multiplication tensor obtained by grouping the legs, and the minimum number of terms in a decomposition that permits different bipartitions have different asymptotic exponents.

**For the mixed-bipartition interpretation of crossing, I obtain an upper bound strictly below \(1/\sqrt2\).** The construction uses asymmetric four-point interpolation followed by composition. The asymmetry of the two intermediate rank budgets is essential.

For the conventional Coppersmith–Winograd laser route, I obtain an obstruction in the other direction.

Here is my summary. I normalize the exponent by the logarithm of the product of the dimensions of the independent identity pairs.

| Tensor and permitted cuts                                                  |                                       Normalized exponent or bound |
| -------------------------------------------------------------------------- | -----------------------------------------------------------------: |
| Ordinary rank of \(I_N^{\otimes 3}\)                                       |                                                              \(1\) |
| Three-party matrix-multiplication grouping                                 |                                                       \(\omega/3\) |
| Standard laser route through \(CW_q^{\otimes m}\) to matrix multiplication |                                                    \(\ge 0.72268\) |
| Two identity pairs, two crossing cuts                                      | \(1/\sqrt2\approx0.707107\), using your two-way optimality premise |
| Three identity pairs, three distinct transversal cuts                      |                                     **\(\le 2/3\approx0.666667\)** |
| Three identity pairs, all four transversal cuts                            |                                 **\(\le1/\sqrt3\approx0.577350\)** |
| Eight-corner cube, four antipodal identity pairs, three coordinate cuts    |                                 **\(\le1/\sqrt3\approx0.577350\)** |

The last three bounds match the corresponding Euclidean vector optimizations. I will distinguish carefully between computing those optimizations and proving that they lower-bound every unrestricted mixed-cut decomposition.

---

# 1. We need to specify the crossing-rank measure

Let

\[
T*d(N)=\prod*{i=1}^d\delta\_{x_i,y_i}.
\]

This is an order-\(2d\) tensor containing \(d\) independent identity pairs.

A transversal bipartition chooses exactly one endpoint of each pair. Represent it by a sign vector

\[
s\in\{+1,-1\}^d,
\]

where \(s\) and \(-s\) describe the same unordered bipartition.

For example, for \(d=3\),

\[
s=(+,+,-)
\]

describes the cut

\[
(x_1,x_2,y_3)\mid(y_1,y_2,x_3).
\]

Given a permitted collection of cuts \(\mathcal S\), define

\[
R*{\mathcal S}(T)
=
\min\left\{
\sum*{s\in\mathcal S}\operatorname{rank}_s(T_s):
T=\sum_{s\in\mathcal S}T_s
\right\},
\]

where \(\operatorname{rank}\_s\) is ordinary matrix rank after flattening along \(s\).

Equivalently, every individual summand can factor along any one permitted cut.

Define

\[
\rho*{\mathcal S}
=
\limsup*{N\to\infty}
\frac{\log R\_{\mathcal S}(T_d(N))}
{d\log N}.
\]

This is the interpretation under which the partial-transpose crossing problem makes sense.

For \(d=2\), the decomposition is

\[
\delta*{x_1,y_1}\delta*{x*2,y_2}
=
\sum*{\alpha=1}^{r*+}
A*\alpha(x*1,x_2)B*\alpha(y_1,y_2)

- \sum*{\beta=1}^{r*-}
  C*\beta(x_1,y_2)D*\beta(y_1,x_2).
  \]

The corresponding balanced upper bound is

\[
r*+,r*-\le N^{\sqrt2+o(1)}.
\]

For \(d=3\), there are four possible transversal bipartitions,

\[
+++,\quad ++-,\quad +-+,\quad +--.
\]

A family of three independent cuts can be represented, up to relabeling, by

\[
\mathcal S_3=\{+++,\ ++-,\ +-+\}.
\]

An eight-corner cube is a different object. With identity pairs joining opposite corners, it has **four** independent identity pairs and three coordinate bipartitions,

\[
\mathcal S\_{\rm cube}
=
\left\{
\begin{pmatrix}+&+&+&+\end{pmatrix},
\begin{pmatrix}+&+&-&-\end{pmatrix},
\begin{pmatrix}+&-&+&-\end{pmatrix}
\right\}.
\]

This distinction between six and eight legs matters quantitatively.

There is another important qualification. A balanced bipartition of six legs need not split all three identity pairs. For example,

\[
(x_1,y_1,x_2)\mid(y_2,x_3,y_3)
\]

has flattening rank just \(N\). Consequently, the requirement that every permitted crossing cut separate every identity pair is essential to the intended problem.

---

# 2. What the standard rank and spectral invariants actually say

## 2.1 Ordinary tensor rank

For \(T_d(N)\), ordinary tensor rank is exactly

\[
R(T_d(N))=N^d.
\]

The upper bound follows from expanding the \(d\) identities.

The lower bound follows from the flattening

\[
(x_1,\dots,x_d)\mid(y_1,\dots,y_d),
\]

which is the \(N^d\times N^d\) identity matrix.

The same argument applies to every tensor power, so

\[
\widetilde R(T_d(N))=N^d.
\]

In particular,

\[
\widetilde R(I_N^{\otimes2})=N^2,
\qquad
\widetilde R(I_N^{\otimes3})=N^3.
\]

Thus the \(N^{\sqrt2}\) statement in your premise must refer to a different rank measure, such as the mixed-bipartition rank above.

## 2.2 Ordinary slice rank

For the ungrouped order-\(2d\) tensor,

\[
\boxed{\operatorname{SR}(T_d(N))=N.}
\]

The upper bound follows by slicing on one leg.

For the lower bound, suppose fewer than \(N\) slices suffice. Collect the slice vectors on each individual leg, and choose dual subspaces annihilating those vectors.

The sum of their codimensions is less than \(N\). In every identity pair, the two selected dual subspaces therefore have codimensions summing to less than \(N\). Their identity pairing cannot vanish identically.

Choosing a nonzero pairing independently for every identity pair produces a nonzero evaluation of \(T_d(N)\), while annihilating every purported slice. This is a contradiction.

For \(d=3\), the normalized ordinary slice-rank exponent is consequently

\[
\frac13.
\]

Ordinary slice rank alone cannot give the proposed \(1/\sqrt2\) mixed-crossing obstruction.

## 2.3 Why the Strassen spectrum does not automatically settle mixed rank

Ordinary asymptotic tensor rank is defined in a tensor semiring with a fixed set of parties and fixed admissible local transformations.

Mixed-cut rank allows a different partition for every summand.

There is a concrete compositional problem. If

\[
T=A*++A*-
\]

and

\[
U=B*++B*-,
\]

then tensoring the decompositions produces the four combinations

\[
A*+\otimes B*+,\quad
A*+\otimes B*-,\quad
A*-\otimes B*+,\quad
A*-\otimes B*-.
\]

The two middle terms generally use new bipartitions after the corresponding legs are grouped together.

The ordinary submultiplicativity and spectral characterizations cannot simply be carried over without addressing this issue.

---

# 3. Coppersmith–Winograd and the \(1/\sqrt2\) barrier

There is a natural three-party grouping of the six-leg identity tensor,

\[
\sum\_{i,j,k}
(e_i\otimes e_j)
\otimes
(e_j\otimes e_k)
\otimes
(e_k\otimes e_i).
\]

This is exactly the square matrix-multiplication tensor

\[
\langle N,N,N\rangle.
\]

Its asymptotic exponent under ordinary three-party tensor rank is \(\omega\), giving the normalized ratio

\[
\rho\_{\rm MM}=\frac{\omega}{3}.
\]

To get below \(1/\sqrt2\), one would need

\[
\frac{\omega}{3}<\frac1{\sqrt2},
\]

or

\[
\boxed{\omega<\frac{3}{\sqrt2}\approx2.12132034.}
\]

The bound \(\omega<2.3716\) gives only

\[
\rho\_{\rm MM}<0.790534.
\]

There is a stronger obstruction specifically for the standard \(CW_q\) route.

## 3.1 A direct derivation of the CW spectral barrier

Write the big Coppersmith–Winograd tensor as

\[
CW*q=
\sum*{i=1}^q
\left(
x_0y_iz_i+
x_iy_0z_i+
x_iy_iz_0
\right)

- x*{q+1}y_0z_0+
  x_0y*{q+1}z*0+
  x_0y_0z*{q+1}.
  \]

Assign degrees

\[
\deg 0=0,\qquad
\deg i=1\quad(1\le i\le q),\qquad
\deg(q+1)=2.
\]

Every monomial has total degree two.

In \(CW_q^{\otimes m}\), every supported monomial has total degree \(2m\). Consequently, at least one of its three legs has degree at most \(2m/3\).

For every \(0<x\le1\), the number of such low-degree words on one leg is bounded by

\[
\frac{(1+qx+x^2)^m}{x^{2m/3}}.
\]

Therefore,

\[
\operatorname{SR}(CW_q^{\otimes m})
\le
3h_q^m,
\]

where

\[
h*q=
\min*{0<x\le1}
\frac{1+qx+x^2}{x^{2/3}}.
\]

The minimizer satisfies

\[
4x^2+qx-2=0,
\]

so

\[
\boxed{x_q=\frac{\sqrt{q^2+32}-q}{8}.}
\]

Meanwhile, the asymptotic rank of \(CW_q\) is \(q+2\), from its flattening lower bound and standard border-rank construction.

For the matrix-multiplication tensor,

\[
\operatorname{SR}(\langle n,n,n\rangle)=n^2.
\]

More generally, a direct sum of \(s\) such square tensors has slice rank \(sn^2\). This follows from the matrix-subspace rank bound of Flanders applied to the multiplication maps in the direct sum of matrix algebras.

Consequently, a degeneration

\[
CW_q^{\otimes m}
\rightsquigarrow
\langle n,n,n\rangle
\]

requires

\[
n^2\le 3h_q^m.
\]

Combining this with the source cost \((q+2)^m\) gives the familiar irreversibility obstruction

\[
\boxed{
\omega\_{\text{via }CW_q}
\ge
\frac{2\log(q+2)}{\log h_q}.
}
\]

Minimizing over positive integers \(q\), the smallest value occurs at \(q=1\), yielding approximately

\[
\omega\_{\text{via CW}}\ge2.16805.
\]

For completeness, monotonicity follows by observing that

\[
\frac{d\log h_q}{d\log(q+2)}
=
\frac{2(1+2x_q)}{3(1+x_q)}
\]

decreases with \(q\), and at \(q=1\) is already below \(\log h_1/\log3\).

Thus

\[
\boxed{
\rho\_{\text{via CW}}
\ge
\frac{2.16805}{3}
\approx 0.72268

> \frac1{\sqrt2}.
> }
> \]

## 3.2 Does Schönhage's asymptotic sum inequality evade this?

The same obstruction extends to the standard direct-sum laser setup.

Suppose

\[
CW_q^{\otimes m}
\rightsquigarrow
\bigoplus_i
\langle a_i,b_i,c_i\rangle.
\]

Group rectangular matrix-multiplication summands into dyadic size classes.

Within a class, restrict the dimensions to common values \(a,b,c\). If there are \(s\) summands, tensor this direct sum with its two cyclic permutations.

The result contains

\[
s^3
\]

copies of

\[
\langle abc,abc,abc\rangle.
\]

The slice-rank argument gives

\[
s^3(abc)^2\le 3h_q^{3m}.
\]

After summing over the polynomially many size classes and taking further tensor powers to remove polynomial overhead,

\[
\sum_i(a_ib_ic_i)^{2/3}\le h_q^m.
\]

Set

\[
\gamma_q=
\frac{2\log(q+2)}{3\log h_q}.
\]

Since \(3\gamma_q/2\ge1\),

\[
\begin{aligned}
\sum_i(a_ib_ic_i)^{\gamma_q}
&\le
\left(
\sum_i(a_ib_ic_i)^{2/3}
\right)^{3\gamma_q/2}\\
&\le(q+2)^m.
\end{aligned}
\]

Schönhage's \(\tau\)-theorem therefore cannot certify an exponent below \(3\gamma_q\) through this source.

This argument already encompasses arbitrary powers of \(CW_q\), including \(CW_q^{\otimes2}\).

**The ordinary CW-to-matrix-multiplication laser route cannot achieve your threshold.**

This is a method-specific obstruction. It does not rule out a different mixed-cut operation in which the grouping of the variables changes during the decomposition.

---

# 4. The Euclidean optimization for three crossings

The natural Euclidean optimization compatible with your two-way numerical premise is

\[
\boxed{
\Phi(\mathcal S)=
\max*{\|v_i\|\_2\le1}
\min*{s\in\mathcal S}
\left\|
\sum\_{i=1}^d s_i v_i
\right\|\_2.
}
\]

Each identity pair carries a unit vector. Each permitted bipartition sees the signed sum of these vectors.

Equivalently, this is a semidefinite program,

\[
\begin{aligned}
\text{maximize}\quad &t\\
\text{subject to}\quad
&G\succeq0,\\
&G\_{ii}\le1,\\
&s^\top Gs\ge t
\quad\text{for all }s\in\mathcal S,
\end{aligned}
\]

with

\[
\Phi(\mathcal S)=\sqrt{t\_\*}.
\]

Let us compute it exactly.

## 4.1 Two identity pairs

The permitted cuts give

\[
v_1+v_2,\qquad v_1-v_2.
\]

The parallelogram identity yields

\[
\|v_1+v_2\|^2+\|v_1-v_2\|^2
=
2\|v_1\|^2+2\|v_2\|^2
\le4.
\]

The two vectors can have minimum squared length at most two.

Orthogonal unit vectors achieve equality.

Hence

\[
\Phi_2=\sqrt2,\qquad
\frac{\Phi_2}{2}=\frac1{\sqrt2}.
\]

## 4.2 Three identity pairs and exactly three permitted cuts

Up to changing the orientation of individual identity pairs, take the three rows

\[
S=
\begin{pmatrix}
-1&1&1\\
1&-1&1\\
1&1&-1
\end{pmatrix}.
\]

Write

\[
w=v_1+v_2+v_3.
\]

The three signed sums are

\[
w-2v_1,\qquad w-2v_2,\qquad w-2v_3.
\]

Their squared lengths satisfy

\[
\begin{aligned}
\sum*{i=1}^3\|w-2v_i\|^2
&=4\sum*{i=1}^3\|v_i\|^2-\|w\|^2\\
&\le12.
\end{aligned}
\]

Thus at least one has squared length at most four, giving

\[
\Phi_3\le2.
\]

Equality is attained by choosing unit vectors separated by \(120^\circ\),

\[
v_1=(1,0),
\]

\[
v_2=\left(-\frac12,\frac{\sqrt3}{2}\right),
\]

\[
v_3=\left(-\frac12,-\frac{\sqrt3}{2}\right).
\]

Their sum is zero, so every permitted signed sum has length two.

Therefore,

\[
\boxed{
\Phi*3=2,\qquad
\rho*{\mathrm{Euclidean}}^{(3)}=\frac23.
}
\]

This is an additional candidate beyond the numbers in your question.

## 4.3 Three identity pairs and all four transversal cuts

Now use the four sign patterns

\[
S=
\begin{pmatrix}
1&1&1\\
1&1&-1\\
1&-1&1\\
1&-1&-1
\end{pmatrix}.
\]

They satisfy

\[
S^\top S=4I_3.
\]

Consequently,

\[
\sum\_{s\in\mathcal S}
\left\|\sum_i s_i v_i\right\|^2
=
4\sum_i\|v_i\|^2
\le12.
\]

The minimum squared length is at most three.

Three mutually orthogonal unit vectors achieve equality for every sign pattern.

Hence

\[
\boxed{
\Phi=\sqrt3,\qquad
\rho\_{\mathrm{Euclidean}}=\frac1{\sqrt3}.
}
\]

## 4.4 The eight-corner cube

For the four antipodal identity pairs and three coordinate cuts, use

\[
S=
\begin{pmatrix}
1&1&1&1\\
1&1&-1&-1\\
1&-1&1&-1
\end{pmatrix}.
\]

Its rows are orthogonal,

\[
SS^\top=4I_3.
\]

Therefore,

\[
\sum*{j=1}^3
\left\|
\sum*{i=1}^4 S*{ji}v_i
\right\|^2
\le
4\sum*{i=1}^4\|v_i\|^2
\le16.
\]

Thus the smallest squared length is at most \(16/3\).

Equality is achieved by choosing

\[
v*i=\frac1{\sqrt3}S*{:,i}.
\]

Indeed,

\[
\sum*i S*{ji}v_i
=
\frac4{\sqrt3}e_j.
\]

Consequently,

\[
\boxed{
\Phi*{\mathrm{cube}}=\frac4{\sqrt3},\qquad
\rho*{\mathrm{Euclidean,cube}}=\frac1{\sqrt3}.
}
\]

The three-cut six-leg crossing and the three-cut eight-corner cube genuinely produce different answers.

---

# 5. Breaking \(1/\sqrt2\) through asymmetric composition

This is the most interesting constructive result.

The balanced two-way crossing construction can be generalized to unequal dimensions and unequal rank budgets.

## 5.1 The asymmetric crossing lemma

Let

\[
n_1=N^{a+o(1)},\qquad n_2=N^{b+o(1)}.
\]

For nonnegative \(h,v\) satisfying

\[
\boxed{h^2+v^2=2(a^2+b^2),}
\]

one can construct a decomposition

\[
I*{n_1}\otimes I*{n_2}=X+Y
\]

such that in the two respective crossing orientations,

\[
\operatorname{rank}\_+(X)\le N^{h+o(1)},
\]

\[
\operatorname{rank}\_-(Y)\le N^{v+o(1)}.
\]

The usual balanced construction chooses

\[
h=v=\sqrt{a^2+b^2}.
\]

For equal inputs \(a=b=1\), one obtains an entire trade-off curve,

\[
\boxed{h^2+v^2=4.}
\]

In particular,

\[
(h,v)=(\sqrt3,1)
\]

is available.

I give an algebraic construction of this lemma in Section 6.

## 5.2 Three identity pairs with three cuts

Take

\[
T_3=I_N^{(1)}\otimes I_N^{(2)}\otimes I_N^{(3)}
\]

and allowed orientations

\[
+++,\quad ++-,\quad +-+.
\]

Apply the asymmetric two-way construction to the first two pairs,

\[
I_N^{(1)}\otimes I_N^{(2)}=X+Y,
\]

with

\[
\operatorname{rank}\_{++}(X)
\le N^{\sqrt3+o(1)},
\]

\[
\operatorname{rank}\_{+-}(Y)
\le N^{1+o(1)}.
\]

Thus

\[
T_3=X\otimes I_N+Y\otimes I_N.
\]

### First branch

Since \(X\) has rank at most \(N^{\sqrt3+o(1)}\) in its designated orientation, it is a local linear image of an identity of that dimension.

Therefore \(X\otimes I_N\) is a local image of

\[
I\_{N^{\sqrt3+o(1)}}\otimes I_N.
\]

Apply the balanced two-way lemma again.

Its exponent is

\[
\sqrt{(\sqrt3)^2+1^2}=2.
\]

The two resulting orientations are exactly

\[
+++,\quad ++-.
\]

### Second branch

The other term already has the desired orientation on the first two pairs. Keep the third identity in the prescribed orientation.

Its rank is at most

\[
N^{1+o(1)}N=N^{2+o(1)}
\]

along \(+-+\).

Adding the two branches proves

\[
\boxed{
R\_{\{+++,++-,+-+\}}(T_3)
\le N^{2+o(1)}.
}
\]

Therefore,

\[
\boxed{
\rho^{(3)}
\le\frac23
<
\frac1{\sqrt2}.
}
\]

We can derive the same result by optimizing the intermediate exponent directly.

Let \(Y\) have exponent \(t\), and hence \(X\) have exponent \(\sqrt{4-t^2}\).

The final exponent is bounded by

\[
f(t)=
\max\left\{
\sqrt{5-t^2},\,1+t
\right\}.
\]

The optimum occurs at

\[
\sqrt{5-t^2}=1+t,
\]

which gives

\[
t=1,\qquad f(t)=2.
\]

This is precisely the asymmetric split above.

The construction uses two successive four-point operations. A restriction on what can be achieved by a single four-point factorization does not automatically apply to this composition.

## 5.3 Three pairs with all four cuts

Allow the fourth orientation \(+--\).

Apply the usual balanced construction to the first two pairs. Each of the two resulting branches has rank \(N^{\sqrt2+o(1)}\).

Both can now be combined with the third identity by another balanced two-way crossing.

Each combined branch costs

\[
N^{\sqrt{(\sqrt2)^2+1}+o(1)}
=
N^{\sqrt3+o(1)}.
\]

Hence

\[
\boxed{
R\_{\mathrm{all\ four}}(T_3)
\le N^{\sqrt3+o(1)},
\qquad
\rho\le\frac1{\sqrt3}.
}
\]

---

## 5.4 Eight-corner cube with three coordinate cuts

The cube requires a slightly more sophisticated composition.

Group the first two identity pairs into \(P\), and the other two into \(Q\),

\[
P=I_N\otimes I_N,\qquad Q=I_N\otimes I_N.
\]

For each \(t\in[0,2]\), the asymmetric crossing lemma provides

\[
P=X_t+Y_t,
\]

where

\[
\operatorname{rank}\_+(X_t)
\le N^{\sqrt{4-t^2}+o(1)},
\]

\[
\operatorname{rank}\_-(Y_t)
\le N^{t+o(1)}.
\]

At the endpoints, take

\[
Y_0=0,\qquad Y_2=P.
\]

Choose a fine mesh

\[
0=t_0<t_1<\cdots<t_m=2
\]

and telescope,

\[
P=\sum*{i=1}^m P_i,\qquad
P_i=Y*{t*i}-Y*{t\_{i-1}}.
\]

Each piece simultaneously satisfies

\[
\operatorname{rank}\_-(P_i)
\le N^{t_i+o(1)}
\]

and, because \(P*i=X*{t*{i-1}}-X*{t_i}\),

\[
\operatorname{rank}_+(P_i)
\le
N^{\sqrt{4-t_{i-1}^2}+o(1)}.
\]

Do the same for \(Q\).

For a product \(P_i\otimes Q_j\), write \(a,b\) for the corresponding mesh parameters, ignoring a vanishing mesh-width error.

There are two legal ways to proceed.

**Option A.** Use the positive ranks of both pieces, then apply the balanced two-way construction between them.

This supplies the cube cuts \(++++\) and \(++--\) at exponent

\[
\sqrt{(4-a^2)+(4-b^2)}
=
\sqrt{8-a^2-b^2}.
\]

**Option B.** Use the negative ranks of both pieces directly.

This supplies the cube cut \(+-+-\) at exponent

\[
a+b.
\]

We may select the cheaper option for each product independently. The worst exponent is consequently at most

\[
\max\_{0\le a,b\le2}
\min\left\{
\sqrt{8-a^2-b^2},\,a+b
\right\}.
\]

Set \(z=a^2+b^2\). By Cauchy–Schwarz,

\[
a+b\le\sqrt{2z}.
\]

Thus the exponent is at most

\[
\max\_{0\le z\le8}
\min\{\sqrt{8-z},\sqrt{2z}\}.
\]

The two terms balance at

\[
8-z=2z,
\]

so

\[
z=\frac83.
\]

The resulting exponent is

\[
\sqrt{\frac{16}{3}}=\frac4{\sqrt3}.
\]

Taking successively finer meshes gives

\[
\boxed{
R\_{\mathrm{cube}}(N)
\le N^{4/\sqrt3+o(1)}.
}
\]

Since there are four independent identity pairs,

\[
\boxed{
\rho\_{\mathrm{cube}}\le\frac1{\sqrt3}.
}
\]

This matches the Euclidean optimization from Section 4.4.

---

# 6. Algebraic proof of the asymmetric crossing lemma

The construction can be expressed using free-fermion correlators, but the proof only needs Pfaffians, formal power series, and polynomial interpolation. In particular, it can be formulated over arbitrary fields.

## 6.1 State spaces

Index states by finite subsets

\[
S\subseteq\mathbb Z\_{\ge0}.
\]

Define their energy by

\[
E(S)=\sum\_{i\in S}\left(i+\frac12\right).
\]

Let

\[
D(H)=|\{S:E(S)\le H\}|.
\]

The generating function is

\[
\prod\_{i\ge0}(1+z^{i+1/2}).
\]

The standard distinct-odd-parts partition asymptotic gives

\[
\boxed{
\log D(H)=\kappa\sqrt H+o(\sqrt H),
\qquad
\kappa=\frac{\pi}{\sqrt3}.
}
\]

One can also derive this from

\[
\log\prod\_{i\ge0}
(1+e^{-\beta(i+1/2)})
=
\frac{\pi^2}{12\beta}+o(\beta^{-1})
\]

by optimizing the coefficient bound and using concentration of the associated independent occupation variables.

Choose energy bounds

\[
H_A=
\left(\frac{a\log N}{\kappa}\right)^2(1+o(1)),
\qquad
H_B=
\left(\frac{b\log N}{\kappa}\right)^2(1+o(1)),
\]

with sufficient subleading slack to absorb polynomial factors in \(H_A,H_B\).

## 6.2 Four-point pairing

Place four states at

\[
z,\quad\infty,\quad0,\quad1.
\]

For modes at distinct finite points \(p,q\), use the pairing

\[
K\_{ij}(p,q)
=
(-1)^i
\binom{i+j}{i}
(p-q)^{-i-j-1}.
\]

For modes paired with infinity, use

\[
K\_{ij}(p,\infty)
=
\binom ji p^{j-i},
\]

interpreting this as zero when \(j<i\).

Pairings between modes at the same insertion are zero.

Construct the alternating matrix of all mode pairings and take its Pfaffian. Denote the resulting four-index rational tensor by

\[
F(z).
\]

The use of binomial coefficients instead of factorial-normalized ordinary derivatives is important in positive characteristic. These are Hasse-derivative identities with integral coefficients.

## 6.3 Recovering the target identity tensor at infinity

Choose the first two state families from the same energy level below \(H_A\).

At infinity, any term in the Pfaffian in which a moving mode pairs with a finite external mode has strictly negative degree in \(z\).

The degree-zero contribution pairs all moving modes with the infinity modes.

For two state subsets of equal energy, the resulting pairing is

\[
\det\left[\binom ji\right]\_{i\in S,j\in T}.
\]

It vanishes unless \(S=T\), in which case it is one, up to a harmless Pfaffian sign.

Thus this pair of insertions realizes a nondegenerate diagonal identity.

For the other two insertions, the pairing matrix at \(0,1\), up to signs, is

\[
P\_{ij}=\binom{i+j}{i}.
\]

Vandermonde's identity gives a factorization

\[
P=LL^\top,
\qquad
L\_{im}=\binom im.
\]

The matrix \(L\) is unit lower triangular.

On finite subsets of modes, the induced exterior-power pairing has minors

\[
\det[P_{ij}]\_{i\in S,j\in T}.
\]

The collection of subsets satisfying \(E(S)\le H_B\) is downward closed under the triangular transformations. Consequently, its full pairing matrix is invertible over every field.

Partition that matrix into row and column energy levels. There are only polynomially many such blocks in \(H_B\). At least one block has rank

\[
\frac{D(H_B)}{H_B^{O(1)}}.
\]

Selecting a nonsingular minor provides the required second identity dimension.

After local basis changes, the degree-zero coefficient at infinity is therefore

\[
\boxed{
F(\infty)=I*{n_1}\otimes I*{n_2}.
}
\]

## 6.4 The two other channels

Expand at \(z=0\).

For a distant insertion \(q\), the formal identity

\[
K*{ij}(z,q)
=
\sum*{m\ge i}
\binom mi z^{m-i}K\_{mj}(0,q)
\]

allows the moving modes to be translated to the origin.

Expand the Pfaffian according to which modes contract internally between the two nearby insertions.

The remaining translated modes constitute an intermediate state \(S\). Repeated modes contribute zero through alternation.

If the nearby insertions have energies \(p,q\), the power of \(z\) associated with \(S\) is

\[
E(S)-p-q.
\]

The coefficient factors into one function of the two nearby state labels and one function of the two distant labels,

\[
F(z)=
\sum_S
z^{E(S)-p-q}
A_S(\text{near})B_S(\text{far}).
\]

Thus the first \(t\) coefficients after clearing the pole collectively factor through a space of dimension at most

\[
D(t+O(1)).
\]

The expansion at \(z=1\) gives the complementary bipartition with the same bound.

These factorizations follow from formal Pfaffian expansion, so they do not require analytic convergence or a field of characteristic zero.

## 6.5 Asymmetric interpolation

Let

\[
J=\lceil H_A+H_B\rceil.
\]

The rational tensor \(F(z)\) has poles only at \(0\) and \(1\), each of order at most \(J\), and is bounded at infinity.

Therefore,

\[
G(z)=z^J(z-1)^J F(z)
\]

is a tensor-valued polynomial of degree at most \(2J\).

Its coefficient of degree \(2J\) is the target identity tensor.

Polynomial interpolation using the two coprime ideals

\[
(z^{t*+}),\qquad ((z-1)^{t*-})
\]

recovers this coefficient whenever

\[
t*++t*-\ge2J+1.
\]

This follows directly from the polynomial Chinese remainder theorem.

The key freedom is that **\(t*+\) and \(t*-\) need not be equal**.

The contribution recovered from the first channel has rank at most \(D(t*++O(1))\), while the second has rank at most \(D(t*-+O(1))\).

Choose

\[
t\_+=
\left(\frac{h\log N}{\kappa}\right)^2
+o(\log^2N),
\]

\[
t\_-=
\left(\frac{v\log N}{\kappa}\right)^2
+o(\log^2N).
\]

The interpolation condition becomes

\[
h^2+v^2
\ge
2(a^2+b^2).
\]

Hence the two rank budgets can be chosen as

\[
\boxed{
N^{h+o(1)},\qquad N^{v+o(1)}
}
\]

throughout the claimed trade-off curve.

This proves the asymmetric crossing lemma used in Section 5.

---

# 7. Is the Euclidean value a universal lower bound?

This is where I would be careful about the word _optimal_.

The Euclidean program is an exact lower bound on the **rank-budget calculus of the preceding binary interpolation constructions**.

To see why, associate vectors \(u,v\) with two input channels of capacities \(a,b\), satisfying

\[
\|u\|\le a,\qquad\|v\|\le b.
\]

The two possible output vectors are

\[
u+v,\qquad u-v.
\]

For rank budgets \(h*+,h*-\) satisfying the interpolation trade-off,

\[
h*+^2+h*-^2=2(a^2+b^2),
\]

the parallelogram identity gives

\[
\|u+v\|^2+\|u-v\|^2
\le h*+^2+h*-^2.
\]

Therefore at least one branch preserves the vector-norm lower-bound condition.

The telescoping construction has the corresponding property. One can choose the intermediate mesh interval containing \(\|u-v\|\), at which both of the interval's rank budgets dominate the corresponding vector norms.

Inductively, the largest assigned terminal budget must be at least

\[
\min\_{s\in\mathcal S}
\left\|\sum_i s_i v_i\right\|.
\]

Optimizing the vectors gives \(\Phi(\mathcal S)\).

The constructions above match this value, proving optimality within that composition calculus.

### The additional theorem needed for unrestricted optimality

For completely arbitrary mixed-cut decompositions, the required theorem would be

\[
\boxed{
\log*N R*{\mathcal S}(T_d(N))
\ge
\Phi(\mathcal S)-o(1)
}
\]

for every permitted cut system \(\mathcal S\).

Your stated two-way optimality result supplies one instance of this inequality.

I cannot derive its full multi-cut version solely from that instance or from ordinary Strassen asymptotic-spectrum theory. The unrestricted mixed decomposition permits cancellations and factorizations outside the binary interpolation calculus.

Thus, if the Euclidean tensor-price theorem you have in mind applies in this full generality, the calculations and upper bounds here give the exact answers

\[
\boxed{
\rho^{(3)}\_{\text{three transversal cuts}}=\frac23,
}
\]

\[
\boxed{
\rho^{(3)}_{\text{all four transversal cuts}}=
\rho_{\mathrm{cube}}=\frac1{\sqrt3}.
}
\]

Without that additional theorem, the matching Euclidean optimizations and constructive upper bounds remain valid, while the universal matching lower bound remains unproved here.

---

# 8. Why matrix-multiplication asymmetry and crossing asymmetry behave differently

The mechanisms are different.

In the laser method, the gain comes from arranging many tensor-product constituents so that a degeneration extracts a large direct sum of matrix-multiplication tensors. The entropy of the constituents and the efficiency of the source tensor control the resulting exponent.

In the crossing construction, the gain comes from controlling **which bipartition carries which rank budget**.

The relevant relationship is

\[
h*+^2+h*-^2=2(a^2+b^2).
\]

An intermediate branch can be deliberately assigned a larger rank if it will subsequently undergo another crossing operation. A branch with fewer legal continuations receives a smaller rank.

For three permitted cuts, this leads to the choice

\[
(\sqrt3,1)
\]

in place of

\[
(\sqrt2,\sqrt2).
\]

The former balances the final costs exactly,

\[
\sqrt{(\sqrt3)^2+1}=1+1=2.
\]

That is the source of the improvement.

## Final assessment

1. **The conventional \(CW_q\) laser route has a quantitative obstruction.** Its normalized matrix-multiplication exponent is bounded below by approximately \(0.72268\), which exceeds \(1/\sqrt2\).

2. **The mixed-bipartition crossing problem admits better constructions.** Asymmetric interpolation and composition give \(2/3\) for three identity pairs with three transversal cuts.

3. **The antipodal eight-corner cube admits a further improvement.** The telescoping construction gives \(1/\sqrt3\).

4. **The exact Euclidean optimizations distinguish the cut systems.** Three independent cuts on six legs give \(2/3\), while the cube gives \(1/\sqrt3\). I find no distinguished role for \(2^{-2/3}\) in these optimizations.

5. **The outstanding lower-bound issue is the applicability of the generalized Euclidean price theorem to unrestricted mixed-cut rank.** Ordinary tensor rank and ordinary slice rank do not supply that theorem.

Finally, these are algebraic decomposition bounds. Converting them into an end-to-end tensor-network contraction time requires separately accounting for the representation and application cost of the resulting factor tensors. The number of mixed-cut rank terms alone does not establish that running time.
