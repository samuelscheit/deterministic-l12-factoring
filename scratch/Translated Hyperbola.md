There are two important distinctions here.

- For the hyperbola problem, an **exact one-dimensional parameter space** gives a near-linear algorithm. An arbitrarily thin two-dimensional parameter space can still retain the geometric obstruction responsible for the \(4/3\) exponent.
- For the torus problem, the critical-density regime is closely equivalent to **random modular \(k\)-SUM**. There is also a useful deterministic algorithm that achieves the meet-in-the-middle time exponent with substantially less space.

Here is the summary, treating \(k\) as fixed.

| Problem                                                       |                        Achievable time | Relevant obstruction                                                 |
| ------------------------------------------------------------- | -------------------------------------: | -------------------------------------------------------------------- |
| Arbitrary hyperbola translates                                |                         \(O(M^{4/3})\) | Restricted partitioning lower bound                                  |
| \(u_jv_j=C+O(M)\), real coordinates                           |                         \(O(M^{4/3})\) | Still two-dimensional                                                |
| \(u_jv_j=C\) exactly                                          |                    \(\Theta(M\log M)\) | Algebraic computation-tree lower bound                               |
| \(D\) distinct values of \(u_jv_j\)                           |           \(O(M\log M+MD\log(2+M/D))\) | Number of distinct levels                                            |
| Points on a fixed bounded-degree algebraic curve              |                         \(O(M\log M)\) | Bézout's theorem                                                     |
| Torus \(k\)-SUM, arbitrary inputs                             | \(\widetilde O(M^{\lceil k/2\rceil})\) | Contains exact real \(k\)-SUM                                        |
| Torus \(k\)-SUM, uniform random inputs, \(\epsilon=M^{-k/2}\) | \(O_k(M^{\lceil k/2\rceil})\) expected | Equivalent to random modular \(k\)-SUM up to polylogarithmic factors |

The hyperbola lower bound requires a precise computational-model qualification. I will give a direct construction for it.

---

# 1. Incidences with translates of a hyperbola

Assume \(C\ne0\). Define

\[
F((x,y),(u,v))=(x+u)(y+v)-C.
\]

The first useful observation is the exact symmetry

\[
F((x,y),(u,v))=F((u,v),(x,y)).
\]

Both the primal and dual problems are therefore incidences with translates of the same hyperbola.

This is why the planar incidence machinery applies particularly cleanly.

## 1.1 The general \(4/3\) bound

Two distinct translates

\[
(X+u_1)(Y+v_1)=C,
\quad
(X+u_2)(Y+v_2)=C
\]

intersect in at most two points.

Indeed, subtracting their equations eliminates \(XY\) and produces a linear equation. Intersecting that line with either hyperbola gives at most two solutions.

By the symmetry above, two distinct points also lie on at most two translates.

Thus the family has two degrees of freedom in the incidence-geometric sense. The Pach–Sharir incidence bound gives

\[
I(P,\mathcal H)
=
O\left(
|P|^{2/3}|\mathcal H|^{2/3}
+|P|+|\mathcal H|
\right).
\]

For equal-sized sets,

\[
\boxed{I(P,\mathcal H)=O(M^{4/3}).}
\]

This combinatorial bound can also be proved directly with the crossing lemma. Connect consecutive incident points along each branch of every hyperbola. The resulting graph has bounded edge multiplicity and \(O(M^2)\) crossings, yielding the desired bound.

For the algorithmic problem, planar cuttings and duality give the same exponent. The logarithmic overhead can be removed in the algebraic real-RAM model using the small-instance decision-tree technique developed for Hopcroft-type problems by Chan and Zheng. I describe that refinement in Section 5.

There are three separate questions here.

1. How many incidences can actually occur?
2. How quickly can we report all incidences?
3. How quickly can we decide whether even one incidence exists?

An upper bound on the first does not establish a lower bound on the third.

---

## 1.2 The exact restriction \(uv=C\) changes everything

Suppose

\[
u_jv_j=C.
\]

Then all the translated hyperbolas pass through the origin.

For a query point \((x,y)\), substitute \(v=C/u\) into the incidence condition.

\[
(x+u)\left(y+\frac Cu\right)=C.
\]

Expanding,

\[
xy+yu+\frac{xC}{u}=0.
\]

Multiplying by \(u\),

\[
\boxed{yu^2+xyu+xC=0.}
\]

For every point other than \((0,0)\), this is a nonzero polynomial of degree at most two.

Consequently, **every non-origin point is incident to at most two distinct translates**.

This gives an immediate algorithm.

1. Sort the \(M\) parameter values \(u_j\).
2. Handle the origin separately.
3. For each point, find the at most two roots of the quadratic.
4. Test those roots for membership in the sorted parameter set.

The running time is

\[
\boxed{T(M)=O(M\log M).}
\]

Exact square-root extraction is unnecessary. Split the quadratic at its stationary point and use binary search on each monotone portion of the sorted parameter list.

### This extends to every fixed product level

Suppose more generally that

\[
uv=D
\]

for some fixed \(D\), potentially different from \(C\).

Substitution now gives

\[
\boxed{
yu^2+(xy+D-C)u+xD=0.
}
\]

Again, there are at most two candidates unless the polynomial vanishes identically, a degeneracy that is easy to recognize.

The \(D=0\) case can be handled directly by separating \(u=0\) and \(v=0\).

### The near-linear bound is tight in the algebraic computation-tree model

We can reduce one-dimensional set membership to the exact-level problem.

Fix the translates

\[
u_j=j,\qquad v_j=C/j,\qquad j=1,\dots,M.
\]

Given arbitrary positive real numbers \(s_1,\dots,s_M\), construct points

\[
x_i=i,\qquad
y_i=\frac{C}{x_i+s_i}-\frac{C}{s_i}.
\]

The point \((x_i,y_i)\) lies on translate \(j\) precisely when

\[
\frac{C}{x_i+s_i}-\frac{C}{s_i}
=
\frac{C}{x_i+j}-\frac{C}{j}.
\]

For fixed \(x_i>0\), the function

\[
f_i(t)=-\frac{Cx_i}{t(x_i+t)}
\]

is injective on positive \(t\). Therefore,

\[
(x_i,y_i)\in\mathcal H_j
\iff s_i=j.
\]

The no-instance region in the \(s_i\) variables has

\[
(M+1)^M
\]

connected components. Ben-Or's algebraic computation-tree lower bound consequently gives

\[
\Omega(M\log M).
\]

Hence, in that model,

\[
\boxed{T\_{uv=C}(M)=\Theta(M\log M).}
\]

---

## 1.3 Why \(uv=C+O(M)\) is fundamentally different

Write

\[
uv=C+\delta.
\]

The incidence equation becomes

\[
xy+yu+xv+\delta=0.
\]

Eliminating \(v\) gives

\[
\boxed{
yu^2+(xy+\delta)u+x(C+\delta)=0.
}
\]

If \(\delta\) is fixed, this is a quadratic in one unknown.

If \(\delta\) varies independently with the translate, then the parameter pair \((u,\delta)\) still has two degrees of freedom.

In particular, for any \(\Delta>0\), the region

\[
\mathcal B\_\Delta
=
\{(u,v):|uv-C|\le\Delta\}
\]

has nonempty interior.

Even the stronger promises

\[
|uv-C|\le M^{-100},
\qquad
\left|\frac{uv}{C}-1\right|\le M^{-100}
\]

leave two continuous degrees of freedom.

The magnitude of the band becomes algorithmically useful when it interacts with something else, such as a minimum separation between attainable product values.

### The correct parameter is the number of distinct levels

Define

\[
D\_{\mathrm{levels}}
=
\left|\{u_jv_j:1\le j\le M\}\right|.
\]

Group the translates by their product values and apply the quadratic-root algorithm to each group.

If the groups have sizes \(m_1,\ldots,m_D\), the query cost is

\[
O\left(M\sum\_{d=1}^D\log(2+m_d)\right).
\]

By concavity of the logarithm,

\[
\boxed{
T(M,D)=
O\left(M\log M+MD\log(2+M/D)\right).
}
\]

Combining this with the general geometric algorithm gives

\[
\boxed{
T(M,D)=
O\left(
\min\left\{
M^{4/3},
M\log M+MD\log(2+M/D)
\right\}
\right).
}
\]

For example,

| Distinct product levels | Resulting exponent, ignoring logarithms |
| ----------------------: | --------------------------------------: |
|                   \(1\) |                                   \(1\) |
|            \(M^{1/10}\) |                                 \(1.1\) |
|             \(M^{1/5}\) |                                 \(1.2\) |
|             \(M^{1/4}\) |                                \(1.25\) |
|             \(M^{1/3}\) |                                 \(4/3\) |
|                   \(M\) |     Use the general geometric algorithm |

This identifies a concrete route to the \(6/5\) exponent you were considering earlier. It suffices to establish

\[
D\_{\mathrm{levels}}\le M^{1/5+o(1)}.
\]

The approximate product promise by itself does not establish that.

---

# 2. Can Erickson's lower bound be transferred?

**There is no unrestricted \(\Omega(M^{4/3})\) real-RAM lower bound that follows directly from Erickson's Hopcroft result.**

Erickson's lower bound concerns a restricted class of partitioning algorithms. Moreover, point-line incidence and exact translated-hyperbola incidence are separate predicates.

There is, however, a direct geometric construction showing that an arbitrarily thin product band retains the \(4/3\) obstruction for an important class of partitioning methods.

## 2.1 Hyperbolas can reproduce hard point-line sign configurations

Let \(r\) be a positive integer and set

\[
M=2r^3.
\]

Consider the standard grid

\[
P_0=
\{(s,t):1\le s\le r,\ 1\le t\le 2r^2\}
\]

and lines

\[
\ell\_{a,b}:\quad t+as-b=0
\]

with

\[
1\le a\le r,\qquad 1\le b\le 2r^2.
\]

There are \(M\) points and \(M\) lines.

Every line with \(b>r^2\) contains \(r\) grid points. Thus there are at least

\[
r^4=\Omega(M^{4/3})
\]

point-line incidences.

Assume first that \(C>0\). Choose a sufficiently small positive real \(\eta\), and transform the points to

\[
X=\eta s,\qquad Y=\eta t.
\]

For each line, construct a translate with parameters

\[
u\_{a,b}=\sqrt{\frac Ca},
\]

\[
v*{a,b}
=
\frac{C}{u*{a,b}}
-\eta\left(b-\frac12\right).
\]

Its product satisfies

\[
u*{a,b}v*{a,b}
=
C-
\eta u\_{a,b}\left(b-\frac12\right).
\]

Consequently, for **any prescribed positive band width** \(\Delta\), we can choose \(\eta\) small enough that

\[
|u*{a,b}v*{a,b}-C|\le\Delta
\]

for every translate.

Now expand the incidence predicate.

\[
\begin{aligned}
&(X+u*{a,b})(Y+v*{a,b})-C\\
&=
\eta u\_{a,b}\left(t+as-b+\frac12\right)\\
&\qquad+\eta^2s\left(t-b+\frac12\right).
\end{aligned}
\]

Divide by the positive quantity \(\eta u\_{a,b}\).

\[
t+as-b+\frac12

- \frac{\eta s}{u\_{a,b}}\left(t-b+\frac12\right).
  \]

Choose \(\eta\) sufficiently small that the final term has absolute value less than \(1/4\) for every point-line pair.

Since \(t+as-b\) is integral,

\[
\boxed{
\operatorname{sign}((X+u)(Y+v)-C)
=
\operatorname{sign}\left(t+as-b+\frac12\right).
}
\]

The entire point-line sign pattern has been reproduced by hyperbolas lying inside an arbitrarily thin product band.

For \(C<0\), the same construction works with \(X=-\eta s\) and \(u=\sqrt{|C|/a}\).

## 2.2 A rigorous restricted-model lower bound

Consider algorithms whose exclusion certificates consist of complete bipartite blocks

\[
P*\alpha\times H*\alpha
\]

on which the incidence polynomial has a uniform strict sign.

Suppose their cost accounts for the total block representation size

\[
W=\sum*\alpha (|P*\alpha|+|H\_\alpha|).
\]

For the construction above, call the original exact point-line incidences _critical pairs_. There are \(\Omega(M^{4/3})\) of them.

A negative block contains no critical pairs.

Consider a positive block \(P'\times H'\). In the original line configuration, every point in \(P'\) lies on or above every line in \(H'\).

Each line containing a critical pair is therefore a supporting line of the convex hull of \(P'\).

The total number of original incidences inside this block is

\[
O(|P'|+|H'|).
\]

To see this, lines touching a single point contribute at most \(|H'|\) incidences. Lines containing multiple points lie along supporting edges of the convex hull, whose total point-edge incidences are \(O(|P'|)\).

Summing over the blocks,

\[
\Omega(M^{4/3})
\le
O\left(\sum*\alpha(|P*\alpha|+|H\_\alpha|)\right).
\]

Therefore,

\[
\boxed{W=\Omega(M^{4/3}).}
\]

This proves a genuine obstruction for algorithms paying for such sign-uniform decompositions, even when

\[
|uv-C|\le\Delta
\]

for arbitrarily small \(\Delta>0\).

### The limitation of this proof

The constructed hyperbola instance actually has **zero exact incidences**.

The original point-line equalities became small positive values under the perturbation.

Thus the argument establishes a lower bound on the complexity of this type of geometric exclusion certificate. It establishes neither an \(\Omega(M^{4/3})\) combinatorial incidence construction for hyperbolas nor an unrestricted computational lower bound.

That distinction leaves room for algorithms exploiting exact algebraic equality in a different way.

---

# 3. Which additional algebraic structure breaks the \(4/3\) barrier?

There is a useful generalization of the fixed-product-level argument.

Suppose all points lie on a known algebraic curve

\[
G(x,y)=0
\]

of constant degree \(d\).

For each translate, substitute

\[
y=\frac C{x+u}-v.
\]

After clearing denominators, obtain

\[
P\_{u,v}(x)=
(x+u)^d
G\left(x,\frac C{x+u}-v\right).
\]

This is a univariate polynomial of degree at most \(2d\).

Unless the translate is itself a component of \(G\), it has at most \(2d\) candidate intersection points.

Preprocess the points by their coordinates. For each translate, use the univariate polynomial to locate the candidate coordinates and test membership.

For fixed \(d\), this costs

\[
\boxed{O_d(M\log M).}
\]

Exact root comparison can be implemented with constant-degree polynomial predicates or Sturm sequences.

There are at most \(O(d)\) distinct exceptional translates that are components of \(G\), so scanning the entire input for those exceptions preserves the bound.

The same argument applies when the **translate parameters** \((u_j,v_j)\) lie on a bounded-degree algebraic curve, by primal-dual symmetry.

This yields a broader structural classification.

| Additional structure                       | Consequence                                                      |
| ------------------------------------------ | ---------------------------------------------------------------- |
| \(uv=C\)                                   | At most two candidate parameters per non-origin point            |
| \(uv=D\)                                   | At most two candidates per point, subject to simple degeneracies |
| \(v=f(u)\) for fixed-degree rational \(f\) | Constant-degree univariate equation                              |
| \(G(u,v)=0\), bounded degree               | \(O_d(M\log M)\)                                                 |
| \(G(x,y)=0\), bounded degree               | \(O_d(M\log M)\)                                                 |
| Union of \(D\) bounded-degree curves       | \(O_d(DM\log M)\)                                                |
| Arbitrarily thin continuous band           | No automatic dimensional reduction                               |

If the polynomial \(G\) is unknown but its degree is bounded by a fixed constant, one can test for its existence in linear time by finding a null vector of the corresponding constant-width monomial evaluation matrix.

**The useful property is bounded algebraic dimension and description complexity.** A small numerical error alone does not provide either.

---

# 4. The torus \(k\)-sum problem

I interpret the second problem as deciding or reporting tuples satisfying

\[
\left(\sum\_{i=1}^k p_i\right)\bmod 1
\in[0,\epsilon)^2,
\qquad p_i\in L_i.
\]

Write

\[
p=\epsilon^2,\qquad
U=\frac1{\epsilon^2},\qquad
\lambda=M^k\epsilon^2=\frac{M^k}{U}.
\]

For the probabilistic results, assume the \(kM\) input points are independently uniform on the torus. I will treat arbitrary inputs separately.

## 4.1 The exact density threshold

For every fixed tuple, its sum is uniform on the torus. Therefore,

\[
\boxed{\mathbb E[Z]=M^k\epsilon^2,}
\]

where \(Z\) denotes the number of solutions.

To have constant expected output,

\[
\boxed{\epsilon=\Theta(M^{-k/2}).}
\]

Your initial scale \(\epsilon=M^{-1/2}\) is much denser.

| \(k\) | Expected solutions at \(\epsilon=M^{-1/2}\) | Critical \(\epsilon\) for \(\mathbb E[Z]=1\) | MITM exponent |
| ----: | ------------------------------------------: | -------------------------------------------: | ------------: |
|     2 |                                       \(M\) |                                   \(M^{-1}\) |         \(1\) |
|     3 |                                     \(M^2\) |                                 \(M^{-3/2}\) |         \(2\) |
|     4 |                                     \(M^3\) |                                   \(M^{-2}\) |         \(2\) |
|     5 |                                     \(M^4\) |                                 \(M^{-5/2}\) |         \(3\) |
|     6 |                                     \(M^5\) |                                   \(M^{-3}\) |         \(3\) |
|     8 |                                     \(M^7\) |                                   \(M^{-4}\) |         \(4\) |

### The variance is particularly simple

Although tuples share input vertices, distinct tuple-hit indicators are pairwise independent.

For two distinct tuples, choose a list in which their selected entries differ. Condition on every random input except those two entries. Their two sums remain independent uniform torus points.

Consequently,

\[
\operatorname{Var}(Z)
=
M^k p(1-p)
=
\lambda(1-p).
\]

This gives

\[
\Pr[Z>0]\ge
\frac{\lambda}{1+\lambda-p}
\]

by the second-moment inequality.

In fact, for bounded \(\lambda\), the distribution converges to a Poisson distribution. The dependency graph has \(M^k\) vertices and maximum degree \(O_k(M^{k-1})\). The standard Chen–Stein estimate gives

\[
d\_{\mathrm{TV}}
\left(Z,\operatorname{Poisson}(\lambda)\right)
=
O_k\left(\frac{\lambda^2}{M}\right)
\]

for bounded \(\lambda\).

At the critical scale,

\[
\epsilon=M^{-k/2},
\]

we therefore obtain

\[
\boxed{\Pr[Z>0]=1-e^{-1}+O_k(M^{-1}).}
\]

Approximately \(36.8\%\) of instances contain no solutions. This matters when assessing algorithms that stop after finding a witness.

---

## 4.2 Standard meet-in-the-middle

Set

\[
a=\lfloor k/2\rfloor,\qquad
b=\lceil k/2\rceil.
\]

Form the partial sums

\[
A=L_1+\cdots+L_a
\]

and

\[
B=L\_{a+1}+\cdots+L_k.
\]

Their sizes, counting multiplicities, are

\[
N_A=M^a,\qquad N_B=M^b.
\]

The problem becomes a bichromatic orthogonal range-reporting problem. For every \(q\in B\), search for

\[
p\in A\cap(-q+[0,\epsilon)^2).
\]

Wraparound introduces at most four ordinary rectangles.

A standard deterministic range-reporting implementation gives

\[
\boxed{
T\_{\mathrm{MITM}}
=
O_k(M^b\log M+Z).
}
\]

The standard working-space bound is

\[
\widetilde O(M^a).
\]

For uniform random points, hashing into cells of side approximately \(\epsilon\) gives expected running time

\[
\boxed{
\mathbb E[T_{\mathrm{hash}}]
=
O_k(M^b+M^k\epsilon^2).
}
\]

There is no independence requirement between different partial sums for this expectation. Linearity of expectation suffices to bound the number of candidate pairs inspected by the hash join.

At the critical density, the result is

\[
\boxed{\mathbb E[T]=O_k(M^{\lceil k/2\rceil}).}
\]

At your original scale, reporting every solution costs

\[
\Theta_k(M^{k-1})
\]

in expectation. This is output-optimal.

---

## 4.3 Decision versus reporting in the dense regime

For finding just one witness, the full partial-sum lists may be unnecessarily large.

Suppose we inspect \(S\) left partial tuples and \(T\) right partial tuples. Their Cartesian product contains

\[
ST\epsilon^2=\frac{ST}{U}
\]

expected solutions.

To obtain constant success probability, it suffices to have

\[
ST\asymp U.
\]

Subject to

\[
S\le M^a,\qquad T\le M^b,
\]

the optimal balanced-prefix choice has cost approximately

\[
\max\left(\sqrt U,\frac{U}{M^a}\right).
\]

One can turn this into an exact algorithm by doubling the prefixes and continuing until a witness is found or both lists are exhausted.

Pairwise independence bounds the probability of reaching a larger stage by

\[
\Pr[Z_{S,T}=0]
\le
\min\left(1,\frac U{ST}\right).
\]

Summing the expected costs of the stages gives the following upper bound, with random access to the input.

\[
\boxed{
\mathbb E[T_{\mathrm{one}}]
=
\widetilde O_k\left(
\min\left\{
M^b,\,
\max\left(\epsilon^{-1},
\frac{\epsilon^{-2}}{M^a}\right)
\right\}
\right).
}
\]

Add \(O(kM)\) if the complete input must first be read.

Writing \(\epsilon=M^{-\alpha}\), the expected time exponent of this strategy is

\[
\boxed{
f_k(\alpha)=
\begin{cases}
\alpha,&0\le\alpha\le a,\\[2mm]
2\alpha-a,&a<\alpha<k/2,\\[2mm]
b,&\alpha\ge k/2.
\end{cases}
}
\]

The middle regime occurs only for odd \(k\).

For example, when \(k=3\),

| \(\epsilon\) | Expected solutions | Expected witness-search time |
| ------------ | -----------------: | ---------------------------: |
| \(M^{-1/2}\) |            \(M^2\) |    \(\widetilde O(M^{1/2})\) |
| \(M^{-1}\)   |              \(M\) |          \(\widetilde O(M)\) |
| \(M^{-5/4}\) |        \(M^{1/2}\) |    \(\widetilde O(M^{3/2})\) |
| \(M^{-3/2}\) |              \(1\) |        \(\widetilde O(M^2)\) |
| \(M^{-2}\)   |         \(M^{-1}\) |        \(\widetilde O(M^2)\) |

These are achievable bounds for this particular strategy. They are not universal lower bounds on dense, random-instance witness search.

One further distinction is worth making. If \(\lambda=o(1)\), always returning “no” succeeds with probability \(1-o(1)\) on the random distribution. An exact algorithm still has to handle the rare positive instances.

---

# 5. A stronger deterministic time-space trade-off for torus \(k\)-SUM

There is a useful improvement over storing the entire smaller meet-in-the-middle list.

The two-dimensional box permits an exact transformation into a constant number of simultaneous dominance problems. Those problems can then be solved by streaming sorted partial sums.

The resulting bound is

\[
\boxed{
\begin{aligned}
T*{\mathrm{decision}}&=O_k(M^{\lceil k/2\rceil}\log M),\\
S*{\mathrm{working}}&=O_k(M^{\lceil k/4\rceil}).
\end{aligned}
}
\]

This holds for arbitrary inputs and all \(0<\epsilon\le1\), assuming unit-cost arithmetic and grid-index operations. For polynomially small \(\epsilon\), binary search can implement the grid-index operations within the stated time bound.

## 5.1 Split each coordinate into a coarse index and a remainder

Choose

\[
D=\left\lceil\frac{k}{\epsilon}\right\rceil.
\]

For each input coordinate \(x\in[0,1)\), write

\[
Dx=d_x+f_x,
\quad
d_x=\lfloor Dx\rfloor,
\quad
0\le f_x<1.
\]

For a chosen tuple, define

\[
S*x=\sum_i d*{x*i},
\qquad
F_x=\sum_i f*{x_i}.
\]

We know

\[
0\le F_x<k.
\]

The modular box constraint in the first coordinate is equivalent to the existence of an integer \(h_x\in\{0,\dots,k-1\}\) such that

\[
0\le S_x+F_x-h_xD<D\epsilon.
\]

Set

\[
t_x=S_x-h_xD.
\]

Since \(0\le F_x<k\), we must have

\[
-k<t_x<D\epsilon.
\]

There are only \(O(k)\) possible integer values of \(t_x\).

For a fixed choice of \(h_x,t_x\), the condition splits into

\[
S_x=h_xD+t_x
\]

and a constraint on \(F_x\).

The crucial observation is

\[
D\epsilon\ge k>F_x.
\]

Therefore,

\[
\boxed{
\begin{cases}
F_x\ge -t_x,&t_x<0,\\
F_x<D\epsilon-t_x,&t_x\ge0.
\end{cases}
}
\]

Only **one inequality** survives in either case.

Do this independently for the second coordinate. There are \(O(k^4)\) combinations of wrap and carry choices.

Each resulting problem consists of

- two exact additive equalities on the grid indices,
- one inequality on the first-coordinate remainders,
- one inequality on the second-coordinate remainders.

All constraints are additive across the chosen vertices.

## 5.2 Convert the inequalities into dominance

After splitting into the two meet-in-the-middle groups, each carry case can be written as

\[
G_A=G_B,
\]

where \(G_A,G_B\) are the two-component coarse keys, followed by

\[
X_A\le X_B,\qquad Y_A\le Y_B,
\]

with the appropriate strictness for each inequality.

Sign changes and fixed offsets put the inequalities into this form.

Sort both partial-sum streams lexicographically by

\[
(G_1,G_2,X).
\]

For each common coarse key, sweep the right stream in increasing \(X_B\). Maintain the minimum \(Y_A\) encountered among eligible left entries.

The test

\[
\min\_{X_A\le X_B}Y_A\le Y_B
\]

decides whether a witness exists.

The minimum also stores a corresponding tuple, so this is a witness-producing algorithm.

## 5.3 Generate the streams without materializing the halves

Split each half again.

For a group of \(d\) lists, materialize quarter-group sums of sizes

\[
M^{\lfloor d/2\rfloor}
\quad\text{and}\quad
M^{\lceil d/2\rceil}.
\]

Call these quarter-group lists \(P,Q\).

The full half sumset is

\[
P+Q.
\]

Sort \(Q\) lexicographically. For every \(p\in P\), the row

\[
p+Q
\]

is already sorted because lexicographic order is translation-invariant.

Merge these rows with a heap containing one current entry per row.

The resulting stream takes

\[
O(M^d\log M)
\]

time and

\[
O(M^{\lceil d/2\rceil})
\]

space.

Applying this to both halves proves the claimed bound because

\[
\left\lceil
\frac{\lceil k/2\rceil}{2}
\right\rceil
=
\left\lceil\frac k4\right\rceil.
\]

This is a four-list streaming construction in the spirit of the Schroeppel–Shamir time-space trade-off.

| \(k\) | Standard MITM time | Standard stored half | Streaming working space |
| ----: | -----------------: | -------------------: | ----------------------: |
|     3 |            \(M^2\) |                \(M\) |                   \(M\) |
|     4 |            \(M^2\) |              \(M^2\) |                   \(M\) |
|     5 |            \(M^3\) |              \(M^2\) |                 \(M^2\) |
|     6 |            \(M^3\) |              \(M^3\) |                 \(M^2\) |
|     7 |            \(M^4\) |              \(M^3\) |                 \(M^2\) |
|     8 |            \(M^4\) |              \(M^4\) |                 \(M^2\) |
|    12 |            \(M^6\) |              \(M^6\) |                 \(M^3\) |

### Reporting all witnesses

The same space bound can be retained for reporting.

Within an active coarse-key group, the eligible entries of each heap row form a contiguous interval of its sorted column list. Store the endpoints of that interval, together with the minimum \(Y\) in it.

A heap over these row minima identifies precisely the rows capable of satisfying the second inequality. A static range-minimum structure over the sorted column list allows recursive reporting of all qualifying entries in an active interval.

Each visited qualifying row reports at least one witness, and each left entry updates its row at most once per carry case.

This yields

\[
\boxed{
T\_{\mathrm{report}}
=
O_k(M^{\lceil k/2\rceil}\log M+Z)
}
\]

with

\[
\boxed{
S\_{\mathrm{working}}
=
O_k(M^{\lceil k/4\rceil})
}
\]

excluding output storage.

This is a meaningful improvement in memory even in the sparse regime where the time exponent remains unchanged.

---

# 6. Can multipoint evaluation, lattice methods or partitioning beat MITM?

## 6.1 A surprisingly strong worst-case reduction

There is a particularly simple reduction from ordinary real \(k\)-SUM to the torus problem.

Given \(k\) lists of real numbers, choose \(R\) large enough that every possible normalized sum satisfies

\[
\left|\frac{\sum_i x_i}{R}\right|<1.
\]

Map every number \(x\) to the torus point

\[
\boxed{
\phi(x)=
\left(
\frac{x}{R}\bmod1,\,
-\frac{x}{R}\bmod1
\right).
}
\]

All points lie on the same one-dimensional subgroup of the torus.

For any tuple, let

\[
t=\frac{\sum_i x_i}{R}\bmod1.
\]

If \(t\ne0\), its torus sum is

\[
(t,1-t).
\]

Both coordinates cannot belong to \([0,\epsilon)\) when \(\epsilon\le1/2\), because their sum is one.

If \(t=0\), both coordinates are zero.

The normalization ensures there is no nonzero integer sum after scaling. Hence

\[
\boxed{
\sum_i x_i=0
\iff
\sum_i\phi(x_i)\bmod1\in[0,\epsilon)^2.
}
\]

This works for **every** \(0<\epsilon\le1/2\), including both of your scales.

Therefore,

\[
\boxed{
k\text{-SUM}\le\_{\mathrm{fg}}
\text{2D torus box }k\text{-SUM}.
}
\]

Under the corresponding \(k\)-SUM conjecture, the worst-case time lower bound is

\[
M^{\lceil k/2\rceil-o(1)}.
\]

For \(k=3\), any general algorithm running in \(M^{3/2+o(1)}\), for example, would refute the ordinary 3SUM conjecture.

Notice that the reduction uses points on an extremely simple algebraic subgroup. Algebraic structure has a different effect here than in the two-set hyperbola incidence problem.

---

## 6.2 The random critical-density problem is equivalent to random modular \(k\)-SUM

The preceding reduction is a worst-case reduction. The independently uniform random model deserves separate treatment.

At the critical scale,

\[
\epsilon=M^{-k/2},
\]

there is a close two-way reduction to random \(k\)-SUM in a finite cyclic group of order approximately \(M^k\).

### From the torus to a finite group

Choose consecutive integers

\[
D=\lfloor1/\epsilon\rfloor,\qquad E=D-1.
\]

Round each point to

\[
a=\lfloor Dx\rfloor,\qquad b=\lfloor Ey\rfloor.
\]

Independent uniform torus points become independent uniform elements of

\[
G=\mathbb Z_D\times\mathbb Z_E.
\]

Since \(D,E\) are coprime,

\[
G\cong\mathbb Z\_{DE}.
\]

For a true torus solution, we necessarily have

\[
\sum_i a_i\bmod D
\in
\{0,-1,\ldots,-(k-1)\},
\]

and analogously for the second coordinate.

To derive this, write

\[
D\sum_i x_i
=
\sum_i a_i+\sum_i\{Dx_i\}.
\]

The fractional remainder sum lies in \([0,k)\), while the scaled target interval has width \(D\epsilon\le1\).

Thus only \(k^2\) modular target pairs need consideration.

Report their modular witnesses and verify the original coordinates.

At critical density,

\[
|G|=DE=\Theta(M^k),
\]

so the expected total number of modular candidate witnesses is \(O_k(1)\).

### From the finite group back to the torus

Conversely, start with independent uniform elements

\[
(a,b)\in \mathbb Z_D\times\mathbb Z_E.
\]

Generate independent uniform jitters \(\xi,\eta\in[0,1)\), and set

\[
x=\frac{a+\xi}{D},
\qquad
y=\frac{b+\eta}{E}.
\]

These are exactly independent uniform torus points.

Every modular zero-sum tuple now has its continuous sum inside

\[
[0,k/D)\times[0,k/E)
\pmod1.
\]

This rectangle can be covered by \(O_k(1)\) translates of the target \(\epsilon\)-box.

For each translated box, shift one input list by the appropriate constant. Its distribution remains uniform.

Report the candidate witnesses and check their original modular sums.

This proves an equivalence for reporting, up to linear overhead and a constant number of calls for fixed \(k\).

\[
\boxed{
\begin{aligned}
&\text{Uniform random torus }k\text{-SUM at }\epsilon=M^{-k/2}\\
&\qquad\equiv\_{\mathrm{fg}}
\text{Uniform random modular }k\text{-SUM at }|G|=\Theta(M^k).
\end{aligned}
}
\]

The equivalence also extends to exact decision algorithms with polylogarithmic overhead. Section 7 explains how to preserve the uniform distribution during witness extraction.

This identifies the appropriate average-case hardness assumption. An improvement over meet-in-the-middle for the uniform critical-density torus problem would also improve the corresponding random modular \(k\)-SUM problem.

The ordinary worst-case \(k\)-SUM conjecture alone cannot establish that average-case lower bound.

---

## 6.3 FFT and fast multipoint evaluation

After discretization, the natural group algebra has size

\[
U\asymp\epsilon^{-2}.
\]

Dense cyclic convolution costs

\[
\widetilde O_k(U).
\]

At critical density,

\[
U=M^k,
\]

which is substantially larger than

\[
M^{\lceil k/2\rceil}.
\]

One might instead project onto only the first coordinate.

The resulting one-dimensional universe has size

\[
U_x\asymp\epsilon^{-1}=M^{k/2}.
\]

The expected number of tuples satisfying just this projection is also

\[
M^k\epsilon=M^{k/2}.
\]

For odd \(k\), this looks particularly promising.

For example, when \(k=3\),

\[
U_x=M^{3/2},
\]

and there are only \(M^{3/2}\) expected first-coordinate candidates.

However, computing the number of projected witnesses by FFT does not automatically enumerate their identities or correlate those identities with the second-coordinate constraint.

That witness-recovery and correlation step is the central difficulty.

The same issue appears in a multipoint-evaluation formulation. An algorithm can efficiently evaluate an explicitly represented polynomial at many arguments. Extracting a particular coefficient of a product of sparse, high-degree generating functions while retaining the two simultaneous modular constraints is a different computational task.

The finite-group equivalence above captures exactly how strong such an improvement would be.

---

## 6.4 Lattice and geometric partitioning methods

Lattice techniques are most useful when the input lists have a compact arithmetic description that replaces arbitrary list membership with a bounded number of constraints.

For arbitrary lists, a vertex choice belongs to an explicitly enumerated finite set. The fact that the final sums live in two dimensions does not imply a two-dimensional lattice optimization problem.

The same issue arises with geometric partitioning.

After meet-in-the-middle, the geometric predicate is simply orthogonal range emptiness or dominance. That portion can already be solved in essentially linear time in the sizes of the two partial-sum sets.

The expensive part is generating the partial sums.

Consequently, a faster partitioning-based algorithm would have to operate directly on the implicit Cartesian products defining those sumsets.

| Paradigm                   | Critical-density cost or obstacle                                             |
| -------------------------- | ----------------------------------------------------------------------------- |
| Dense 2D FFT               | \(\widetilde O(M^k)\)                                                         |
| One-coordinate FFT         | \(M^{k/2+o(1)}\) for projected counting, with witness correlation unresolved  |
| Ordinary MITM              | \(\widetilde O(M^{\lceil k/2\rceil})\)                                        |
| Four-list streaming        | Same time exponent, \(M^{\lceil k/4\rceil}\) working space                    |
| Planar range searching     | Near-linear after partial sums have been generated                            |
| Lattice reduction          | Requires additional arithmetic structure for a guaranteed improvement         |
| General sub-MITM algorithm | Would improve \(k\)-SUM in the corresponding worst-case or average-case model |

---

# 7. Two technical refinements

## 7.1 Removing the \(\varepsilon\) from the hyperbola upper bound

For completeness, the exact \(O(M^{4/3})\) algorithmic upper bound can be obtained by combining planar cuttings with the entropy-based small-instance technique for Hopcroft-type problems.

Use the standard deterministic hierarchical planar cutting lemma for constant-complexity \(x\)-monotone arcs with bounded pairwise intersections, splitting each hyperbola into its two branches.

A \(1/r\)-cutting of \(N\) such curves has \(O(r^2)\) cells, construction and conflict-list cost \(O(Nr)\), and hierarchical point-location cost \(O(\log r)\) per point.

The predicate is symmetric, so the cutting can be applied in either orientation.

Choose

\[
r=(N/t)^{1/3}.
\]

After one cutting, split the query points in each cell into groups of size at most \(N/r^2\), producing \(O(r^2)\) groups. Dualize each group and apply another \(1/r\)-cutting.

The resulting subproblems have size \(O(t)\) on both sides, and their number is

\[
O((N/t)^{4/3}).
\]

The reduction cost is

\[
O(Nr\log N).
\]

Choosing \(t=\Theta(\log^3 N)\) makes this cost \(O(N^{4/3})\). Apply the same reduction once more to reach subproblems of size

\[
s=O((\log\log M)^3).
\]

For such a small problem, one more cutting produces \(O(s^{2/3})\) groups, each consisting in the dual orientation of \(O(s^{1/3})\) curves and \(O(s^{2/3})\) query points.

Each group can be solved using \(O(s^{2/3})\) sorted-list searches and elementary tests by ordering the intersection and pole events of its curves and locating query points in the resulting vertical order.

Across all groups, this is \(O(s^{4/3})\) searches.

The elementary comparisons involved are bounded-degree semialgebraic predicates on \(O(s)\) original variables. There are \(s^{O(1)}\) possible predicates, hence at most

\[
2^{O(s\log s)}
\]

realizable comparison patterns by the standard polynomial sign-pattern bound.

Precompute biased search trees over the possible outcomes. If \(W\) sign patterns remain before a search and \(W'\) remain after its answer, its comparison cost can be bounded by

\[
O(1+\log(W/W')).
\]

The logarithmic terms telescope, giving total comparison cost

\[
O(s^{4/3}+s\log s)=O(s^{4/3}).
\]

The required tables, including the possible small-subproblem groupings, can be generated with

\[
2^{s^{O(1)}}=M^{o(1)}
\]

preprocessing using fixed-degree real-algebraic sign determination.

For exact equalities, compute sign counts at the two symbolic levels \(C-\delta\) and \(C+\delta\), where \(\delta\) is a positive infinitesimal. Their difference gives the exact incidence count, including degenerate incidences. The local predicates have bounded algebraic complexity, so infinitesimal signs can be handled symbolically.

This removes the logarithmic overhead in the standard algebraic real-RAM and table-lookup model. The resulting algorithm is primarily of theoretical interest.

## 7.2 Why the random modular equivalence extends to exact decision

A straightforward decision-to-reporting reduction by repeatedly restricting lists has a subtle problem. Conditioning on earlier successful queries can bias the random input distribution seen by the decision algorithm.

There is a way around this using index-based partitions and fresh random padding.

Suppose the expected solution count is bounded by a constant \(\Lambda\).

For any selected subsets of the original lists, pad them back to size \(M\) with fresh independent uniform records.

For a fixed choice of index subsets, the resulting complete instance is again independently uniform.

If the original selected subsets have no solution, consider inserting the fresh records one at a time. Each new record completes at most \(M^{k-1}\) possible tuples. The probability it creates any solution is at most

\[
M^{k-1}\epsilon^2\le\frac{\Lambda}{M}.
\]

Consequently, the probability that padding preserves emptiness is at least

\[
\left(1-\frac{\Lambda}{M}\right)^{kM}
=\Omega\_{k,\Lambda}(1).
\]

A negative answer on the padded instance certifies that the selected subsets are empty. Repeating the padding \(O\_{k,\Lambda}(\log M)\) times makes the probability of failing to certify an empty instance polynomially small.

To recover witnesses, randomly partition each list into polylogarithmically many buckets, and test all combinations of buckets. Also test the restrictions corresponding to each bit of each original record index.

With high probability, every occupied combination contains a single true witness, whose indices can then be reconstructed and verified.

The sparse-output guarantee needed here follows from a useful moment bound. For every positive integer \(\ell\),

\[
\mathbb E[Z^\ell]
\le
\left(\ell^k\max(1,\Lambda)\right)^\ell.
\]

To prove it, classify ordered \(\ell\)-tuples of candidate solutions by the pattern of repeated input indices. There are at most \(\ell^{k\ell}\) patterns. If a pattern uses \(v\) distinct input records, at least \(v/k\) of its tuples introduce a fresh record when exposed sequentially. Every such tuple has conditional hit probability \(\epsilon^2\). Its contribution is therefore bounded using \(M^v(\epsilon^2)^{v/k}\).

Taking \(\ell=\lceil\log M\rceil\) shows that the probability of more than \((\log M)^{k+2}\max(1,\Lambda)\) witnesses is smaller than any fixed inverse polynomial for sufficiently large \(M\).

One can preselect all the bucket and bit-restriction queries independently of the data values. Every padded oracle input then has the correct uniform marginal distribution. Ambiguous results can be resolved by fresh partitions, with exhaustive verification as a sufficiently rare fallback.

The total expected overhead is polylogarithmic for fixed \(k\), and every accepted witness is verified exactly.

The same argument applies to uniform modular \(k\)-SUM with hit probability \(1/|G|\).

This establishes the claimed average-case equivalence for exact decision as well as reporting.

---

# 8. Final conclusions

For the hyperbola problem, I would distinguish the following bounds.

\[
\boxed{
\begin{array}{ll}
uv=C\text{ exactly}
&\Theta(M\log M),\\[1mm]
D\text{ distinct product levels}
&\widetilde O(\min\{MD,M^{4/3}\}),\\[1mm]
\text{bounded-degree algebraic support}
&O_d(M\log M),\\[1mm]
|uv-C|\le\Delta,\ \Delta>0
&O(M^{4/3}).
\end{array}
}
\]

The thin-band construction proves that the usual sign-based partitioning obstruction survives arbitrarily small positive thickness. I do not have an unrestricted \(\Omega(M^{4/3})\) lower bound for exact hyperbola incidences, or a general exponent improvement from the band promise alone.

For the torus problem,

\[
\boxed{\epsilon\_{\mathrm{critical}}=M^{-k/2}.}
\]

At that scale, the strongest general time-space combination established here is

\[
\boxed{
\begin{aligned}
T&=\widetilde O_k(M^{\lceil k/2\rceil}),\\
S&=O_k(M^{\lceil k/4\rceil}).
\end{aligned}
}
\]

A general improvement of the time exponent would improve ordinary \(k\)-SUM. An improvement specifically for independently uniform random inputs at critical density would improve random modular \(k\)-SUM.

The most promising structural question for the hyperbola problem is therefore whether your parameters occupy **few exact algebraic levels**. For the torus problem, it is whether your lists admit an **implicit representation of their partial sumsets** that avoids enumerating \(M^{\lceil k/2\rceil}\) tuples.

Those are materially stronger properties than approximate product equality and constant expected output size, respectively.
