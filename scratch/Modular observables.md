# Where Ramanujan’s discriminant survives

**A proven CFT observable.** In the Monster CFT, one can scale a weight-12 primary $v$ so its chiral torus one-point trace, including oscillators, is

$$
\operatorname{Tr}_{V^\natural}\!\left(o(v)q^{L_0-1}\right)
=\Delta(q)=\eta(q)^{24}=\sum_{n\ge1}\tau(n)q^n,\qquad q=e^{2\pi i z}.
$$

Thus $\tau(n)$ is a signed trace of the zero mode $o(v)$ at conformal weight $n+1$. For example, $-24$ is the trace at weight three. State multiplicities come from the vacuum character. [Dong–Mason, Theorem 3 and p. 4](https://arxiv.org/pdf/math/9803116#page=4) and [Miezaki, §2.2](https://arxiv.org/pdf/1005.2057#page=4).

**What the oscillators change.** Write $\Theta_{L,P}=\sum_{x\in L}P(x)q^{\|x\|^2/2}$ and $\Theta_L=\Theta_{L,1}$.

- For rank-24 even unimodular lattices with root counts $r_L,r_M$, $\Theta_L-\Theta_M=(r_L-r_M)\Delta$. Dividing by $\eta^{24}$ leaves only $r_L-r_M$, equal to 720 for $E_8^3$ versus Leech. [Gaberdiel–Volpato, Table 1 and (4.36)](https://arxiv.org/pdf/0903.4107#page=19).
- In standard $E_8$ coordinates, take $P(x)=\operatorname{Re}((x_1+i x_2)^8)/120$. The weighted theta series is a weight-12 cusp form. Its root sum is one, fixing it to $\Delta$. I checked the first five shell sums $1,-24,252,-1472,4830$. The primary trace is $\Delta/\eta^8=\eta^{16}=q^{2/3}(1-16q+104q^2+\cdots)$. [Dong–Mason–Nagatomo, Theorem 3](https://arxiv.org/pdf/math/0004132#page=4).
- The [Yau–Zaslow K3 BPS count](https://arxiv.org/pdf/hep-th/9512121#page=5) gives $q/\Delta=1+24q+324q^2+\cdots$ with the vacuum energy removed.

**Proposed one-loop test.** Can a 16-gauge-boson heterotic correlator contain a nonzero $|\Delta|^2$ term before integration? Project eight Cartan currents in each $E_8$ with the traceless tensor of $P$. Pair contractions vanish, suggesting a left-moving factor $\Theta_{E_8,P}^2/\eta^{24}=\Delta$. [Gerken, Kleinschmidt and Schlotterer, (2.10)–(2.12)](https://arxiv.org/pdf/1811.02548#page=9) give the four-point setup.

On the supersymmetric side, fix [Monteiro–Ren’s basis, §9.4](https://arxiv.org/pdf/2510.02455#page=26). Their field-theory limit cannot detect the cusp coefficient. Strip off the Koba–Nielsen factor, sum over spin structures at finite modulus and subtract all non-cusp terms. The proposed remainder must begin $C(\bar q-24\bar q^2+\cdots)$. A linear coefficient that vanishes for all kinematics rules out this term in that basis. A different ratio falsifies the pure cusp interpretation. Neither test establishes a nonzero integrated amplitude.
