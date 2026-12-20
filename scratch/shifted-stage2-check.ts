// Verification of Shifted Stage-2 Resultant S(z) = det(zI - L) = Res_X(P(X), Q(X+z)),
// Hasse-derivative truncated evaluation, comparison with product-tree backtracking,
// and projective elliptic pencil behavior with Z_0 = 0.

function gcd(a: bigint, b: bigint): bigint {
	a = a < 0n ? -a : a;
	b = b < 0n ? -b : b;
	while (b) [a, b] = [b, a % b];
	return a;
}

function mod(x: bigint, n: bigint): bigint {
	const r = x % n;
	return r < 0n ? r + n : r;
}

function powMod(base: bigint, exp: number, n: bigint): bigint {
	let r = 1n;
	let b = mod(base, n);
	let e = exp;
	while (e > 0) {
		if (e & 1) r = (r * b) % n;
		b = (b * b) % n;
		e >>= 1;
	}
	return r;
}

// Multiply truncated series A, B mod (n, z^(K+1))
function seriesMul(A: bigint[], B: bigint[], K: number, n: bigint): bigint[] {
	const C = new Array<bigint>(K + 1).fill(0n);
	for (let i = 0; i <= K; i++) {
		if (!A[i]) continue;
		for (let j = 0; i + j <= K; j++) {
			C[i + j] = (C[i + j] + A[i] * B[j]) % n;
		}
	}
	return C;
}

// Build polynomial prod (X - roots[i]) mod n as array [c0, c1, ...]
function polyFromRoots(roots: bigint[], n: bigint): bigint[] {
	let P = [1n];
	for (const r of roots) {
		const next = new Array<bigint>(P.length + 1).fill(0n);
		for (let i = 0; i < P.length; i++) {
			next[i] = mod(next[i] - P[i] * r, n);
			next[i + 1] = mod(next[i + 1] + P[i], n);
		}
		P = next;
	}
	return P;
}

// Exact binomial coefficient
function binom(n: number, k: number): bigint {
	if (k < 0 || k > n) return 0n;
	let num = 1n;
	let den = 1n;
	for (let i = 1; i <= k; i++) {
		num *= BigInt(n - i + 1);
		den *= BigInt(i);
	}
	return num / den;
}

// Hasse derivative Q^[m](X) = sum_{r>=m} C(r, m) q_r X^(r-m) mod n (zero divisions!)
function hasseDerivative(Q: bigint[], m: number, n: bigint): bigint[] {
	const out: bigint[] = [];
	for (let r = m; r < Q.length; r++) {
		out.push(mod(binom(r, m) * Q[r], n));
	}
	return out;
}

function evalPoly(P: bigint[], x: bigint, n: bigint): bigint {
	let acc = 0n;
	for (let i = P.length - 1; i >= 0; i--) {
		acc = mod(acc * x + P[i], n);
	}
	return acc;
}

// Compute S(z) = det(zI - L) directly from diagonal entries AND via Hasse derivatives of Q at baby steps
function computeShiftedStage2(n: bigint, gamma: bigint, w: number, u: number, K: number) {
	const baby: bigint[] = [];
	for (let j = 0; j < w; j++) baby.push(powMod(gamma, j, n));
	const giant: bigint[] = [];
	for (let i = 1; i <= u; i++) giant.push(powMod(gamma, i * w, n));

	// Method 1: Direct product over diagonal entries z - (giant[i] - baby[j])
	let direct = new Array<bigint>(K + 1).fill(0n);
	direct[0] = 1n;
	for (const g of giant) {
		for (const b of baby) {
			const d = mod(g - b, n);
			const lin = new Array<bigint>(K + 1).fill(0n);
			lin[0] = mod(-d, n);
			if (K >= 1) lin[1] = 1n;
			direct = seriesMul(direct, lin, K, n);
		}
	}

	// Method 2: Hasse derivatives Q^[m](baby[j]) — zero inversions mod n!
	const Q = polyFromRoots(giant, n);
	const Qhasse = Array.from({ length: K + 1 }, (_, m) => hasseDerivative(Q, m, n));
	let viaHasse = new Array<bigint>(K + 1).fill(0n);
	viaHasse[0] = 1n;
	const leafVals: bigint[] = [];
	for (const b of baby) {
		const localSeries = Qhasse.map((Qm) => evalPoly(Qm, b, n));
		leafVals.push(localSeries[0]);
		viaHasse = seriesMul(viaHasse, localSeries, K, n);
	}

	return { direct, viaHasse, leafVals, Q, Qhasse, baby };
}

function firstNonzeroGcd(series: bigint[], n: bigint): { k: number; coeff: bigint; g: bigint } | null {
	for (let k = 0; k < series.length; k++) {
		if (series[k] !== 0n) {
			return { k, coeff: series[k], g: gcd(n, series[k]) };
		}
	}
	return null;
}

// 1. Reproduce user's n = 77, gamma = 2, w = 4, u = 3
{
	const n = 77n;
	const r = computeShiftedStage2(n, 2n, 4, 3, 5);
	const match = JSON.stringify(r.direct.map(String)) === JSON.stringify(r.viaHasse.map(String));
	console.log("1. n=77 (d_7=3 [null 4], d_11=10 [null 1]):");
	console.log("   S(z) mod z^6:", r.direct.map(String), "Hasse exact match:", match);
	console.log("   First nonzero of S(z):", firstNonzeroGcd(r.direct, n));
	console.log("   Leaf Q(gamma^j) gcds:", r.leafVals.map((v) => gcd(n, v)));
}

// 2. Equal-nullity case: n = 77, gamma = 2? No, need d_p and d_q with SAME floor(uw/d_p) = floor(uw/d_q) = 1
// Take n = 11 * 13 = 143, gamma = 2: d_11 = 10, d_13 = 12; w = 4, u = 3 (uw = 12)
// floor(12/10) = 1 (at 10 = 4*3 - 2 => j=2), floor(12/12) = 1 (at 12 = 4*3 - 0 => j=0)
{
	const n = 11n * 13n;
	const r = computeShiftedStage2(n, 2n, 4, 3, 5);
	console.log("\n2. Equal-nullity n=11*13=143 (d_11=10 [null 1], d_13=12 [null 1], w=4, u=3):");
	console.log("   S(z) mod z^6:", r.direct.map(String));
	console.log("   All S(z) coeff gcds:", r.direct.map((c) => gcd(n, c)));
	console.log("   Leaf Q(gamma^j) gcds (backtracking):", r.leafVals.map((v) => gcd(n, v)));
}

// 3. Same-column collision, different giant-step multiplicity:
// Need d_p | w and d_q | 2w (not w), e.g. w = 4, u = 2 (uw = 8): d_p = 4, d_q = 8!
// p = 5 has ord_5(2) = 4; q = 17 has ord_17(2) = 8! n = 5 * 17 = 85!
// Mod 5: multiples of 4 in 1..8 are 4 (i=1,j=0) and 8 (i=2,j=0) => BOTH at j=0, nullity 2!
// Mod 17: multiple of 8 in 1..8 is 8 (i=2,j=0) => at j=0, nullity 1!
{
	const n = 5n * 17n;
	const r = computeShiftedStage2(n, 2n, 4, 2, 4);
	console.log("\n3. Same-column n=5*17=85 (d_5=4 [null 2 at j=0], d_17=8 [null 1 at j=0], w=4, u=2):");
	console.log("   S(z) mod z^5:", r.direct.map(String));
	console.log("   First nonzero of S(z):", firstNonzeroGcd(r.direct, n));
	console.log("   Leaf Q(gamma^j) gcds (baby-step backtracking):", r.leafVals.map((v) => gcd(n, v)));
	console.log("   Single-point derivative gcd(n, Q'(gamma^0)):", gcd(n, evalPoly(r.Qhasse[1], r.baby[0], n)));
}
