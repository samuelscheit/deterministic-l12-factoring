// Verification of:
// 1. Weighted tensor S_{lambda,mu}(z) = prod_{i,j} (x_j - y_i + z^{lambda_i * mu_j})
// 2. Factored univariate Hasse evaluation for binary weights {1, 2}:
//    Q_lambda(X, z) = Q_1(X + z) * Q_2(X + z^2) (zero bivariate product trees!)
// 3. Exact >= 1/4 separation probability for {1, 2} weights on equal-nullity multi-collision matrices
// 4. Exact blind spot A_p = A_q <=> d_p = d_q (n = 23 * 89 = 2047, gamma = 2, d_23 = d_89 = 11)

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

function hasseDerivative(Q: bigint[], m: number, n: bigint): bigint[] {
	const out: bigint[] = [];
	for (let r = m; r < Q.length; r++) out.push(mod(binom(r, m) * Q[r], n));
	return out;
}

function evalPoly(P: bigint[], x: bigint, n: bigint): bigint {
	let acc = 0n;
	for (let i = P.length - 1; i >= 0; i--) acc = mod(acc * x + P[i], n);
	return acc;
}

// Direct O(uw) weighted tensor evaluation mod (n, z^(K+1))
function weightedDirect(
	n: bigint,
	baby: bigint[],
	giant: bigint[],
	lambda: number[],
	mu: number[],
	K: number
): bigint[] {
	let acc = new Array<bigint>(K + 1).fill(0n);
	acc[0] = 1n;
	for (let i = 0; i < giant.length; i++) {
		for (let j = 0; j < baby.length; j++) {
			const term = new Array<bigint>(K + 1).fill(0n);
			term[0] = mod(baby[j] - giant[i], n);
			const deg = lambda[i] * mu[j];
			if (deg <= K) term[deg] = mod(term[deg] + 1n, n);
			acc = seriesMul(acc, term, K, n);
		}
	}
	return acc;
}

// Factored univariate Hasse evaluation for binary weights lambda_i, mu_j in {1, 2}:
// Q_lambda(X, z) = Q_1(X + z) * Q_2(X + z^2)
function weightedBinaryHasse(
	n: bigint,
	baby: bigint[],
	giant: bigint[],
	lambda: number[],
	mu: number[],
	K: number
): bigint[] {
	const g1: bigint[] = [];
	const g2: bigint[] = [];
	for (let i = 0; i < giant.length; i++) {
		if (lambda[i] === 1) g1.push(giant[i]);
		else g2.push(giant[i]);
	}
	const Q1 = polyFromRoots(g1, n);
	const Q2 = polyFromRoots(g2, n);
	const H1 = Array.from({ length: K + 1 }, (_, m) => hasseDerivative(Q1, m, n));
	const H2 = Array.from({ length: Math.floor(K / 2) + 1 }, (_, m) => hasseDerivative(Q2, m, n));

	let acc = new Array<bigint>(K + 1).fill(0n);
	acc[0] = 1n;
	for (let j = 0; j < baby.length; j++) {
		const mj = mu[j];
		const s1 = new Array<bigint>(K + 1).fill(0n);
		for (let m = 0; m * mj <= K; m++) s1[m * mj] = evalPoly(H1[m], baby[j], n);
		const s2 = new Array<bigint>(K + 1).fill(0n);
		for (let m = 0; 2 * m * mj <= K; m++) s2[2 * m * mj] = evalPoly(H2[m], baby[j], n);
		const leaf = seriesMul(s1, s2, K, n);
		acc = seriesMul(acc, leaf, K, n);
	}
	return acc;
}

function firstNonzeroGcd(series: bigint[], n: bigint) {
	for (let k = 0; k < series.length; k++) {
		if (series[k] !== 0n) return { k, coeff: series[k], g: gcd(n, series[k]) };
	}
	return null;
}

// 1. Reproduce user's n = 143 example + verify factored univariate Hasse exact match
{
	const n = 143n;
	const w = 4, u = 3;
	const baby = Array.from({ length: w }, (_, j) => powMod(2n, j, n));
	const giant = Array.from({ length: u }, (_, i) => powMod(2n, (i + 1) * w, n));
	const lambda = [1, 1, 1];
	const mu = [1, 1, 2, 1];
	const d = weightedDirect(n, baby, giant, lambda, mu, 4);
	const h = weightedBinaryHasse(n, baby, giant, lambda, mu, 4);
	console.log("1. n=143 weighted S_{lambda,mu}(z):", d.map(String), "factored Hasse match:", JSON.stringify(d.map(String)) === JSON.stringify(h.map(String)));
	console.log("   First nonzero:", firstNonzeroGcd(d, n));
}

// 2. Test factored Hasse with mixed lambda in {1,2} and mu in {1,2} on equal-nullity multi-collision case:
// Take n = 11 * 13 = 143 with w = 5, u = 5 (uw = 25):
// d_11 = 10 => floor(25/10) = 2 collisions (k=10, 20)
// d_13 = 12 => floor(25/12) = 2 collisions (k=12, 24)
// Both primes have EQUAL nullity 2! Enumerate ALL 2^5 * 2^5 = 1024 binary weight pairs (lambda, mu) in {1, 2}!
{
	const n = 143n;
	const w = 5, u = 5;
	const baby = Array.from({ length: w }, (_, j) => powMod(2n, j, n));
	const giant = Array.from({ length: u }, (_, i) => powMod(2n, (i + 1) * w, n));

	// Check exact match on one mixed draw
	const sampleL = [1, 2, 1, 2, 1];
	const sampleM = [2, 1, 2, 1, 2];
	const sDir = weightedDirect(n, baby, giant, sampleL, sampleM, 8);
	const sHas = weightedBinaryHasse(n, baby, giant, sampleL, sampleM, 8);
	console.log("\n2. Equal-nullity=2 case (n=143, w=5, u=5, d_11=10, d_13=12):");
	console.log("   Mixed {1,2} factored Hasse exact match:", JSON.stringify(sDir.map(String)) === JSON.stringify(sHas.map(String)));

	// Exact separation fraction over all 1024 binary {1,2} weight assignments
	let separated = 0;
	let total = 0;
	for (let lm = 0; lm < 1 << u; lm++) {
		const lam = Array.from({ length: u }, (_, i) => ((lm >> i) & 1) + 1);
		for (let mm = 0; mm < 1 << w; mm++) {
			const mu = Array.from({ length: w }, (_, j) => ((mm >> j) & 1) + 1);
			// Compute ord_z mod 11 and mod 13 directly from collision matrices
			let w11 = 0, w13 = 0;
			for (let i = 0; i < u; i++) {
				for (let j = 0; j < w; j++) {
					const diff = (i + 1) * w - j;
					if (diff % 10 === 0) w11 += lam[i] * mu[j];
					if (diff % 12 === 0) w13 += lam[i] * mu[j];
				}
			}
			total++;
			if (w11 !== w13) separated++;
		}
	}
	console.log(`   Exact separation rate for {1,2} weights: ${separated}/${total} = ${(separated / total).toFixed(4)} (theoretical floor >= 0.25)`);
}

// 3. Blind spot A_p = A_q <=> d_p = d_q: n = 23 * 89 = 2047, gamma = 2 (2^11 - 1 = 2047 => d_23 = d_89 = 11)
{
	const n = 23n * 89n;
	const w = 4, u = 4; // uw = 16 >= 11
	const baby = Array.from({ length: w }, (_, j) => powMod(2n, j, n));
	const giant = Array.from({ length: u }, (_, i) => powMod(2n, (i + 1) * w, n));
	const lam = [1, 2, 1, 2];
	const mu = [2, 1, 2, 1];
	const s = weightedBinaryHasse(n, baby, giant, lam, mu, 6);
	console.log("\n3. Identical-order blind spot n=23*89=2047 (gamma=2, d_23 = d_89 = 11 => A_23 = A_89):");
	console.log("   S_{lambda,mu}(z):", s.map(String), "first nonzero:", firstNonzeroGcd(s, n));
}
