// Verification of:
// 1. Quotient-free divisibility: d | N <=> Q_N(d) = (N * d^-1 mod 2^(l+k)) < 2^l
// 2. Two-sided Forbidden-Gap Theorem for odd 3 <= d < 2^k:
//      d | N  => Q_N(d) / 2^(l+k) in (0, (1/3) * 2^-k)
//      d !| N => Q_N(d) / 2^(l+k) in [2^-k, 1 - 2^-k + 2^(-2k))
// 3. Exact divisor recovery from P_a(t) when every term alpha_j * t^j mod 1
//    is truncated to ONLY k + ceil(log2(4J)) fractional bits (dropping low l-bit carries!)

function mod(x: bigint, m: bigint): bigint {
	const r = x % m;
	return r < 0n ? r + m : r;
}

// 2-adic inverse of odd a mod 2^bits via Newton lifting
function invModPow2(a: bigint, bits: number): bigint {
	const mask = (1n << BigInt(bits)) - 1n;
	let y = 1n;
	for (let p = 1; p < bits; p <<= 1) {
		y = (y * (2n - ((a * y) & mask))) & mask;
	}
	return y & mask;
}

function testQuotientFreeAndGap(N: bigint, k: number, b: number) {
	const l = N.toString(2).length;
	const Mbits = l + k;
	const M = 1n << BigInt(Mbits);
	const limit = 1n << BigInt(l);
	const J = Math.ceil(Mbits / b);
	const guardBits = Math.ceil(Math.log2(4 * J)) + 1;
	const precBits = k + guardBits;
	const shiftToPrec = BigInt(Mbits - precBits); // keep only top (k + guardBits) bits of each term!
	const precMod = 1n << BigInt(precBits);
	// Decision threshold: true divisor < (1/3) * 2^guardBits, error < (1/4) * 2^guardBits
	// Safe threshold: (2/3) * 2^guardBits (strictly between 1/3 + 1/4 = 7/12 and 1 - 1/4 = 3/4!)
	const thresh = (2n * (1n << BigInt(guardBits))) / 3n;

	let exactDivs: bigint[] = [];
	let qfDivs: bigint[] = [];
	let truncPolyDivs: bigint[] = [];

	let maxTrueRatio = 0;
	let minFalseLowRatio = Infinity;
	let maxFalseHighGap = Infinity; // distance from 1, scaled by 2^k

	const twoK = Number(1n << BigInt(k));
	const Mfloat = Number(M);

	// Sweep odd prefixes a in [1, 2^b)
	for (let a = 1n; a < 1n << BigInt(b); a += 2n) {
		const aInv = invModPow2(a, Mbits);
		// Build coefficients c_j = N * aInv * (-2^b * aInv)^j mod M
		const step = mod(-(1n << BigInt(b)) * aInv, M);
		const coeffs: bigint[] = [];
		let cur = mod(N * aInv, M);
		for (let j = 0; j < J; j++) {
			coeffs.push(cur);
			cur = mod(cur * step, M);
		}

		const maxT = 1n << BigInt(k - b);
		for (let t = 0n; t < maxT; t++) {
			const d = a + (t << BigInt(b));
			if (d <= 1n) continue;

			// 1. Ground truth
			const isDiv = N % d === 0n;
			if (isDiv) exactDivs.push(d);

			// 2. Exact quotient-free Q_N(d)
			const Q = mod(N * invModPow2(d, Mbits), M);
			const isQfDiv = Q < limit;
			if (isQfDiv) qfDivs.push(d);

			const ratioScaled = (Number(Q) / Mfloat) * twoK; // in [0, 2^k)
			if (isDiv) {
				if (ratioScaled > maxTrueRatio) maxTrueRatio = ratioScaled;
			} else {
				if (ratioScaled < minFalseLowRatio) minFalseLowRatio = ratioScaled;
				const distFrom1 = twoK - ratioScaled;
				if (distFrom1 < maxFalseHighGap) maxFalseHighGap = distFrom1;
			}

			// 3. Truncated polynomial sum: drop ALL low (l - guardBits) bits of EVERY term c_j * t^j!
			let truncSum = 0n;
			let tPow = 1n;
			for (let j = 0; j < J; j++) {
				const termFull = mod(coeffs[j] * tPow, M);
				// Truncate each term independently to top (k + guardBits) bits!
				const termTrunc = termFull >> shiftToPrec;
				truncSum = (truncSum + termTrunc) & (precMod - 1n);
				tPow *= t;
			}
			// Also handle wrap-around near 0 (within +-thresh mod 2^precBits):
			// Since true value is in (0, (1/3)*2^g) and truncation rounds DOWN each of J terms by < 1,
			// truncSum can underflow slightly below 0 (wrapping near precMod - J)!
			const wrappedDist = truncSum < thresh || precMod - truncSum <= BigInt(J);
			if (wrappedDist) truncPolyDivs.push(d);
		}
	}

	const matchQf = JSON.stringify(exactDivs.map(String)) === JSON.stringify(qfDivs.map(String));
	const matchTrunc = JSON.stringify(exactDivs.map(String)) === JSON.stringify(truncPolyDivs.map(String));
	console.log(`N=${N} (l=${l}, k=${k}, b=${b}, J=${J}, precBits=${precBits} vs Mbits=${Mbits}):`);
	console.log(`  Divisors found: [${exactDivs.join(", ")}] | exact Q_N match: ${matchQf} | truncated-term match: ${matchTrunc}`);
	console.log(
		`  Forbidden gap (units of 2^-k): max(true)=${maxTrueRatio.toFixed(4)} (<0.3333), ` +
			`min(false_low)=${minFalseLowRatio.toFixed(4)} (>=1.0000), min(1 - false_high)=${maxFalseHighGap.toFixed(4)} (>=${(1 - 1 / twoK).toFixed(4)})`
	);
	if (!matchQf || !matchTrunc) throw new Error("MISMATCH!");
}

// Test both balanced (k ~ l/2) and prime-sensitive (k << l) regimes!
testQuotientFreeAndGap(257n * 641n, 10, 4); // l=18, k=10 (balanced)
testQuotientFreeAndGap(37n * 1000003n, 8, 3); // l=26, k=8 (small factor k << l)
testQuotientFreeAndGap(17n * 23n * 9999991n, 9, 3); // l=32, k=9 (multiple small divisors, k << l)
