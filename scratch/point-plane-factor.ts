// Exact quotient-free 0.5n-bit reduction of balanced integer factorization N = p * q
// to 3D Point-Plane Incidence in R^3:
//   Write n = 4m, p = p0 + 2^m * p1, q = q0 + 2^m * q1 (p1 in [2^(m-1), 2^m))
//   - q0(p0) = N * p0^-1 mod 2^m            (0 extra bits!)
//   - q1(p1, delta) = floor(N / (2^(2m)*p1)) - delta, delta in {0, 1, 2, 3, 4} (at most 5 values!)
//   - Point in R^3:  P(p0)        = (p0, q0(p0), A(p0))
//   - Plane in R^3:  H(p1, delta) : q1 * X + p1 * Y + Z + B(p1, delta) = 0
//   Theorem: p0 + 2^m * p1 divides N (with balanced cofactor) <=> P(p0) lies on H(p1, delta).

function mod(x: bigint, m: bigint): bigint {
	const r = x % m;
	return r < 0n ? r + m : r;
}

function invModPow2(a: bigint, bits: number): bigint {
	const mask = (1n << BigInt(bits)) - 1n;
	let y = 1n;
	for (let step = 1; step < bits; step <<= 1) {
		y = (y * (2n - ((a * y) & mask))) & mask;
	}
	return y & mask;
}

function testPointPlaneReduction(pTrue: bigint, qTrue: bigint) {
	const N = pTrue * qTrue;
	const n = N.toString(2).length;
	const k = Math.ceil(n / 2); // p < 2^k
	const m = Math.floor(k / 2); // low limb = m bits, high limb = k - m bits
	const twoM = 1n << BigInt(m);
	const two2M = 1n << BigInt(2 * m);
	const Nlo = N & (twoM - 1n);
	const Nhi = N >> BigInt(m);

	// Build points P(p0) for odd p0 in [1, 2^m)
	const points: { p0: bigint; x: bigint; y: bigint; z: bigint }[] = [];
	for (let p0 = 1n; p0 < twoM; p0 += 2n) {
		const q0 = mod(N * invModPow2(p0, m), twoM);
		const A = (p0 * q0 - Nlo) >> BigInt(m);
		points.push({ p0, x: p0, y: q0, z: A });
	}

	// Build planes H(p1, delta) for balanced high limb p1 in [2^(k-m-1), 2^(k-m))
	const planes: { p1: bigint; delta: bigint; a: bigint; b: bigint; d: bigint }[] = [];
	const minP1 = 1n << BigInt(Math.max(0, k - m - 1));
	const maxP1 = 1n << BigInt(k - m);
	for (let p1 = minP1; p1 < maxP1; p1++) {
		const q1Hat = N / (two2M * p1);
		const maxDelta = N / (two2M * p1 * (p1 + 1n)) + 2n;
		for (let delta = 0n; delta <= maxDelta; delta++) {
			const q1 = q1Hat - delta;
			if (q1 < 0n) continue;
			const B = twoM * p1 * q1 - Nhi;
			planes.push({ p1, delta, a: q1, b: p1, d: B });
		}
	}

	// Check all point-plane incidences (ground truth verification)
	const found: { p: bigint; q: bigint; delta: bigint }[] = [];
	for (const pt of points) {
		for (const pl of planes) {
			if (pl.a * pt.x + pl.b * pt.y + pt.z + pl.d === 0n) {
				const p = pt.p0 + twoM * pl.p1;
				const q = pt.y + twoM * pl.a;
				if (p * q !== N) throw new Error(`False positive! p=${p}, q=${q}, p*q=${p * q} != N=${N}`);
				found.push({ p, q, delta: pl.delta });
			}
		}
	}

	console.log(
		`N=${N} = ${pTrue}*${qTrue} (n=${n} bits, m=${m}): ` +
			`${points.length} points in R^3, ${planes.length} planes => ` +
			`incidences: ${found.map((f) => `(${f.p}×${f.q}, δ=${f.delta})`).join(", ")}`
	);
	if (!found.some((f) => f.p === pTrue || f.p === qTrue)) {
		throw new Error(`Missed true factor for N=${N}!`);
	}
}

testPointPlaneReduction(131n, 197n); // 15-bit N, m=4
testPointPlaneReduction(257n, 389n); // 17-bit N, m=5
testPointPlaneReduction(521n, 787n); // 19-bit N, m=5
testPointPlaneReduction(1031n, 1601n); // 21-bit N, m=6
