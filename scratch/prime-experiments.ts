// Saved verification script covering:
// 1. Formal group extraction ([n]_E(T) mod n for Gm and E: y^2 = x^3 + x)
// 2. Torus-projected cyclotomic resultants (Phi_3 p+1 and Phi_5 Phi_4(p))
// 3. Binary-recursive Frobenius tensor T(n) = (C + aI)^n - C^n - aI hit-rate scaling

function gcd(a: bigint, b: bigint): bigint {
	a = a < 0n ? -a : a;
	b = b < 0n ? -b : b;
	while (b) [a, b] = [b, a % b];
	return a;
}

function polyTrim(A: bigint[]): bigint[] {
	let e = A.length;
	while (e > 0 && A[e - 1] === 0n) e--;
	return A.slice(0, e);
}

function polyMod(A: bigint[], B: bigint[], n: bigint): bigint[] {
	const a = A.map((x) => ((x % n) + n) % n);
	const degB = B.length - 1;
	for (let i = a.length - 1; i >= degB; i--) {
		const c = a[i];
		if (!c) continue;
		for (let j = 0; j <= degB; j++) {
			a[i - degB + j] = (a[i - degB + j] - c * B[j]) % n;
			if (a[i - degB + j] < 0n) a[i - degB + j] += n;
		}
	}
	return polyTrim(a.slice(0, degB));
}

function polyMulMod(A: bigint[], B: bigint[], Mpoly: bigint[], n: bigint): bigint[] {
	const res = new Array<bigint>(A.length + B.length).fill(0n);
	for (let i = 0; i < A.length; i++) {
		for (let j = 0; j < B.length; j++) {
			res[i + j] = (res[i + j] + A[i] * B[j]) % n;
		}
	}
	return polyMod(res, Mpoly, n);
}

function polyPowMod(base: bigint[], exp: bigint, Mpoly: bigint[], n: bigint): bigint[] {
	let res = [1n];
	let b = polyMod(base, Mpoly, n);
	let e = exp;
	while (e > 0n) {
		if (e & 1n) res = polyMulMod(res, b, Mpoly, n);
		b = polyMulMod(b, b, Mpoly, n);
		e >>= 1n;
	}
	return res;
}

function polySub(A: bigint[], B: bigint[], n: bigint): bigint[] {
	const len = Math.max(A.length, B.length);
	const res: bigint[] = [];
	for (let i = 0; i < len; i++) {
		const v = ((A[i] ?? 0n) - (B[i] ?? 0n)) % n;
		res.push(v < 0n ? v + n : v);
	}
	return polyTrim(res);
}

function detMod(mat: bigint[][], n: bigint): bigint {
	const m = mat.length;
	const A = mat.map((r) => r.slice());
	let sign = 1n;
	let prev = 1n;
	for (let k = 0; k < m; k++) {
		if (A[k][k] === 0n) {
			let sw = -1;
			for (let r = k + 1; r < m; r++) {
				if (A[r][k] !== 0n) {
					sw = r;
					break;
				}
			}
			if (sw === -1) return 0n;
			[A[k], A[sw]] = [A[sw], A[k]];
			sign = -sign;
		}
		for (let i = k + 1; i < m; i++) {
			for (let j = k + 1; j < m; j++) {
				A[i][j] = (A[k][k] * A[i][j] - A[i][k] * A[k][j]) / prev;
			}
			A[i][k] = 0n;
		}
		prev = A[k][k];
	}
	const d = sign * A[m - 1][m - 1];
	return ((d % n) + n) % n;
}

function resultantMod(F: bigint[], G: bigint[], n: bigint): bigint {
	const f = polyTrim(F);
	const g = polyTrim(G);
	const df = f.length - 1;
	const dg = g.length - 1;
	if (dg < 0) return 0n;
	if (dg === 0) {
		let r = 1n;
		for (let i = 0; i < df; i++) r = (r * g[0]) % n;
		return r;
	}
	const size = df + dg;
	const M = Array.from({ length: size }, () => new Array<bigint>(size).fill(0n));
	for (let r = 0; r < dg; r++) for (let c = 0; c <= df; c++) M[r][r + c] = f[df - c];
	for (let r = 0; r < df; r++) for (let c = 0; c <= dg; c++) M[dg + r][r + c] = g[dg - c];
	return detMod(M, n);
}

// 1. Torus-projected resultant demos
function runTorusDemos() {
	// p+1 torus on n = 23 * 67 = 1541
	const n1 = 23n * 67n;
	const phi3 = [1n, 1n, 1n];
	const hNaive1 = polySub(polyPowMod([3n, 1n], 24n, phi3, n1), [1n], n1);
	const hTorus1 = polySub(polyPowMod([3n, 1n], 24n, phi3, n1), polyPowMod([3n, 0n, 1n], 24n, phi3, n1), n1);
	console.log("Torus p+1 (n=1541):", {
		naiveGcd: gcd(n1, resultantMod(phi3, hNaive1, n1)),
		torusGcd: gcd(n1, resultantMod(phi3, hTorus1, n1)),
	});

	// Phi_4 torus on n = 1433 * 67 = 96011
	const n2 = 1433n * 67n;
	const phi5 = [1n, 1n, 1n, 1n, 1n];
	const M2 = 2053490n;
	const hNaive2 = polySub(polyPowMod([3n, 1n], M2, phi5, n2), [1n], n2);
	const hTorus2 = polySub(
		polyPowMod([3n, 1n], M2, phi5, n2),
		polyPowMod([3n, 0n, 0n, 0n, 1n], M2, phi5, n2),
		n2
	);
	console.log("Torus Phi_4 (n=96011):", {
		naiveGcd: gcd(n2, resultantMod(phi5, hNaive2, n2)),
		torusGcd: gcd(n2, resultantMod(phi5, hTorus2, n2)),
	});
}

// 2. Frobenius tensor T(n) = (C + aI)^n - C^n - aI hit rate
function matMul(A: bigint[][], B: bigint[][], n: bigint): bigint[][] {
	return [
		[(A[0][0] * B[0][0] + A[0][1] * B[1][0]) % n, (A[0][0] * B[0][1] + A[0][1] * B[1][1]) % n],
		[(A[1][0] * B[0][0] + A[1][1] * B[1][0]) % n, (A[1][0] * B[0][1] + A[1][1] * B[1][1]) % n],
	];
}

function matPow(M: bigint[][], exp: bigint, n: bigint): bigint[][] {
	let R = [
		[1n, 0n],
		[0n, 1n],
	];
	let B = M.map((r) => r.map((x) => ((x % n) + n) % n));
	let e = exp;
	while (e > 0n) {
		if (e & 1n) R = matMul(R, B, n);
		B = matMul(B, B, n);
		e >>= 1n;
	}
	return R;
}

function hitModPrime(n: bigint, p: bigint, a: bigint): boolean {
	const C = [
		[0n, p - 1n],
		[1n, p - 1n],
	];
	const A = [
		[a % p, p - 1n],
		[1n, (p - 1n + a) % p],
	];
	const U = matPow(A, n, p);
	const V = matPow(C, n, p);
	const T00 = (U[0][0] - V[0][0] - a + 3n * p) % p;
	const T01 = (U[0][1] - V[0][1] + 2n * p) % p;
	const T10 = (U[1][0] - V[1][0] + 2n * p) % p;
	const T11 = (U[1][1] - V[1][1] - a + 3n * p) % p;
	return (T00 * T11 - T01 * T10) % p === 0n;
}

function runFrobeniusScan() {
	for (const [p, q] of [
		[19n, 11n],
		[1009n, 1013n],
		[10009n, 10037n],
	]) {
		const n = p * q;
		const hitsP: bigint[] = [];
		const hitsQ: bigint[] = [];
		for (let a = 2n; a < p; a++) if (hitModPrime(n, p, a)) hitsP.push(a);
		for (let a = 2n; a < q; a++) if (hitModPrime(n, q, a)) hitsQ.push(a);
		console.log(`Frobenius T(${p}*${q}) nontrivial shifts a in [2..p-1]:`, { hitsP, hitsQ });
	}
}

runTorusDemos();
runFrobeniusScan();
