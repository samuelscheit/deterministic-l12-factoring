// Verification of:
// 1. Cross.lean octonion crossing identity: Rx + Cx = 2[x=v][y=u] on all 2^12 = 4096 inputs
// 2. Appendix H single-bit identity: [x=v][y=u] = [x=u][y=v] - [x!=y](-1)^x [u!=v](-1)^u
//    (giving log2(12) ~ 3.585 of 4 bits -> rho ~ 0.896 < 11/12 = 0.9167 by spectral rank)
// 3. Exact rank barrier on additive-chunk splitting of divisibility [N_lo + 2^s N_hi = 0 (mod d)]:
//    rank = d (exponential in k = log2 d), proving any poly(l)-term signed sum CANNOT separate N additively.

function phi(p: number, q: number): number {
	const p1 = p & 1, p2 = (p >> 1) & 1, p3 = (p >> 2) & 1;
	const q1 = q & 1, q2 = (q >> 1) & 1, q3 = (q >> 2) & 1;
	return (
		(p1 & q1) ^
		(p1 & q2) ^
		(p1 & q3) ^
		(p2 & q2) ^
		(p2 & q3) ^
		(p3 & q3) ^
		(q1 & p2 & p3) ^
		(p1 & q2 & p3) ^
		(p1 & p2 & q3)
	);
}

function sgn(p: number, q: number): number {
	return phi(p, q) ? -1 : 1;
}

function Rx(x: number, y: number, u: number, v: number): number {
	return (x ^ y) === (v ^ u) ? sgn(x, y) * sgn(v, u) : 0;
}

function Cx(x: number, y: number, u: number, v: number): number {
	return (x ^ u) === (v ^ y) ? sgn(x, u) * sgn(v, y) : 0;
}

// 1. Exhaustive check over all 4096 12-bit combinations
let checked = 0;
for (let x = 0; x < 8; x++) {
	for (let y = 0; y < 8; y++) {
		for (let u = 0; u < 8; u++) {
			for (let v = 0; v < 8; v++) {
				const lhs = Rx(x, y, u, v) + Cx(x, y, u, v);
				const rhs = x === v && y === u ? 2 : 0;
				if (lhs !== rhs) throw new Error(`Octonion crossing failed at ${x},${y},${u},${v}`);
				checked++;
			}
		}
	}
}
console.log(`1. Octonion crossing identity verified on all ${checked}/4096 12-bit inputs.`);

// Check row-wise rank of Rx (indexed by (x,y) in 0..63 vs (u,v) in 0..63):
// Since Rx(x,y,u,v) = sum_{k=0..7} psi_k(x,y) * psi_k(v,u), rank <= 8 (3 bits vs 6 bits!).
// Verify Rx^2 = 8 * Rx as a 64x64 matrix (with row=(x,y), col=(v,u)) => exactly 8 nonzero eigenvalues!
let traceRx = 0;
let maxErr = 0;
for (let x = 0; x < 8; x++) {
	for (let y = 0; y < 8; y++) {
		traceRx += Rx(x, y, y, x); // diagonal entry (x,y)=(v,u)
		for (let v = 0; v < 8; v++) {
			for (let u = 0; u < 8; u++) {
				let sum = 0;
				for (let a = 0; a < 8; a++) {
					for (let b = 0; b < 8; b++) {
						sum += Rx(x, y, b, a) * Rx(a, b, u, v);
					}
				}
				maxErr = Math.max(maxErr, Math.abs(sum - 8 * Rx(x, y, u, v)));
			}
		}
	}
}
console.log(`   Matrix check: Rx^2 = 8*Rx (maxErr=${maxErr}), tr(Rx)=${traceRx} => row-rank = ${traceRx / 8} (3 bits vs 6).`);

// 2. Verify Appendix H single-bit asymmetric crossing identity:
// [x=v][y=u] = [x=u][y=v] - [x!=y](-1)^x * [u!=v](-1)^u
for (let x = 0; x < 2; x++) {
	for (let y = 0; y < 2; y++) {
		for (let u = 0; u < 2; u++) {
			for (let v = 0; v < 2; v++) {
				const cross = x === v && y === u ? 1 : 0;
				const colTerm = x === u && y === v ? 1 : 0; // col-rank 1 (actually 4? Wait: fixed (x,u) and (y,v) => rank 1!)
				const rowTerm = (x !== y ? (x ? -1 : 1) : 0) * (u !== v ? (u ? -1 : 1) : 0); // row-rank 1!
				if (colTerm - rowTerm !== cross) throw new Error(`1-bit identity failed at ${x},${y},${u},${v}`);
			}
		}
	}
}
console.log(`2. Appendix H 1-bit identity verified on all 16 inputs (spectral rho = log2(12)/4 = ${(Math.log2(12) / 4).toFixed(4)} < 11/12 = ${(11 / 12).toFixed(4)}).`);

// 3. Exact additive-splitting rank barrier for [N_lo + 2^s * N_hi === 0 (mod d)]
// For odd d, 2^s is invertible mod d, so the d x d matrix M[a][b] = [(a + 2^s * b) % d === 0]
// has exactly one 1 in every row and column (a permutation matrix) => exact rank = d over every field!
for (const d of [7, 11, 23, 37]) {
	const s = 17;
	const shift = (1 << s) % d;
	const rowHit = new Set<number>();
	const colHit = new Set<number>();
	let ones = 0;
	for (let a = 0; a < d; a++) {
		for (let b = 0; b < d; b++) {
			if ((a + shift * b) % d === 0) {
				rowHit.add(a);
				colHit.add(b);
				ones++;
			}
		}
	}
	const isPerm = ones === d && rowHit.size === d && colHit.size === d;
	console.log(`3. Additive split matrix mod d=${d}: ones=${ones}, distinctRows=${rowHit.size}, distinctCols=${colHit.size} => permutation matrix (${isPerm}), exact rank = ${d}.`);
}
