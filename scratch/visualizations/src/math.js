// Core prime-vector mathematics aligned with prime.ts
// Positive integers as the free commutative monoid: Z+ ~= direct sum of N0 * e_p

(function (global) {
	'use strict';

	// Curated signature palette for the first 12 primes, then golden-angle HSL
	const SIGNATURE_COLORS = [
		'#38bdf8', // 2  - cyan
		'#fbbf24', // 3  - amber
		'#fb7185', // 5  - coral rose
		'#34d399', // 7  - emerald
		'#a78bfa', // 11 - violet
		'#fb923c', // 13 - tangerine
		'#818cf8', // 17 - indigo
		'#a3e635', // 19 - lime
		'#f472b6', // 23 - pink
		'#2dd4bf', // 29 - teal
		'#facc15', // 31 - gold
		'#60a5fa', // 37 - sky
	];

	function primeColor(primeIndex) {
		if (primeIndex < SIGNATURE_COLORS.length) {
			return SIGNATURE_COLORS[primeIndex];
		}
		const hue = (primeIndex * 137.508 + 210) % 360;
		return `hsl(${hue.toFixed(1)}, 76%, 66%)`;
	}

	// Mirrors prime.ts: multiplicativeClosure
	function multiplicativeClosure(generators, limit) {
		const closure = new Set([1]);
		for (const value of closure) {
			for (const generator of generators) {
				const product = value * generator;
				if (product <= limit) {
					closure.add(product);
				}
			}
		}
		return closure;
	}

	// Mirrors prime.ts: nextPrime
	function nextPrime(primes, maxLimit) {
		let limit = 2;
		while (true) {
			const bound = maxLimit ? Math.min(limit, maxLimit) : limit;
			const closure = multiplicativeClosure(primes, bound);
			for (let n = 2; n <= bound; n++) {
				if (!closure.has(n)) {
					return n;
				}
			}
			if (maxLimit && bound >= maxLimit) {
				return null;
			}
			limit *= 2;
		}
	}

	// Derive all primes <= limit using multiplicative closure
	function derivePrimesUpTo(limit) {
		const primes = [];
		while (true) {
			const p = nextPrime(primes, limit);
			if (p === null) break;
			primes.push(p);
		}
		return primes;
	}

	// Build step-by-step closure history for Closure Step visualization
	function buildClosureHistory(limit) {
		const primes = derivePrimesUpTo(limit);
		const steps = [];

		// Step 0: empty basis, only {1}
		steps.push({
			step: 0,
			discoveredPrime: null,
			primes: [],
			closure: new Set([1]),
			newlyAdded: new Set([1]),
			nextGap: limit >= 2 ? 2 : null,
		});

		let prevClosure = new Set([1]);
		for (let i = 0; i < primes.length; i++) {
			const activePrimes = primes.slice(0, i + 1);
			const closure = multiplicativeClosure(activePrimes, limit);
			const newlyAdded = new Set();
			for (const n of closure) {
				if (!prevClosure.has(n)) newlyAdded.add(n);
			}
			let nextGap = null;
			for (let n = 2; n <= limit; n++) {
				if (!closure.has(n)) {
					nextGap = n;
					break;
				}
			}
			steps.push({
				step: i + 1,
				discoveredPrime: primes[i],
				primes: activePrimes,
				closure,
				newlyAdded,
				nextGap,
			});
			prevClosure = closure;
		}

		return steps;
	}

	// Prime factorization as Map<prime, exponent>
	function factorize(n, primes) {
		const factors = new Map();
		if (n <= 1) return factors;
		let rem = n;
		for (let i = 0; i < primes.length; i++) {
			const p = primes[i];
			if (p * p > rem) break;
			let exp = 0;
			while (rem % p === 0) {
				rem /= p;
				exp++;
			}
			if (exp > 0) factors.set(p, exp);
		}
		if (rem > 1) {
			factors.set(rem, (factors.get(rem) || 0) + 1);
		}
		return factors;
	}

	// Dense exponent vector aligned to primes array
	function primeVector(n, primes) {
		const factors = factorize(n, primes);
		return primes.map((p) => factors.get(p) || 0);
	}

	// Compose integer from exponent vector
	function composeFromVector(vec, primes) {
		let val = 1;
		for (let i = 0; i < vec.length; i++) {
			if (vec[i] > 0) {
				val *= Math.pow(primes[i], vec[i]);
			}
		}
		return val;
	}

	function isPrimeNumber(n, primes) {
		if (n < 2) return false;
		const f = factorize(n, primes);
		if (f.size !== 1) return false;
		for (const exp of f.values()) {
			return exp === 1;
		}
		return false;
	}

	function getDivisors(n) {
		const small = [];
		const large = [];
		for (let d = 1; d * d <= n; d++) {
			if (n % d === 0) {
				small.push(d);
				if (d * d !== n) large.push(n / d);
			}
		}
		return small.concat(large.reverse());
	}

	function gcd(a, b) {
		let x = Math.abs(a);
		let y = Math.abs(b);
		while (y !== 0) {
			const t = y;
			y = x % y;
			x = t;
		}
		return x;
	}

	function lcm(a, b) {
		if (a === 0 || b === 0) return 0;
		return Math.abs((a / gcd(a, b)) * b);
	}

	function omegaBig(vec) {
		let sum = 0;
		for (let i = 0; i < vec.length; i++) sum += vec[i];
		return sum;
	}

	function omegaSmall(vec) {
		let count = 0;
		for (let i = 0; i < vec.length; i++) {
			if (vec[i] > 0) count++;
		}
		return count;
	}

	const SUPERSCRIPTS = {
		'0': '⁰',
		'1': '¹',
		'2': '²',
		'3': '³',
		'4': '⁴',
		'5': '⁵',
		'6': '⁶',
		'7': '⁷',
		'8': '⁸',
		'9': '⁹',
	};

	function toSuperscript(num) {
		return String(num)
			.split('')
			.map((ch) => SUPERSCRIPTS[ch] || ch)
			.join('');
	}

	function formatFactorization(n, primes) {
		if (n === 1) return '1 (empty product)';
		const factors = factorize(n, primes);
		const parts = [];
		for (const [p, e] of factors.entries()) {
			parts.push(e === 1 ? `${p}` : `${p}${toSuperscript(e)}`);
		}
		return parts.join(' · ');
	}

	function formatVectorTuple(vec, maxShown) {
		let lastNonZero = -1;
		for (let i = vec.length - 1; i >= 0; i--) {
			if (vec[i] > 0) {
				lastNonZero = i;
				break;
			}
		}
		const count = Math.max(4, Math.min(vec.length, Math.max(lastNonZero + 1, maxShown || 5)));
		const slice = vec.slice(0, count);
		const suffix = count < vec.length ? ', …' : '';
		return `(${slice.join(', ')}${suffix})`;
	}

	// Compute 2D basis vectors for primes using chosen projection mode:
	// 'fan'  - clean fan in first/upper quadrants, length scaled by log(p)
	// 'unit' - clean fan with uniform unit lengths (pure lattice geometry)
	// 'radial' - full 360 golden-angle spokes
	function computeBasis2D(primes, mode, spreadDeg) {
		const count = primes.length;
		const basis = [];
		const spread = ((spreadDeg || 156) * Math.PI) / 180;
		const startAngle = -Math.PI / 2 - spread / 2;

		for (let i = 0; i < count; i++) {
			const p = primes[i];
			let angle;
			let length;

			if (mode === 'radial') {
				// Golden angle around the circle for minimal overlap
				angle = -Math.PI / 2 + i * 2.399963229728653;
				length = 56 + 22 * Math.log2(p);
			} else {
				// Ordered fan: give small primes (2,3,5,7) generous angular separation
				// since they carry the vast majority of composite lattice structure
				const t = count === 1 ? 0.5 : i / Math.max(1, count - 1);
				const eased = Math.pow(t, 0.56);
				angle = startAngle + eased * spread;
				if (mode === 'unit') {
					length = 84;
				} else {
					// Logarithmic magnitude: |b_p| ~ log2(p) so radius correlates with log(n)
					length = 56 + 26 * Math.log2(p);
				}
			}

			basis.push({
				prime: p,
				index: i,
				x: Math.cos(angle) * length,
				y: Math.sin(angle) * length,
				angle,
				length,
				color: primeColor(i),
			});
		}

		return basis;
	}

	// Project an integer's prime vector into 2D coordinates
	function projectInteger(vec, basis) {
		let x = 0;
		let y = 0;
		for (let i = 0; i < vec.length; i++) {
			const e = vec[i];
			if (e > 0 && basis[i]) {
				x += e * basis[i].x;
				y += e * basis[i].y;
			}
		}
		return { x, y };
	}

	// Build tip-to-tail path segments from 1 to n in prime order
	function buildVectorPath(vec, basis) {
		const segments = [];
		let cx = 0;
		let cy = 0;
		let runningVal = 1;

		for (let i = 0; i < vec.length; i++) {
			const e = vec[i];
			if (e <= 0 || !basis[i]) continue;
			const b = basis[i];
			for (let step = 0; step < e; step++) {
				const nx = cx + b.x;
				const ny = cy + b.y;
				const nextVal = runningVal * b.prime;
				segments.push({
					fromVal: runningVal,
					toVal: nextVal,
					prime: b.prime,
					primeIndex: i,
					color: b.color,
					x1: cx,
					y1: cy,
					x2: nx,
					y2: ny,
				});
				cx = nx;
				cy = ny;
				runningVal = nextVal;
			}
		}

		return segments;
	}

	// Build complete dataset for integers 1..limit
	function buildNumberDataset(limit, basisMode, spreadDeg) {
		const primes = derivePrimesUpTo(limit);
		const primeSet = new Set(primes);
		const basis = computeBasis2D(primes, basisMode, spreadDeg);
		const nodes = [];
		const nodeMap = new Map();

		// Track highly composite numbers (strictly more divisors than all smaller n)
		let maxDivCount = 0;

		for (let n = 1; n <= limit; n++) {
			const vec = primeVector(n, primes);
			const pos = projectInteger(vec, basis);
			const divs = getDivisors(n);
			const isHC = divs.length > maxDivCount;
			if (isHC) maxDivCount = divs.length;

			const node = {
				n,
				vec,
				x: pos.x,
				y: pos.y,
				isUnit: n === 1,
				isPrime: primeSet.has(n),
				isComposite: n > 1 && !primeSet.has(n),
				isHighlyComposite: isHC && n > 1,
				divisors: divs,
				omegaBig: omegaBig(vec),
				omegaSmall: omegaSmall(vec),
				factorization: formatFactorization(n, primes),
			};
			nodes.push(node);
			nodeMap.set(n, node);
		}

		// Directed edges u -> u * p for every prime p where u * p <= limit
		const edges = [];
		for (let u = 1; u <= limit; u++) {
			const fromNode = nodeMap.get(u);
			for (let i = 0; i < primes.length; i++) {
				const p = primes[i];
				const v = u * p;
				if (v > limit) break;
				const toNode = nodeMap.get(v);
				edges.push({
					from: u,
					to: v,
					prime: p,
					primeIndex: i,
					color: basis[i].color,
					x1: fromNode.x,
					y1: fromNode.y,
					x2: toNode.x,
					y2: toNode.y,
				});
			}
		}

		return {
			limit,
			primes,
			primeSet,
			basis,
			nodes,
			nodeMap,
			edges,
		};
	}

	global.PrimeMath = {
		primeColor,
		multiplicativeClosure,
		nextPrime,
		derivePrimesUpTo,
		buildClosureHistory,
		factorize,
		primeVector,
		composeFromVector,
		isPrimeNumber,
		getDivisors,
		gcd,
		lcm,
		omegaBig,
		omegaSmall,
		toSuperscript,
		formatFactorization,
		formatVectorTuple,
		computeBasis2D,
		projectInteger,
		buildVectorPath,
		buildNumberDataset,
	};
})(window);
