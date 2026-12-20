function gcd(a: bigint, b: bigint) {
	while (b !== 0n) {
		[a, b] = [b, a % b];
	}
	return a;
}

function hit(n: bigint, a: bigint, b: bigint) {
	let product = 1n;

	for (let i = a; i <= b; i++) {
		product = (product * i) % n;
		if (product === 0n) return true;
	}

	return gcd(n, product) > 1n;
}

function leastPrime(n: bigint) {
	for (let a = 2n; a * a <= n; a *= 2n) {
		let lo = a;
		let hi = 2n * a - 1n;

		if (!hit(n, lo, hi)) continue;

		while (lo < hi) {
			const mid = (lo + hi) / 2n;

			if (hit(n, lo, mid)) hi = mid;
			else lo = mid + 1n;
		}

		return lo;
	}

	return n;
}

function vectorAt(x: bigint) {
	let n = x + 1n;
	const vector = new Map();

	while (n > 1n) {
		const p = leastPrime(n);
		let exponent = 0;

		while (n % p === 0n) {
			n /= p;
			exponent++;
		}

		vector.set(p, exponent);
	}

	return vector;
}

const x = vectorAt(359n);
console.log(x);
