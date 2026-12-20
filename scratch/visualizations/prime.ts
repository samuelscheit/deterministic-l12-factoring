function multiplicativeClosure(generators: number[], limit: number): Set<number> {
	const closure = new Set<number>([1]);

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

function nextPrime(primes: number[]): number {
	let limit = 2;

	while (true) {
		const closure = multiplicativeClosure(primes, limit);

		for (let n = 2; n <= limit; n++) {
			if (!closure.has(n)) {
				return n;
			}
		}

		limit *= 2;
	}
}

function derivePrimes(count: number): number[] {
	const primes: number[] = [];

	while (primes.length < count) {
		primes.push(nextPrime(primes));
	}

	return primes;
}

const limit = 100;

const primes = derivePrimes(20);

console.log(primes);
