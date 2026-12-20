type Vector = (p: bigint) => bigint;

// Assumes p is prime and n is positive.
function ruler(n: bigint, p: bigint): bigint {
	return n % p === 0n ? 1n + ruler(n / p, p) : 0n;
}

function V(n: bigint): Vector {
	if (n < 1n) throw new RangeError();

	return (p) => ruler(n, p);
}

function logger<A extends unknown[], R>(func: (...args: A) => R): (...args: A) => R {
	return (...args: A): R => {
		const result = func(...args);
		console.log(result);
		return result;
	};
}

const v = logger(V(360n));

v(2n); // 3
v(3n); // 2
v(5n); // 1
v(7n); // 0
v(11n); // 0
