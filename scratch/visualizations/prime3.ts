type Vector = Map<bigint, number>;
type RulerEvent = { p: bigint; q: bigint };

function* exponentVectors(): Generator<[bigint, Vector]> {
	const pending = new Map<bigint, RulerEvent[]>();

	function schedule(n: bigint, event: RulerEvent) {
		const events = pending.get(n);

		if (events) events.push(event);
		else pending.set(n, [event]);
	}

	yield [1n, new Map()];

	for (let n = 2n; ; n++) {
		const events = pending.get(n) ?? [{ p: n, q: n }];
		pending.delete(n);

		const vector: Vector = new Map();

		for (const { p, q } of events) {
			vector.set(p, (vector.get(p) ?? 0) + 1);

			schedule(n + q, { p, q });

			if (n === q) {
				schedule(p * q, { p, q: p * q });
			}
		}

		yield [n, vector];
	}
}

for (const [n, vector] of exponentVectors()) {
	if (n > 12n) break;
	console.log(n, Object.fromEntries(vector));
}
