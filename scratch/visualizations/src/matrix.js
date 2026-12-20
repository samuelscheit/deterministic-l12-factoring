// Prime Vector Matrix view:
// Rows = integers n, Columns = prime basis (2, 3, 5, 7, 11, ...)
// Displays each integer as aligned vector tuple: n ( e2, e3, e5, e7, e11, ... )

(function (global) {
	'use strict';

	const PM = global.PrimeMath;

	function hexToRgba(color, alpha) {
		if (color.startsWith('#') && color.length === 7) {
			const r = parseInt(color.slice(1, 3), 16);
			const g = parseInt(color.slice(3, 5), 16);
			const b = parseInt(color.slice(5, 7), 16);
			return `rgba(${r}, ${g}, ${b}, ${alpha})`;
		}
		if (color.startsWith('hsl(')) {
			return color.replace('hsl(', 'hsla(').replace(')', `, ${alpha})`);
		}
		return color;
	}

	function renderVectorMatrix(elements, dataset, opts) {
		const {
			selectedN,
			compareN,
			highlightPrime,
			filter,
			dimZeros,
			showCommas,
			onSelect,
			onCompare,
			onHighlightPrime,
		} = opts;

		const selectedNode = dataset.nodeMap.get(selectedN);
		const divisorSet = selectedNode ? new Set(selectedNode.divisors) : new Set();

		const rows = dataset.nodes.filter((node) => {
			if (filter === 'primes') return node.isPrime;
			if (filter === 'composites') return node.isComposite;
			if (filter === 'divisors') return divisorSet.has(node.n);
			return true;
		});

		const primes = dataset.primes;
		const maxExp = Math.max(3, ...rows.map((r) => Math.max(0, ...r.vec)));

		// Header row: sticky n corner + "(" spacer + prime columns + ")" spacer + factorization
		const headerCols = primes
			.map((p, idx) => {
				const col = PM.primeColor(idx);
				const isHl = highlightPrime === p;
				return `<th class="mx-prime-th ${isHl ? 'col-hl' : ''}" data-prime-col="${p}" style="--p-col:${col}" title="Click to highlight multiples of ${p}">
					<span class="mx-prime-pill">${p}</span>
				</th>`;
			})
			.join('');

		const bodyRows = rows
			.map((node) => {
				const isSel = node.n === selectedN;
				const isCmp = node.n === compareN;
				const isDiv = !isSel && divisorSet.has(node.n);
				const rowCls = [
					'mx-row',
					node.isPrime ? 'is-prime' : '',
					node.isUnit ? 'is-unit' : '',
					isSel ? 'is-selected' : '',
					isCmp ? 'is-compare' : '',
					isDiv ? 'is-divisor' : '',
				]
					.filter(Boolean)
					.join(' ');

				const cells = primes
					.map((p, idx) => {
						const e = node.vec[idx] || 0;
						const col = PM.primeColor(idx);
						const isHl = highlightPrime === p;
						const comma = showCommas && idx < primes.length - 1 ? '<span class="mx-comma">,</span>' : '';

						if (e > 0) {
							const intensity = 0.14 + Math.min(0.32, (e / maxExp) * 0.32);
							const bg = hexToRgba(col, intensity);
							const border = hexToRgba(col, 0.45);
							const powVal = Math.pow(p, e);
							return `<td class="mx-cell nonzero ${isHl ? 'col-hl' : ''}" title="${p}${PM.toSuperscript(e)} = ${powVal}">
								<span class="mx-val" style="color:${col};background:${bg};border-color:${border}">${e}</span>${comma}
							</td>`;
						}
						return `<td class="mx-cell zero ${dimZeros ? 'dim' : ''} ${isHl ? 'col-hl' : ''}">
							<span class="mx-val">0</span>${comma}
						</td>`;
					})
					.join('');

				return `<tr class="${rowCls}" data-n="${node.n}">
					<th class="mx-num-th">
						<span class="mx-num">${node.n}</span>
					</th>
					<td class="mx-paren mx-paren-open">(</td>
					${cells}
					<td class="mx-paren mx-paren-close">)</td>
					<td class="mx-factor">${node.factorization}</td>
				</tr>`;
			})
			.join('');

		// Optional pinned vector-addition footer row when compareN is active
		let footHtml = '';
		if (compareN && selectedNode && dataset.nodeMap.has(compareN)) {
			const nodeA = selectedNode;
			const nodeB = dataset.nodeMap.get(compareN);
			const prod = nodeA.n * nodeB.n;
			const sumCells = primes
				.map((p, idx) => {
					const e = (nodeA.vec[idx] || 0) + (nodeB.vec[idx] || 0);
					const col = PM.primeColor(idx);
					const comma = showCommas && idx < primes.length - 1 ? '<span class="mx-comma">,</span>' : '';
					if (e > 0) {
						return `<td class="mx-cell nonzero">
							<span class="mx-val" style="color:${col};background:${hexToRgba(col, 0.24)};border-color:${hexToRgba(col, 0.6)}">${e}</span>${comma}
						</td>`;
					}
					return `<td class="mx-cell zero ${dimZeros ? 'dim' : ''}"><span class="mx-val">0</span>${comma}</td>`;
				})
				.join('');

			footHtml = `<tfoot>
				<tr class="mx-sum-row">
					<th class="mx-num-th">
						<span class="mx-sum-label">${nodeA.n}×${nodeB.n}</span>
					</th>
					<td class="mx-paren mx-paren-open">(</td>
					${sumCells}
					<td class="mx-paren mx-paren-close">)</td>
					<td class="mx-factor mx-sum-val">= ${prod}</td>
				</tr>
			</tfoot>`;
		}

		elements.tableWrap.innerHTML = `<table class="mx-table">
			<thead>
				<tr>
					<th class="mx-corner">n</th>
					<th class="mx-paren-th"></th>
					${headerCols}
					<th class="mx-paren-th"></th>
					<th class="mx-factor-th">product</th>
				</tr>
			</thead>
			<tbody>${bodyRows}</tbody>
			${footHtml}
		</table>`;

		elements.countEl.textContent = `${rows.length} rows × ${primes.length} prime basis columns`;

		// Event delegation
		elements.tableWrap.onclick = (e) => {
			const th = e.target.closest('[data-prime-col]');
			if (th) {
				const p = Number(th.dataset.primeCol);
				if (onHighlightPrime) onHighlightPrime(highlightPrime === p ? null : p);
				return;
			}
			const tr = e.target.closest('tr[data-n]');
			if (!tr) return;
			const n = Number(tr.dataset.n);
			if (e.shiftKey && onCompare) {
				onCompare(n);
			} else if (onSelect) {
				onSelect(n);
			}
		};
	}

	global.PrimeMatrix = {
		renderVectorMatrix,
	};
})(window);
