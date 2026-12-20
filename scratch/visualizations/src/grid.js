// SVG Number Grid & Mini Prime Vector Glyph Renderer

(function (global) {
	'use strict';

	const PM = global.PrimeMath;

	function renderVectorGlyphSVG(node, basis, width, height) {
		const pad = 10;
		const segs = PM.buildVectorPath(node.vec, basis);

		if (segs.length === 0) {
			// n = 1 (zero vector)
			const cx = width / 2;
			const cy = height / 2;
			return `<svg class="num-card-glyph" viewBox="0 0 ${width} ${height}" xmlns="http://www.w3.org/2000/svg">
				<line x1="${cx - 12}" y1="${cy}" x2="${cx + 12}" y2="${cy}" stroke="rgba(148,163,184,0.2)"/>
				<line x1="${cx}" y1="${cy - 12}" x2="${cx}" y2="${cy + 12}" stroke="rgba(148,163,184,0.2)"/>
				<circle cx="${cx}" cy="${cy}" r="4.2" fill="#1e293b" stroke="#f8fafc" stroke-width="1.6"/>
				<text x="${cx + 10}" y="${cy + 3.5}" fill="#64748b" font-size="9.5" font-family="JetBrains Mono, monospace">origin</text>
			</svg>`;
		}

		// Compute bounding box of path
		let minX = 0;
		let maxX = 0;
		let minY = 0;
		let maxY = 0;
		for (const s of segs) {
			minX = Math.min(minX, s.x1, s.x2);
			maxX = Math.max(maxX, s.x1, s.x2);
			minY = Math.min(minY, s.y1, s.y2);
			maxY = Math.max(maxY, s.y1, s.y2);
		}
		const spanX = Math.max(24, maxX - minX);
		const spanY = Math.max(24, maxY - minY);
		const scale = Math.min((width - pad * 2) / spanX, (height - pad * 2) / spanY);
		const ox = width / 2 - ((minX + maxX) / 2) * scale;
		const oy = height / 2 - ((minY + maxY) / 2) * scale;

		const lines = segs
			.map((s) => {
				const x1 = (s.x1 * scale + ox).toFixed(1);
				const y1 = (s.y1 * scale + oy).toFixed(1);
				const x2 = (s.x2 * scale + ox).toFixed(1);
				const y2 = (s.y2 * scale + oy).toFixed(1);
				return `<line x1="${x1}" y1="${y1}" x2="${x2}" y2="${y2}" stroke="${s.color}" stroke-width="2.2" stroke-linecap="round"/>`;
			})
			.join('');

		// Intermediate step dots so repeated prime powers (e.g. 2^3) visibly show each vector step
		const joints = segs
			.slice(0, -1)
			.map((s) => {
				const x2 = (s.x2 * scale + ox).toFixed(1);
				const y2 = (s.y2 * scale + oy).toFixed(1);
				return `<circle cx="${x2}" cy="${y2}" r="2.2" fill="#0a0d13" stroke="${s.color}" stroke-width="1.4"/>`;
			})
			.join('');

		const end = segs[segs.length - 1];
		const ex = (end.x2 * scale + ox).toFixed(1);
		const ey = (end.y2 * scale + oy).toFixed(1);

		return `<svg class="num-card-glyph" viewBox="0 0 ${width} ${height}" xmlns="http://www.w3.org/2000/svg">
			${lines}
			${joints}
			<circle cx="${ox.toFixed(1)}" cy="${oy.toFixed(1)}" r="2.6" fill="#0a0d13" stroke="#94a3b8" stroke-width="1.3"/>
			<circle cx="${ex}" cy="${ey}" r="3.4" fill="${end.color}"/>
		</svg>`;
	}

	// Render detailed tip-to-tail SVG diagram for the right Inspector
	function renderInspectorVectorSVG(node, basis) {
		const w = 298;
		const h = 132;
		const pad = 18;
		const segs = PM.buildVectorPath(node.vec, basis);

		if (segs.length === 0) {
			return `<svg viewBox="0 0 ${w} ${h}" width="100%" height="100%" xmlns="http://www.w3.org/2000/svg">
				<line x1="${w / 2 - 20}" y1="${h / 2}" x2="${w / 2 + 20}" y2="${h / 2}" stroke="rgba(148,163,184,0.18)"/>
				<line x1="${w / 2}" y1="${h / 2 - 20}" x2="${w / 2}" y2="${h / 2 + 20}" stroke="rgba(148,163,184,0.18)"/>
				<circle cx="${w / 2}" cy="${h / 2}" r="6" fill="#1e293b" stroke="#f8fafc" stroke-width="2"/>
				<text x="${w / 2}" y="${h / 2 + 24}" text-anchor="middle" fill="#94a3b8" font-size="11" font-family="JetBrains Mono, monospace">Origin · Zero Vector (0, 0, …)</text>
			</svg>`;
		}

		let minX = 0;
		let maxX = 0;
		let minY = 0;
		let maxY = 0;
		for (const s of segs) {
			minX = Math.min(minX, s.x1, s.x2);
			maxX = Math.max(maxX, s.x1, s.x2);
			minY = Math.min(minY, s.y1, s.y2);
			maxY = Math.max(maxY, s.y1, s.y2);
		}
		const spanX = Math.max(30, maxX - minX);
		const spanY = Math.max(30, maxY - minY);
		const scale = Math.min((w - pad * 2) / spanX, (h - pad * 2) / spanY);
		const ox = w / 2 - ((minX + maxX) / 2) * scale;
		const oy = h / 2 - ((minY + maxY) / 2) * scale;

		const end = segs[segs.length - 1];
		const ex = end.x2 * scale + ox;
		const ey = end.y2 * scale + oy;

		// Dashed resultant vector from 1 to n if more than 1 step
		const resultant =
			segs.length > 1
				? `<line x1="${ox.toFixed(1)}" y1="${oy.toFixed(1)}" x2="${ex.toFixed(1)}" y2="${ey.toFixed(1)}" stroke="rgba(241,245,249,0.28)" stroke-width="1.3" stroke-dasharray="4 3"/>`
				: '';

		const arrows = segs
			.map((s) => {
				const x1 = s.x1 * scale + ox;
				const y1 = s.y1 * scale + oy;
				const x2 = s.x2 * scale + ox;
				const y2 = s.y2 * scale + oy;
				const angle = Math.atan2(y2 - y1, x2 - x1);
				const hs = 6.5;
				const p1x = (x2 - hs * Math.cos(angle - Math.PI / 6)).toFixed(1);
				const p1y = (y2 - hs * Math.sin(angle - Math.PI / 6)).toFixed(1);
				const p2x = (x2 - hs * Math.cos(angle + Math.PI / 6)).toFixed(1);
				const p2y = (y2 - hs * Math.sin(angle + Math.PI / 6)).toFixed(1);
				return `<line x1="${x1.toFixed(1)}" y1="${y1.toFixed(1)}" x2="${x2.toFixed(1)}" y2="${y2.toFixed(1)}" stroke="${s.color}" stroke-width="2.4" stroke-linecap="round"/>
				<polygon points="${x2.toFixed(1)},${y2.toFixed(1)} ${p1x},${p1y} ${p2x},${p2y}" fill="${s.color}"/>`;
			})
			.join('');

		return `<svg viewBox="0 0 ${w} ${h}" width="100%" height="100%" xmlns="http://www.w3.org/2000/svg">
			${resultant}
			${arrows}
			<circle cx="${ox.toFixed(1)}" cy="${oy.toFixed(1)}" r="4" fill="#0a0d13" stroke="#f8fafc" stroke-width="1.6"/>
			<circle cx="${ex.toFixed(1)}" cy="${ey.toFixed(1)}" r="4.5" fill="#38bdf8" stroke="#0a0d13" stroke-width="1.5"/>
		</svg>`;
	}

	function renderNumberGrid(container, dataset, selectedN, filter, onSelect) {
		const filtered = dataset.nodes.filter((node) => {
			if (filter === 'primes') return node.isPrime;
			if (filter === 'composites') return node.isComposite;
			if (filter === 'hc') return node.isHighlyComposite;
			if (filter === 'smooth5') {
				// 5-smooth numbers: only primes 2, 3, 5
				for (let i = 3; i < node.vec.length; i++) {
					if (node.vec[i] > 0) return false;
				}
				return true;
			}
			return true;
		});

		const maxExp = Math.max(
			3,
			...dataset.nodes.map((n) => Math.max(0, ...n.vec))
		);

		const html = filtered
			.map((node) => {
				let tagHtml = '';
				if (node.isUnit) tagHtml = `<span class="num-card-tag unit">unit</span>`;
				else if (node.isPrime) tagHtml = `<span class="num-card-tag prime">prime</span>`;
				else if (node.isHighlyComposite) tagHtml = `<span class="num-card-tag hc">d=${node.divisors.length}</span>`;

				// Mini exponent sparkline bars for first 8 primes (or non-zero primes)
				const bars = [];
				for (let i = 0; i < Math.min(10, dataset.primes.length); i++) {
					const e = node.vec[i] || 0;
					const pct = e > 0 ? Math.max(24, Math.round((e / maxExp) * 100)) : 12;
					const col = e > 0 ? PM.primeColor(i) : 'rgba(148,163,184,0.14)';
					bars.push(
						`<span class="exp-bar" style="height:${pct}%;background:${col}" title="p=${dataset.primes[i]}: exp ${e}"></span>`
					);
				}

				return `<div class="num-card ${node.n === selectedN ? 'selected' : ''}" data-n="${node.n}">
					<div class="num-card-head">
						<span class="num-card-val">${node.n}</span>
						${tagHtml}
					</div>
					${renderVectorGlyphSVG(node, dataset.basis, 128, 52)}
					<div class="num-card-factor">${node.factorization}</div>
					<div class="num-card-bars">${bars.join('')}</div>
				</div>`;
			})
			.join('');

		container.innerHTML = html;

		// Event delegation
		container.onclick = (e) => {
			const card = e.target.closest('.num-card');
			if (!card) return;
			const n = Number(card.dataset.n);
			if (onSelect) onSelect(n);
		};
	}

	global.PrimeGrid = {
		renderVectorGlyphSVG,
		renderInspectorVectorSVG,
		renderNumberGrid,
	};
})(window);
