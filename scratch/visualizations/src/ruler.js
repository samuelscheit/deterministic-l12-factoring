// Ruler Waves view:
// Stacked fractal p-adic valuation tracks R_{p,h}(n) = h * v_p(n) across 1..N
// Supports formal-group height profiles (Gm, Lubin-Tate h=2, E: y^2=x^3+x, Ga h=inf)
// and interactive substitution morphism playback sigma_{p,h}(a) = [0, ..., 0, a + h]

(function (global) {
	'use strict';

	const PM = global.PrimeMath;

	// Determine formal group height & status for a prime p under chosen formal group
	function getFormalGroupInfo(fgMode, p) {
		if (fgMode === 'gm') {
			return { h: 1, tag: 'h=1', kind: 'ord' };
		}
		if (fgMode === 'lt2') {
			return { h: 2, tag: 'h=2', kind: 'ss' };
		}
		if (fgMode === 'ga') {
			return { h: Infinity, tag: 'h=∞', kind: 'inf' };
		}
		// E: y^2 = x^3 + x (CM by Z[i], discriminant Delta = -2^6)
		if (p === 2) {
			return { h: null, tag: 'bad Δ', kind: 'bad' };
		}
		if (p % 4 === 1) {
			return { h: 1, tag: 'h=1 ord', kind: 'ord' };
		}
		return { h: 2, tag: 'h=2 ss', kind: 'ss' };
	}

	// Format n in base p, splitting into { prefix, zeros } where zeros are trailing 0 digits
	function formatBaseP(n, p) {
		if (p <= 36) {
			const str = n.toString(p).toUpperCase();
			let split = str.length;
			while (split > 0 && str[split - 1] === '0') split--;
			return {
				prefix: str.slice(0, split),
				zeros: str.slice(split),
			};
		}
		const digits = [];
		let rem = n;
		while (rem > 0) {
			digits.push(rem % p);
			rem = Math.floor(rem / p);
		}
		digits.reverse();
		let tz = 0;
		for (let i = digits.length - 1; i >= 0 && digits[i] === 0; i--) tz++;
		const preDigits = digits.slice(0, digits.length - tz);
		const zeroDigits = digits.slice(digits.length - tz);
		return {
			prefix: preDigits.map((d) => `[${d}]`).join(''),
			zeros: zeroDigits.map((d) => `[${d}]`).join(''),
		};
	}

	// Apply substitution sigma_{p,h}(a) = [0, ..., 0, a + h] k times starting from S_0 = [0]
	function computeSubstitutionStep(p, h, stepK) {
		let seq = [0];
		for (let s = 0; s < stepK; s++) {
			const next = [];
			for (let i = 0; i < seq.length; i++) {
				for (let z = 0; z < p - 1; z++) next.push(0);
				next.push(h === Infinity ? Infinity : seq[i] + h);
			}
			seq = next;
		}
		return seq;
	}

	function maxSubstitutionSteps(p) {
		// Keep length p^k <= 64 (at least 1 step) so the substitution strip remains readable
		let k = 1;
		while (Math.pow(p, k + 1) <= 64 && k < 5) k++;
		return k;
	}

	// Compute leading-term extraction summary for [n]_E(T) mod n
	function computeEllipticExtractionSummary(n, dataset, fgMode) {
		const node = dataset.nodeMap.get(n);
		if (!node || n === 1) return `n=1: unit (empty vector)`;

		if (fgMode === 'ec') {
			if (n % 2 === 0) {
				const g = PM.gcd(n, 64);
				return `[${n}]_E: bad reduction at p=2 · gcd(Δ, ${n}) = ${g}`;
			}
			let bestD = Infinity;
			let bestP = null;
			const parts = [];
			for (let i = 0; i < dataset.primes.length; i++) {
				if (node.vec[i] > 0) {
					const p = dataset.primes[i];
					const info = getFormalGroupInfo('ec', p);
					const deg = Math.pow(p, info.h);
					parts.push(`${p}${PM.toSuperscript(info.h)}=${deg}`);
					if (deg < bestD) {
						bestD = deg;
						bestP = p;
					}
				}
			}
			return `[${n}]_E mod ${n}: d = min(${parts.join(', ')}) = ${bestD} → p* = ${bestP}`;
		}

		if (fgMode === 'ga') {
			return `Ĝₐ (h=∞): [p](T) ≡ 0 mod p · all multiples of p collapse to ∞`;
		}

		const h = fgMode === 'lt2' ? 2 : 1;
		const scaled = node.vec.slice(0, Math.min(6, dataset.primes.length)).map((v) => v * h);
		const suffix = dataset.primes.length > 6 ? ', …' : '';
		return `Slice n=${n}: R_{p,${h}}(${n}) = (${scaled.join(', ')}${suffix})`;
	}

	function renderSubstitutionDock(dockEl, dataset, opts) {
		const { fgMode, subPrime, subStep, onSubPrime, onSubStep } = opts;
		const pIdx = Math.max(0, dataset.primes.indexOf(subPrime));
		const p = dataset.primes[pIdx] || 2;
		const col = PM.primeColor(pIdx);
		const fgInfo = getFormalGroupInfo(fgMode, p);
		const effectiveH = fgInfo.h === null ? 1 : fgInfo.h;

		const maxK = maxSubstitutionSteps(p);
		const k = Math.min(maxK, Math.max(0, subStep));
		const seq = computeSubstitutionStep(p, effectiveH, k);

		const zerosTxt = p <= 4 ? Array(p - 1).fill('0').join(', ') : `0,…,0 (${p - 1}×)`;
		const hTxt = effectiveH === Infinity ? '∞' : String(effectiveH);
		const ruleHtml = `σ<sub>${p},${hTxt}</sub>(a) = [${zerosTxt}, ${effectiveH === Infinity ? '∞' : `a + ${hTxt}`}]`;

		// Render sequence tokens grouped in p-blocks when k >= 1
		const tokensHtml = seq
			.map((val, idx) => {
				const isPeak = val === Infinity || val > 0;
				const label = val === Infinity ? '∞' : String(val);
				const blockBoundary = k >= 1 && idx > 0 && idx % p === 0 ? 'block-start' : '';
				const style = isPeak ? `color:${col};border-color:${col}66;background:${col}1f` : '';
				return `<span class="sub-cell ${isPeak ? 'peak' : ''} ${blockBoundary}" style="${style}" title="pos ${idx + 1}">${label}</span>`;
			})
			.join('');

		const badNote = fgInfo.kind === 'bad' ? ' <span class="rl-fg-tag bad">bad at p=2 · showing h=1</span>' : '';

		dockEl.innerHTML = `<div class="sub-dock-top">
			<div class="sub-rule-group">
				<span class="sub-dock-label">Substitution Fixed Point</span>
				<span class="sub-rule" style="color:${col}">${ruleHtml}</span>${badNote}
			</div>
			<div class="sub-controls">
				<span class="control-label">S<sub>${k}</sub> (len ${seq.length})</span>
				<button class="icon-btn" data-sub-delta="-1" ${k <= 0 ? 'disabled' : ''}>Prev</button>
				<button class="icon-btn primary" data-sub-delta="1" ${k >= maxK ? 'disabled' : ''}>Apply σ</button>
				<button class="icon-btn" data-sub-reset="1" ${k === 0 ? 'disabled' : ''}>S₀</button>
			</div>
		</div>
		<div class="sub-seq-strip">${tokensHtml}</div>`;

		dockEl.onclick = (e) => {
			const btn = e.target.closest('button');
			if (!btn || btn.disabled) return;
			if (btn.dataset.subReset && onSubStep) {
				onSubStep(0);
			} else if (btn.dataset.subDelta && onSubStep) {
				onSubStep(Math.min(maxK, Math.max(0, k + Number(btn.dataset.subDelta))));
			}
		};

		return { p, prefixLen: seq.length };
	}

	function renderRulerWaves(elements, dataset, opts) {
		const {
			selectedN,
			compareN,
			trackLimit, // 6 | 10 | 999
			fgMode, // 'gm' | 'lt2' | 'ec' | 'ga'
			showBaseP,
			showValues,
			subPrime,
			subStep,
			onSelect,
			onCompare,
			onSubPrime,
			onSubStep,
		} = opts;

		const N = dataset.limit;
		const primes = dataset.primes.slice(0, Math.min(trackLimit, dataset.primes.length));
		const cellW = N <= 60 ? 22 : N <= 120 ? 17 : 13;
		const trackW = N * cellW;
		const trackH = 58;
		const padTop = 11;
		const padBottom = 6;
		const barMaxH = trackH - padTop - padBottom;

		// Render substitution dock first so we know active focus prime + prefix length
		const activeSub = renderSubstitutionDock(elements.subDock, dataset, {
			fgMode,
			subPrime,
			subStep,
			onSubPrime,
			onSubStep,
		});

		// Header ruler axis (1..N)
		let axisTicks = '';
		for (let n = 1; n <= N; n++) {
			const cx = (n - 0.5) * cellW;
			const isSel = n === selectedN;
			const isCmp = n === compareN;
			const isP = dataset.primeSet.has(n);
			const showLabel = cellW >= 18 || n === 1 || n % 5 === 0 || isSel || isCmp;
			const cls = isSel ? 'rl-axis-sel' : isCmp ? 'rl-axis-cmp' : isP ? 'rl-axis-prime' : 'rl-axis-num';
			axisTicks += `<g class="rl-col-hit" data-n="${n}">
				<rect x="${(n - 1) * cellW}" y="0" width="${cellW}" height="32" fill="${
				isSel ? 'rgba(56,189,248,0.18)' : isCmp ? 'rgba(251,191,36,0.14)' : 'transparent'
			}"/>
				${
					showLabel
						? `<text x="${cx}" y="20" text-anchor="middle" class="${cls}">${n}</text>`
						: `<line x1="${cx}" y1="22" x2="${cx}" y2="28" stroke="rgba(148,163,184,0.22)"/>`
				}
			</g>`;
		}

		const headerRow = `<div class="rl-header-row">
			<div class="rl-track-meta rl-meta-head">
				<span>R<sub>p,h</sub>(n) track</span>
				${showBaseP ? `<span class="rl-base-head">n=${selectedN} in base p</span>` : ''}
			</div>
			<div class="rl-track-svg-wrap">
				<svg class="rl-axis-svg" width="${trackW}" height="32" viewBox="0 0 ${trackW} 32">
					${axisTicks}
				</svg>
			</div>
		</div>`;

		const selX = (selectedN - 0.5) * cellW;
		const cmpX = compareN ? (compareN - 0.5) * cellW : null;

		const trackRows = primes
			.map((p, idx) => {
				const col = PM.primeColor(idx);
				const fgInfo = getFormalGroupInfo(fgMode, p);
				const h = fgInfo.h;
				const isBad = fgInfo.kind === 'bad';
				const isInf = h === Infinity;
				const isSubFocus = p === activeSub.p;

				const maxVp = Math.max(2, Math.floor(Math.log(N) / Math.log(p)));
				const maxScale = isInf ? 1 : maxVp * (fgMode === 'ec' ? 2 : h || 1);

				const selNode = dataset.nodeMap.get(selectedN);
				const selVp = selNode ? selNode.vec[idx] || 0 : 0;
				const selR = isBad ? null : isInf ? (selVp > 0 ? Infinity : 0) : selVp * h;

				// Highlight S_k prefix on the focused substitution prime track
				const subPrefixRect =
					isSubFocus && activeSub.prefixLen > 0
						? `<rect x="0" y="0" width="${Math.min(trackW, activeSub.prefixLen * cellW)}" height="${trackH}" fill="${col}" fill-opacity="0.06"/>
						   <line x1="${Math.min(trackW, activeSub.prefixLen * cellW)}" y1="2" x2="${Math.min(trackW, activeSub.prefixLen * cellW)}" y2="${trackH - 2}" stroke="${col}" stroke-opacity="0.45" stroke-dasharray="2 2"/>`
						: '';

				// Horizontal guide lines
				let guides = '';
				if (!isInf && !isBad) {
					const stepUnit = h || 1;
					for (let level = stepUnit; level <= maxScale; level += stepUnit) {
						const y = (trackH - padBottom - (level / maxScale) * barMaxH).toFixed(1);
						guides += `<line x1="0" y1="${y}" x2="${trackW}" y2="${y}" stroke="rgba(148,163,184,0.08)" stroke-dasharray="2 3"/>`;
					}
				}

				// Bars for n = 1..N
				let bars = '';
				const bw = Math.max(4, Math.min(11, cellW - 6));
				for (let n = 1; n <= N; n++) {
					const node = dataset.nodeMap.get(n);
					const vp = node ? node.vec[idx] || 0 : 0;
					const cx = (n - 0.5) * cellW;
					const isSel = n === selectedN;
					const isCmp = n === compareN;

					if (vp > 0 && !isBad) {
						const val = isInf ? Infinity : vp * h;
						const frac = isInf ? 1 : val / maxScale;
						const barH = Math.max(6, frac * barMaxH);
						const y = trackH - padBottom - barH;
						const opacity = isSel || isCmp ? 1 : fgInfo.kind === 'ss' ? 0.92 : 0.78;
						const barFill = isInf ? `url(#ga-grad-${p})` : col;
						bars += `<rect x="${(cx - bw / 2).toFixed(1)}" y="${y.toFixed(1)}" width="${bw}" height="${barH.toFixed(1)}" rx="2" fill="${barFill}" fill-opacity="${opacity}"/>`;
						if (showValues && cellW >= 15) {
							const txt = isInf ? '∞' : String(val);
							bars += `<text x="${cx.toFixed(1)}" y="${Math.max(9, y - 2).toFixed(1)}" text-anchor="middle" fill="${col}" font-size="9" font-family="JetBrains Mono, monospace" font-weight="600">${txt}</text>`;
						}
					} else if (vp > 0 && isBad) {
						// Bad reduction: muted hatched tick
						bars += `<rect x="${(cx - bw / 2).toFixed(1)}" y="${trackH - padBottom - 8}" width="${bw}" height="8" rx="1.5" fill="rgba(251,113,133,0.28)" stroke="rgba(251,113,133,0.6)" stroke-width="0.8"/>`;
					} else {
						bars += `<rect x="${(cx - 1).toFixed(1)}" y="${trackH - padBottom - 2}" width="2" height="2" fill="rgba(148,163,184,0.22)"/>`;
					}
				}

				const selCursor = `<rect x="${(selectedN - 1) * cellW}" y="0" width="${cellW}" height="${trackH}" fill="rgba(56,189,248,0.1)"/>
					<line x1="${selX}" y1="0" x2="${selX}" y2="${trackH}" stroke="rgba(56,189,248,0.65)" stroke-width="1.2" stroke-dasharray="3 2"/>`;
				const cmpCursor =
					cmpX !== null
						? `<rect x="${(compareN - 1) * cellW}" y="0" width="${cellW}" height="${trackH}" fill="rgba(251,191,36,0.08)"/>
						   <line x1="${cmpX}" y1="0" x2="${cmpX}" y2="${trackH}" stroke="rgba(251,191,36,0.65)" stroke-width="1.2" stroke-dasharray="3 2"/>`
						: '';

				let baseHtml = '';
				if (showBaseP) {
					const bp = formatBaseP(selectedN, p);
					baseHtml = `<div class="rl-base-rep" title="${selectedN} in base ${p}: ${selVp} trailing zero(s)">
						<span class="rl-base-pre">${bp.prefix}</span><span class="rl-base-zeros" style="color:${col}">${bp.zeros}</span><sub>${p}</sub>
					</div>`;
				}

				const valText = isBad ? 'bad' : selR === Infinity ? 'R=∞' : `R=${selR}`;
				const valNonzero = !isBad && (selR === Infinity || selR > 0);

				return `<div class="rl-track-row ${valNonzero ? 'has-val' : ''} ${isSubFocus ? 'sub-focus' : ''}">
					<div class="rl-track-meta">
						<div class="rl-meta-left">
							<button class="mx-prime-pill rl-prime-btn ${isSubFocus ? 'active' : ''}" data-focus-prime="${p}" style="--p-col:${col}" title="Inspect substitution σ_${p}">p=${p}</button>
							<span class="rl-fg-tag ${fgInfo.kind}">${fgInfo.tag}</span>
							<span class="rl-val-badge ${valNonzero ? 'nonzero' : ''}" style="--p-col:${col}">${valText}</span>
						</div>
						${baseHtml}
					</div>
					<div class="rl-track-svg-wrap">
						<svg class="rl-track-svg" width="${trackW}" height="${trackH}" viewBox="0 0 ${trackW} ${trackH}" data-cell-w="${cellW}">
							<defs>
								<linearGradient id="ga-grad-${p}" x1="0" y1="1" x2="0" y2="0">
									<stop offset="0%" stop-color="${col}" stop-opacity="0.35"/>
									<stop offset="100%" stop-color="${col}" stop-opacity="1"/>
								</linearGradient>
							</defs>
							${subPrefixRect}
							${selCursor}
							${cmpCursor}
							${guides}
							<line x1="0" y1="${trackH - padBottom}" x2="${trackW}" y2="${trackH - padBottom}" stroke="rgba(148,163,184,0.16)"/>
							${bars}
						</svg>
					</div>
				</div>`;
			})
			.join('');

		elements.countEl.textContent = computeEllipticExtractionSummary(selectedN, dataset, fgMode);

		elements.scrollWrap.innerHTML = `<div class="rl-board">
			${headerRow}
			${trackRows}
		</div>`;

		elements.scrollWrap.onclick = (e) => {
			const primeBtn = e.target.closest('[data-focus-prime]');
			if (primeBtn) {
				if (onSubPrime) onSubPrime(Number(primeBtn.dataset.focusPrime));
				return;
			}
			const hitCol = e.target.closest('[data-n]');
			if (hitCol) {
				const n = Number(hitCol.dataset.n);
				if (e.shiftKey && onCompare) onCompare(n);
				else if (onSelect) onSelect(n);
				return;
			}
			const svg = e.target.closest('.rl-track-svg');
			if (svg) {
				const rect = svg.getBoundingClientRect();
				const x = e.clientX - rect.left;
				const cw = Number(svg.dataset.cellW) || cellW;
				const n = Math.min(N, Math.max(1, Math.floor(x / cw) + 1));
				if (e.shiftKey && onCompare) onCompare(n);
				else if (onSelect) onSelect(n);
			}
		};
	}

	global.PrimeRuler = {
		renderRulerWaves,
		formatBaseP,
		getFormalGroupInfo,
		computeSubstitutionStep,
	};
})(window);
