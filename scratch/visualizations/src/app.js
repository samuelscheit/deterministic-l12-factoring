// Application controller: binds UI, Canvas, Grid, Inspector, and Closure playback

(function (global) {
	'use strict';

	const PM = global.PrimeMath;
	const PG = global.PrimeGrid;
	const PX = global.PrimeMatrix;
	const PR = global.PrimeRuler;

	const state = {
		limit: 60,
		basisMode: 'fan', // 'fan' | 'unit' | 'radial'
		viewMode: 'lattice', // 'lattice' | 'matrix' | 'ruler' | 'closure' | 'grid'
		gridFilter: 'all', // 'all' | 'primes' | 'composites' | 'hc' | 'smooth5'
		matrixFilter: 'all', // 'all' | 'primes' | 'composites' | 'divisors'
		matrixDimZeros: true,
		matrixShowCommas: true,
		rulerTracks: 6,
		rulerFgMode: 'gm', // 'gm' | 'lt2' | 'ec' | 'ga'
		rulerShowBaseP: true,
		rulerShowValues: true,
		rulerSubPrime: 2,
		rulerSubStep: 3,
		selectedN: 30,
		compareN: null,
		highlightPrime: null,
		closureStep: 2,
		isPlaying: false,
		playTimer: null,
		dataset: null,
		closureHistory: [],
	};

	const els = {};
	let canvasController = null;

	function cacheDom() {
		els.canvas = document.getElementById('lattice-canvas');
		els.modeBtns = document.querySelectorAll('[data-mode]');
		els.limitSlider = document.getElementById('limit-slider');
		els.limitValue = document.getElementById('limit-value');
		els.basisSelect = document.getElementById('basis-select');
		els.resetViewBtn = document.getElementById('reset-view-btn');
		els.basisDock = document.getElementById('basis-dock');
		els.hintPill = document.getElementById('hint-pill');

		// Closure bar
		els.closureBar = document.getElementById('closure-bar');
		els.closurePrev = document.getElementById('closure-prev');
		els.closurePlay = document.getElementById('closure-play');
		els.closureNext = document.getElementById('closure-next');
		els.closureTitle = document.getElementById('closure-title');
		els.closureSub = document.getElementById('closure-sub');

		// Matrix stage
		els.matrixStage = document.getElementById('matrix-stage');
		els.matrixTableWrap = document.getElementById('matrix-table-wrap');
		els.matrixCount = document.getElementById('matrix-count');
		els.matrixFilterPills = document.querySelectorAll('[data-matrix-filter]');
		els.matrixCommasToggle = document.getElementById('matrix-commas-toggle');
		els.matrixDimToggle = document.getElementById('matrix-dim-toggle');

		// Ruler stage
		els.rulerStage = document.getElementById('ruler-stage');
		els.rulerScrollWrap = document.getElementById('ruler-scroll-wrap');
		els.rulerSubDock = document.getElementById('ruler-sub-dock');
		els.rulerCount = document.getElementById('ruler-count');
		els.rulerFgSelect = document.getElementById('ruler-fg-select');
		els.rulerTrackPills = document.querySelectorAll('[data-ruler-tracks]');
		els.rulerBasePToggle = document.getElementById('ruler-basep-toggle');
		els.rulerValsToggle = document.getElementById('ruler-vals-toggle');

		// Grid stage
		els.gridStage = document.getElementById('grid-stage');
		els.numberGrid = document.getElementById('number-grid');
		els.gridCount = document.getElementById('grid-count');
		els.filterPills = document.querySelectorAll('[data-filter]');

		// Inspector
		els.heroNumber = document.getElementById('hero-number');
		els.heroBadge = document.getElementById('hero-badge');
		els.heroFactorization = document.getElementById('hero-factorization');
		els.heroTuple = document.getElementById('hero-tuple');
		els.metricDivisors = document.getElementById('metric-divisors');
		els.metricOmegaBig = document.getElementById('metric-omega-big');
		els.metricOmegaSmall = document.getElementById('metric-omega-small');
		els.vectorPreviewBox = document.getElementById('vector-preview-box');
		els.composerList = document.getElementById('composer-list');
		els.compareInput = document.getElementById('compare-input');
		els.compareClear = document.getElementById('compare-clear');
		els.algebraRows = document.getElementById('algebra-rows');
		els.divisorList = document.getElementById('divisor-list');
	}

	function rebuildDataset(shouldFit) {
		state.dataset = PM.buildNumberDataset(state.limit, state.basisMode, 156);
		state.closureHistory = PM.buildClosureHistory(state.limit);
		if (state.closureStep >= state.closureHistory.length) {
			state.closureStep = state.closureHistory.length - 1;
		}
		if (state.selectedN > state.limit) {
			state.selectedN = state.limit;
		}
		if (state.compareN && state.compareN > state.limit) {
			state.compareN = null;
			els.compareInput.value = '';
		}
		canvasController.setDataset(state.dataset, shouldFit);
		syncAll();
	}

	function syncAll() {
		// Sync canvas
		canvasController.setState({
			mode: state.viewMode === 'closure' ? 'closure' : 'lattice',
			closureStepData: state.closureHistory[state.closureStep] || null,
			selectedN: state.selectedN,
			compareN: state.compareN,
			highlightPrime: state.highlightPrime,
		});

		// Sync mode visibility
		const isCanvasMode = state.viewMode === 'lattice' || state.viewMode === 'closure';
		els.modeBtns.forEach((btn) => {
			btn.classList.toggle('active', btn.dataset.mode === state.viewMode);
		});
		els.matrixStage.classList.toggle('visible', state.viewMode === 'matrix');
		els.rulerStage.classList.toggle('visible', state.viewMode === 'ruler');
		els.gridStage.classList.toggle('visible', state.viewMode === 'grid');
		els.closureBar.classList.toggle('visible', state.viewMode === 'closure');
		els.hintPill.style.display = isCanvasMode ? 'inline-flex' : 'none';
		els.basisDock.style.display = isCanvasMode ? 'flex' : 'none';

		if (state.viewMode === 'closure') {
			els.hintPill.innerHTML =
				'Stepping <kbd>prime.ts</kbd> multiplicative closure · Each gap spawns a new prime basis vector';
		} else {
			els.hintPill.innerHTML =
				'Click node to inspect · <kbd>Shift</kbd>+Click to multiply <kbd>a × b</kbd> · Drag to pan · Scroll to zoom';
		}

		renderBasisDock();
		renderClosureBar();
		renderInspector();
		if (state.viewMode === 'matrix') {
			renderMatrix();
		}
		if (state.viewMode === 'ruler') {
			renderRuler();
		}
		if (state.viewMode === 'grid') {
			renderGrid();
		}
	}

	function renderBasisDock() {
		const primes = state.dataset.primes;
		const maxChips = 14;
		const shown = primes.slice(0, maxChips);
		const extra = primes.length - shown.length;

		let html = '<span class="basis-dock-label">Basis</span>';
		shown.forEach((p, idx) => {
			const col = PM.primeColor(idx);
			const active = state.highlightPrime === p ? 'active' : '';
			html += `<button class="basis-chip ${active}" data-prime="${p}" style="--chip-color:${col}">
				<span class="basis-dot"></span>e<sub>${p}</sub>
			</button>`;
		});
		if (extra > 0) {
			html += `<span class="control-label">+${extra} primes</span>`;
		}
		els.basisDock.innerHTML = html;
	}

	function renderClosureBar() {
		const stepData = state.closureHistory[state.closureStep];
		if (!stepData) return;

		if (stepData.discoveredPrime === null) {
			els.closureTitle.textContent = `Step 0/${state.closureHistory.length - 1} · Empty Basis ∅`;
			els.closureSub.textContent = `Closure: 1/${state.limit} · Smallest gap → p = ${stepData.nextGap}`;
		} else {
			const gapText = stepData.nextGap
				? `Next gap → p = ${stepData.nextGap}`
				: `Complete! All 1..${state.limit} spanned`;
			els.closureTitle.textContent = `Step ${stepData.step}/${state.closureHistory.length - 1} · Discovered Prime p = ${stepData.discoveredPrime}`;
			els.closureSub.textContent = `Spans ${stepData.closure.size}/${state.limit} (+${stepData.newlyAdded.size}) · ${gapText}`;
		}

		els.closurePrev.disabled = state.closureStep <= 0;
		els.closureNext.disabled = state.closureStep >= state.closureHistory.length - 1;
		els.closurePlay.textContent = state.isPlaying ? 'Pause' : 'Play';
	}

	function renderMatrix() {
		PX.renderVectorMatrix(
			{
				tableWrap: els.matrixTableWrap,
				countEl: els.matrixCount,
			},
			state.dataset,
			{
				selectedN: state.selectedN,
				compareN: state.compareN,
				highlightPrime: state.highlightPrime,
				filter: state.matrixFilter,
				dimZeros: state.matrixDimZeros,
				showCommas: state.matrixShowCommas,
				onSelect: (n) => {
					state.selectedN = n;
					syncAll();
				},
				onCompare: (n) => {
					state.compareN = state.compareN === n ? null : n;
					els.compareInput.value = state.compareN ? String(state.compareN) : '';
					syncAll();
				},
				onHighlightPrime: (p) => {
					state.highlightPrime = p;
					syncAll();
				},
			}
		);
	}

	function renderRuler() {
		PR.renderRulerWaves(
			{
				scrollWrap: els.rulerScrollWrap,
				subDock: els.rulerSubDock,
				countEl: els.rulerCount,
			},
			state.dataset,
			{
				selectedN: state.selectedN,
				compareN: state.compareN,
				trackLimit: state.rulerTracks,
				fgMode: state.rulerFgMode,
				showBaseP: state.rulerShowBaseP,
				showValues: state.rulerShowValues,
				subPrime: state.rulerSubPrime,
				subStep: state.rulerSubStep,
				onSelect: (n) => {
					state.selectedN = n;
					syncAll();
				},
				onCompare: (n) => {
					state.compareN = state.compareN === n ? null : n;
					els.compareInput.value = state.compareN ? String(state.compareN) : '';
					syncAll();
				},
				onSubPrime: (p) => {
					state.rulerSubPrime = p;
					state.rulerSubStep = p <= 3 ? 2 : 1;
					renderRuler();
				},
				onSubStep: (k) => {
					state.rulerSubStep = k;
					renderRuler();
				},
			}
		);
	}

	function renderGrid() {
		PG.renderNumberGrid(
			els.numberGrid,
			state.dataset,
			state.selectedN,
			state.gridFilter,
			(n) => {
				state.selectedN = n;
				syncAll();
			}
		);
		const count = els.numberGrid.children.length;
		els.gridCount.textContent = `${count} of ${state.limit} integers`;
	}

	function renderInspector() {
		const node = state.dataset.nodeMap.get(state.selectedN);
		if (!node) return;

		// Hero header
		els.heroNumber.textContent = String(node.n);
		if (node.isUnit) {
			els.heroBadge.textContent = 'Unit · Origin';
			els.heroBadge.className = 'hero-badge unit';
		} else if (node.isPrime) {
			els.heroBadge.textContent = 'Prime · Basis';
			els.heroBadge.className = 'hero-badge prime';
		} else {
			els.heroBadge.textContent = node.isHighlyComposite ? 'Highly Composite' : 'Composite';
			els.heroBadge.className = 'hero-badge composite';
		}

		els.heroFactorization.textContent = node.factorization;
		els.heroTuple.textContent = `v(${node.n}) = ${PM.formatVectorTuple(node.vec, 6)}`;

		els.metricDivisors.textContent = String(node.divisors.length);
		els.metricOmegaBig.textContent = String(node.omegaBig);
		els.metricOmegaSmall.textContent = String(node.omegaSmall);

		// Tip-to-tail SVG preview
		els.vectorPreviewBox.innerHTML = PG.renderInspectorVectorSVG(node, state.dataset.basis);

		// Interactive Prime Vector Composer: show first 6 primes plus any active higher primes
		const indices = [];
		const baseCount = Math.min(6, state.dataset.primes.length);
		for (let i = 0; i < baseCount; i++) indices.push(i);
		for (let i = baseCount; i < state.dataset.primes.length; i++) {
			if (node.vec[i] > 0) indices.push(i);
		}

		const maxBar = Math.max(4, ...node.vec);
		els.composerList.innerHTML = indices
			.map((idx) => {
				const p = state.dataset.primes[idx];
				const exp = node.vec[idx] || 0;
				const col = PM.primeColor(idx);
				const pct = Math.min(100, Math.round((exp / maxBar) * 100));
				const canInc = node.n * p <= 200;
				return `<div class="composer-row ${exp > 0 ? 'nonzero' : ''}">
					<div class="composer-prime" style="color:${col}">
						<span class="basis-dot" style="--chip-color:${col}"></span>e<sub>${p}</sub>
					</div>
					<div class="composer-bar-track">
						<div class="composer-bar-fill" style="width:${pct}%;background:${col}"></div>
					</div>
					<div class="stepper">
						<button data-compose-idx="${idx}" data-delta="-1" ${exp <= 0 ? 'disabled' : ''}>−</button>
						<span class="stepper-val">${exp}</span>
						<button data-compose-idx="${idx}" data-delta="1" ${!canInc ? 'disabled' : ''}>+</button>
					</div>
				</div>`;
			})
			.join('');

		// Vector Algebra (a x b, gcd, lcm)
		if (state.compareN) {
			const a = node.n;
			const b = state.compareN;
			const prod = a * b;
			const g = PM.gcd(a, b);
			const l = PM.lcm(a, b);
			els.algebraRows.innerHTML = `
				<div class="algebra-row">
					<span class="algebra-op">v(${a}) + v(${b})</span>
					<span class="algebra-res" data-jump="${prod <= 200 ? prod : ''}" style="color:#a78bfa">${a} × ${b} = ${prod}</span>
				</div>
				<div class="algebra-row">
					<span class="algebra-op">min(v(${a}), v(${b}))</span>
					<span class="algebra-res" data-jump="${g}" style="color:#34d399">gcd = ${g}</span>
				</div>
				<div class="algebra-row">
					<span class="algebra-op">max(v(${a}), v(${b}))</span>
					<span class="algebra-res" data-jump="${l <= 200 ? l : ''}" style="color:#fb7185">lcm = ${l}</span>
				</div>
			`;
		} else {
			els.algebraRows.innerHTML = `<div class="algebra-row">
				<span class="algebra-op">Shift+Click a node or type b</span>
				<span class="algebra-op">a × b</span>
			</div>`;
		}

		// Divisors
		els.divisorList.innerHTML = node.divisors
			.map((d) => {
				const isCur = d === node.n;
				const isP = state.dataset.primeSet.has(d);
				const cls = isCur ? 'current' : isP ? 'prime-div' : '';
				return `<button class="divisor-pill ${cls}" data-jump="${d}">${d}</button>`;
			})
			.join('');
	}

	function jumpToNumber(n) {
		if (!n || n < 1 || n > 200) return;
		if (n > state.limit) {
			state.limit = Math.min(200, Math.max(n, state.limit));
			els.limitSlider.value = String(state.limit);
			els.limitValue.textContent = String(state.limit);
			state.selectedN = n;
			rebuildDataset(true);
		} else {
			state.selectedN = n;
			syncAll();
		}
	}

	function stopPlayback() {
		state.isPlaying = false;
		if (state.playTimer) {
			clearInterval(state.playTimer);
			state.playTimer = null;
		}
	}

	function togglePlayback() {
		if (state.isPlaying) {
			stopPlayback();
			renderClosureBar();
			return;
		}
		if (state.closureStep >= state.closureHistory.length - 1) {
			state.closureStep = 0;
		}
		state.isPlaying = true;
		syncAll();
		state.playTimer = setInterval(() => {
			if (state.closureStep < state.closureHistory.length - 1) {
				state.closureStep++;
				syncAll();
			} else {
				stopPlayback();
				renderClosureBar();
			}
		}, 1250);
	}

	function bindEvents() {
		// View mode tabs
		els.modeBtns.forEach((btn) => {
			btn.addEventListener('click', () => {
				const nextMode = btn.dataset.mode;
				if (nextMode !== 'closure') stopPlayback();
				state.viewMode = nextMode;
				state.highlightPrime = null;
				syncAll();
				if (nextMode === 'lattice' || nextMode === 'closure') {
					canvasController._resize();
					canvasController.requestRender();
				}
			});
		});

		// Range slider
		els.limitSlider.addEventListener('input', (e) => {
			state.limit = Number(e.target.value);
			els.limitValue.textContent = String(state.limit);
			rebuildDataset(true);
		});

		// Basis geometry mode
		els.basisSelect.addEventListener('change', (e) => {
			state.basisMode = e.target.value;
			rebuildDataset(true);
		});

		// Reset camera
		els.resetViewBtn.addEventListener('click', () => {
			canvasController.fitToView();
		});

		// Basis dock hover / click
		els.basisDock.addEventListener('mouseover', (e) => {
			const chip = e.target.closest('.basis-chip');
			if (!chip) return;
			state.highlightPrime = Number(chip.dataset.prime);
			canvasController.setState({ highlightPrime: state.highlightPrime });
		});

		els.basisDock.addEventListener('mouseout', (e) => {
			const chip = e.target.closest('.basis-chip');
			if (!chip) return;
			state.highlightPrime = null;
			canvasController.setState({ highlightPrime: null });
		});

		els.basisDock.addEventListener('click', (e) => {
			const chip = e.target.closest('.basis-chip');
			if (!chip) return;
			jumpToNumber(Number(chip.dataset.prime));
		});

		// Closure playback controls
		els.closurePrev.addEventListener('click', () => {
			stopPlayback();
			if (state.closureStep > 0) {
				state.closureStep--;
				syncAll();
			}
		});

		els.closureNext.addEventListener('click', () => {
			stopPlayback();
			if (state.closureStep < state.closureHistory.length - 1) {
				state.closureStep++;
				syncAll();
			}
		});

		els.closurePlay.addEventListener('click', togglePlayback);

		// Matrix filters & toggles
		els.matrixFilterPills.forEach((pill) => {
			pill.addEventListener('click', () => {
				state.matrixFilter = pill.dataset.matrixFilter;
				els.matrixFilterPills.forEach((p) => p.classList.toggle('active', p === pill));
				renderMatrix();
			});
		});

		els.matrixCommasToggle.addEventListener('change', (e) => {
			state.matrixShowCommas = e.target.checked;
			renderMatrix();
		});

		els.matrixDimToggle.addEventListener('change', (e) => {
			state.matrixDimZeros = e.target.checked;
			renderMatrix();
		});

		// Ruler Waves filters & toggles
		els.rulerFgSelect.addEventListener('change', (e) => {
			state.rulerFgMode = e.target.value;
			if (state.rulerFgMode === 'ec' && state.rulerSubPrime === 2) {
				state.rulerSubPrime = 3;
				state.rulerSubStep = 2;
			}
			renderRuler();
		});

		els.rulerTrackPills.forEach((pill) => {
			pill.addEventListener('click', () => {
				state.rulerTracks = Number(pill.dataset.rulerTracks);
				els.rulerTrackPills.forEach((p) => p.classList.toggle('active', p === pill));
				renderRuler();
			});
		});

		els.rulerBasePToggle.addEventListener('change', (e) => {
			state.rulerShowBaseP = e.target.checked;
			renderRuler();
		});

		els.rulerValsToggle.addEventListener('change', (e) => {
			state.rulerShowValues = e.target.checked;
			renderRuler();
		});

		// Grid filters
		els.filterPills.forEach((pill) => {
			pill.addEventListener('click', () => {
				state.gridFilter = pill.dataset.filter;
				els.filterPills.forEach((p) => p.classList.toggle('active', p === pill));
				renderGrid();
			});
		});

		// Interactive vector composer (+/- exponents)
		els.composerList.addEventListener('click', (e) => {
			const btn = e.target.closest('[data-compose-idx]');
			if (!btn || btn.disabled) return;
			const idx = Number(btn.dataset.composeIdx);
			const delta = Number(btn.dataset.delta);
			const node = state.dataset.nodeMap.get(state.selectedN);
			if (!node) return;
			const nextVec = node.vec.slice();
			nextVec[idx] = Math.max(0, (nextVec[idx] || 0) + delta);
			const composed = PM.composeFromVector(nextVec, state.dataset.primes);
			jumpToNumber(composed);
		});

		// Compare input (a x b)
		els.compareInput.addEventListener('input', (e) => {
			const val = parseInt(e.target.value, 10);
			if (!val || val < 1) {
				state.compareN = null;
			} else {
				state.compareN = Math.min(state.limit, val);
			}
			syncAll();
		});

		els.compareClear.addEventListener('click', () => {
			state.compareN = null;
			els.compareInput.value = '';
			syncAll();
		});

		// Jump clicks in algebra & divisors
		document.getElementById('inspector').addEventListener('click', (e) => {
			const target = e.target.closest('[data-jump]');
			if (!target) return;
			const val = Number(target.dataset.jump);
			if (val >= 1 && val <= 200) jumpToNumber(val);
		});

		// Keyboard shortcuts
		window.addEventListener('keydown', (e) => {
			if (e.target.tagName === 'INPUT' || e.target.tagName === 'SELECT') return;
			if (state.viewMode === 'closure') {
				if (e.key === 'ArrowRight' && state.closureStep < state.closureHistory.length - 1) {
					stopPlayback();
					state.closureStep++;
					syncAll();
				} else if (e.key === 'ArrowLeft' && state.closureStep > 0) {
					stopPlayback();
					state.closureStep--;
					syncAll();
				} else if (e.key === ' ') {
					e.preventDefault();
					togglePlayback();
				}
			} else {
				if (e.key === 'ArrowRight' && state.selectedN < state.limit) {
					state.selectedN++;
					syncAll();
				} else if (e.key === 'ArrowLeft' && state.selectedN > 1) {
					state.selectedN--;
					syncAll();
				} else if (e.key === 'r' || e.key === 'R') {
					canvasController.fitToView();
				}
			}
		});
	}

	function init() {
		cacheDom();
		canvasController = new global.PrimeLatticeCanvas(els.canvas, {
			onSelect: (n) => {
				state.selectedN = n;
				syncAll();
			},
			onCompare: (n) => {
				state.compareN = state.compareN === n ? null : n;
				els.compareInput.value = state.compareN ? String(state.compareN) : '';
				syncAll();
			},
		});

		bindEvents();
		rebuildDataset(true);
	}

	document.addEventListener('DOMContentLoaded', init);
})(window);
