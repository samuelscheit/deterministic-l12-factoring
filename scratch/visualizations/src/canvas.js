// Interactive HiDPI 2D Canvas renderer for Prime Vector Lattice & Closure Step modes

(function (global) {
	'use strict';

	const PM = global.PrimeMath;

	class PrimeLatticeCanvas {
		constructor(canvas, callbacks) {
			this.canvas = canvas;
			this.ctx = canvas.getContext('2d');
			this.callbacks = callbacks || {};

			this.dataset = null;
			this.mode = 'lattice'; // 'lattice' | 'closure'
			this.closureStepData = null;

			this.selectedN = 12;
			this.compareN = null; // optional second number b for a*b parallelogram
			this.hoveredN = null;
			this.highlightPrime = null;

			// Camera transform: screen = world * zoom + offset
			this.zoom = 1;
			this.offsetX = 0;
			this.offsetY = 0;

			// Smooth position interpolation map: n -> { x, y }
			this.animatedPos = new Map();
			this.animFrame = null;

			// Pointer drag state
			this.isDragging = false;
			this.dragMoved = false;
			this.dragStartX = 0;
			this.dragStartY = 0;
			this.dragOriginOffsetX = 0;
			this.dragOriginOffsetY = 0;

			this._bindEvents();
			this._resize();
		}

		_bindEvents() {
			this._onResize = () => {
				this._resize();
				this.requestRender();
			};
			window.addEventListener('resize', this._onResize);

			this.canvas.addEventListener('pointerdown', (e) => {
				this.isDragging = true;
				this.dragMoved = false;
				this.dragStartX = e.clientX;
				this.dragStartY = e.clientY;
				this.dragOriginOffsetX = this.offsetX;
				this.dragOriginOffsetY = this.offsetY;
				this.canvas.setPointerCapture(e.pointerId);
			});

			this.canvas.addEventListener('pointermove', (e) => {
				const rect = this.canvas.getBoundingClientRect();
				const sx = e.clientX - rect.left;
				const sy = e.clientY - rect.top;

				if (this.isDragging) {
					const dx = e.clientX - this.dragStartX;
					const dy = e.clientY - this.dragStartY;
					if (Math.hypot(dx, dy) > 4) this.dragMoved = true;
					this.offsetX = this.dragOriginOffsetX + dx;
					this.offsetY = this.dragOriginOffsetY + dy;
					this.requestRender();
					return;
				}

				const hit = this._hitTest(sx, sy);
				if (hit !== this.hoveredN) {
					this.hoveredN = hit;
					this.canvas.classList.toggle('pointer', hit !== null);
					if (this.callbacks.onHover) this.callbacks.onHover(hit);
					this.requestRender();
				}
			});

			this.canvas.addEventListener('pointerup', (e) => {
				if (!this.isDragging) return;
				this.isDragging = false;
				try {
					this.canvas.releasePointerCapture(e.pointerId);
				} catch (_) {}

				if (!this.dragMoved) {
					const rect = this.canvas.getBoundingClientRect();
					const sx = e.clientX - rect.left;
					const sy = e.clientY - rect.top;
					const hit = this._hitTest(sx, sy);
					if (hit !== null) {
						if (e.shiftKey && this.callbacks.onCompare) {
							this.callbacks.onCompare(hit);
						} else if (this.callbacks.onSelect) {
							this.callbacks.onSelect(hit);
						}
					}
				}
			});

			this.canvas.addEventListener('pointerleave', () => {
				if (!this.isDragging && this.hoveredN !== null) {
					this.hoveredN = null;
					this.canvas.classList.remove('pointer');
					if (this.callbacks.onHover) this.callbacks.onHover(null);
					this.requestRender();
				}
			});

			this.canvas.addEventListener(
				'wheel',
				(e) => {
					e.preventDefault();
					const rect = this.canvas.getBoundingClientRect();
					const sx = e.clientX - rect.left;
					const sy = e.clientY - rect.top;
					const factor = Math.exp(-e.deltaY * 0.0014);
					const nextZoom = Math.min(4.5, Math.max(0.28, this.zoom * factor));
					const wx = (sx - this.offsetX) / this.zoom;
					const wy = (sy - this.offsetY) / this.zoom;
					this.zoom = nextZoom;
					this.offsetX = sx - wx * this.zoom;
					this.offsetY = sy - wy * this.zoom;
					this.requestRender();
				},
				{ passive: false }
			);
		}

		_resize() {
			const rect = this.canvas.parentElement.getBoundingClientRect();
			const dpr = window.devicePixelRatio || 1;
			this.width = Math.max(100, rect.width);
			this.height = Math.max(100, rect.height);
			this.canvas.width = Math.round(this.width * dpr);
			this.canvas.height = Math.round(this.height * dpr);
			this.ctx.setTransform(dpr, 0, 0, dpr, 0, 0);
		}

		setDataset(dataset, shouldFit) {
			this.dataset = dataset;
			// Initialize any new nodes at their target positions (or origin if animated)
			for (const node of dataset.nodes) {
				if (!this.animatedPos.has(node.n)) {
					this.animatedPos.set(node.n, { x: node.x, y: node.y });
				}
			}
			if (shouldFit) {
				this.fitToView();
			}
			this._startAnimation();
		}

		setState(partial) {
			if (partial.mode !== undefined) this.mode = partial.mode;
			if (partial.closureStepData !== undefined) this.closureStepData = partial.closureStepData;
			if (partial.selectedN !== undefined) this.selectedN = partial.selectedN;
			if (partial.compareN !== undefined) this.compareN = partial.compareN;
			if (partial.highlightPrime !== undefined) this.highlightPrime = partial.highlightPrime;
			this.requestRender();
		}

		fitToView() {
			if (!this.dataset || this.dataset.nodes.length === 0) return;
			this._resize();
			let minX = Infinity;
			let maxX = -Infinity;
			let minY = Infinity;
			let maxY = -Infinity;
			for (const node of this.dataset.nodes) {
				if (node.x < minX) minX = node.x;
				if (node.x > maxX) maxX = node.x;
				if (node.y < minY) minY = node.y;
				if (node.y > maxY) maxY = node.y;
			}
			const spanX = Math.max(120, maxX - minX);
			const spanY = Math.max(120, maxY - minY);
			const padLeft = 56;
			const padRight = 56;
			const padTop = 70;
			const padBottom = 104;
			const availW = Math.max(120, this.width - padLeft - padRight);
			const availH = Math.max(120, this.height - padTop - padBottom);

			this.zoom = Math.min(1.65, Math.min(availW / spanX, availH / spanY));
			const midX = (minX + maxX) / 2;
			const midY = (minY + maxY) / 2;
			this.offsetX = padLeft + availW / 2 - midX * this.zoom;
			this.offsetY = padTop + availH / 2 - midY * this.zoom;
			this.requestRender();
		}

		worldToScreen(wx, wy) {
			return {
				x: wx * this.zoom + this.offsetX,
				y: wy * this.zoom + this.offsetY,
			};
		}

		_getPos(n) {
			const p = this.animatedPos.get(n);
			if (p) return p;
			const node = this.dataset && this.dataset.nodeMap.get(n);
			return node ? { x: node.x, y: node.y } : { x: 0, y: 0 };
		}

		_hitTest(sx, sy) {
			if (!this.dataset) return null;
			let bestN = null;
			let bestDist = 18;
			for (let i = this.dataset.nodes.length - 1; i >= 0; i--) {
				const node = this.dataset.nodes[i];
				const p = this._getPos(node.n);
				const sp = this.worldToScreen(p.x, p.y);
				const d = Math.hypot(sp.x - sx, sp.y - sy);
				const r = this._nodeRadius(node) + 6;
				if (d <= Math.max(bestDist, r)) {
					bestDist = d;
					bestN = node.n;
				}
			}
			return bestN;
		}

		_nodeRadius(node) {
			if (node.isUnit) return 11;
			if (node.isPrime) return 10.5;
			return Math.min(13, 8.2 + Math.sqrt(node.divisors.length) * 0.9);
		}

		_startAnimation() {
			if (this.animFrame) cancelAnimationFrame(this.animFrame);
			const tick = () => {
				if (!this.dataset) return;
				let moving = false;
				for (const node of this.dataset.nodes) {
					const cur = this.animatedPos.get(node.n) || { x: node.x, y: node.y };
					const dx = node.x - cur.x;
					const dy = node.y - cur.y;
					if (Math.abs(dx) > 0.25 || Math.abs(dy) > 0.25) {
						cur.x += dx * 0.22;
						cur.y += dy * 0.22;
						moving = true;
					} else {
						cur.x = node.x;
						cur.y = node.y;
					}
					this.animatedPos.set(node.n, cur);
				}
				this.render();
				if (moving) {
					this.animFrame = requestAnimationFrame(tick);
				} else {
					this.animFrame = null;
				}
			};
			this.animFrame = requestAnimationFrame(tick);
		}

		requestRender() {
			if (this.animFrame) return;
			this.render();
		}

		_drawArrow(ctx, x1, y1, x2, y2, color, width, alpha, headSize, dashed) {
			const dx = x2 - x1;
			const dy = y2 - y1;
			const len = Math.hypot(dx, dy);
			if (len < 1) return;

			const ux = dx / len;
			const uy = dy / len;
			// Pull back arrow tip slightly so it meets node border cleanly
			const trimEnd = Math.min(len * 0.35, 13);
			const trimStart = Math.min(len * 0.25, 11);
			const sx = x1 + ux * trimStart;
			const sy = y1 + uy * trimStart;
			const ex = x2 - ux * trimEnd;
			const ey = y2 - uy * trimEnd;

			ctx.save();
			ctx.globalAlpha = alpha;
			ctx.strokeStyle = color;
			ctx.fillStyle = color;
			ctx.lineWidth = width;
			ctx.lineCap = 'round';
			if (dashed) ctx.setLineDash([5, 4]);

			ctx.beginPath();
			ctx.moveTo(sx, sy);
			ctx.lineTo(ex, ey);
			ctx.stroke();

			if (headSize > 0) {
				ctx.setLineDash([]);
				const angle = Math.atan2(dy, dx);
				ctx.beginPath();
				ctx.moveTo(ex, ey);
				ctx.lineTo(
					ex - headSize * Math.cos(angle - Math.PI / 6),
					ey - headSize * Math.sin(angle - Math.PI / 6)
				);
				ctx.lineTo(
					ex - headSize * Math.cos(angle + Math.PI / 6),
					ey - headSize * Math.sin(angle + Math.PI / 6)
				);
				ctx.closePath();
				ctx.fill();
			}
			ctx.restore();
		}

		render() {
			const ctx = this.ctx;
			if (!this.dataset) return;

			ctx.clearRect(0, 0, this.width, this.height);

			const focusN = this.hoveredN || this.selectedN;
			const focusNode = this.dataset.nodeMap.get(focusN);
			const divisorSet = focusNode ? new Set(focusNode.divisors) : new Set();

			const isClosure = this.mode === 'closure' && this.closureStepData;
			const closureSet = isClosure ? this.closureStepData.closure : null;
			const newlyAddedSet = isClosure ? this.closureStepData.newlyAdded : null;
			const discoveredPrime = isClosure ? this.closureStepData.discoveredPrime : null;
			const nextGap = isClosure ? this.closureStepData.nextGap : null;

			// 1. Subtle polar reference rings around origin (1)
			const origin = this.worldToScreen(0, 0);
			ctx.save();
			ctx.strokeStyle = 'rgba(148, 163, 184, 0.055)';
			ctx.lineWidth = 1;
			for (let r = 80; r <= 560; r += 80) {
				ctx.beginPath();
				ctx.arc(origin.x, origin.y, r * this.zoom, 0, Math.PI * 2);
				ctx.stroke();
			}
			// Subtle crosshair at origin
			ctx.beginPath();
			ctx.moveTo(origin.x - 18, origin.y);
			ctx.lineTo(origin.x + 18, origin.y);
			ctx.moveTo(origin.x, origin.y - 18);
			ctx.lineTo(origin.x, origin.y + 18);
			ctx.stroke();
			ctx.restore();

			// 2. Lattice edges (u -> u * p)
			for (const edge of this.dataset.edges) {
				const p1 = this._getPos(edge.from);
				const p2 = this._getPos(edge.to);
				const s1 = this.worldToScreen(p1.x, p1.y);
				const s2 = this.worldToScreen(p2.x, p2.y);

				let alpha = 0.14;
				let width = 1;

				if (isClosure) {
					const inClosure = closureSet.has(edge.from) && closureSet.has(edge.to);
					if (!inClosure) {
						alpha = 0.03;
					} else if (edge.prime === discoveredPrime) {
						alpha = 0.72;
						width = 2;
					} else {
						alpha = 0.24;
						width = 1.1;
					}
				} else if (this.highlightPrime !== null) {
					if (edge.prime === this.highlightPrime) {
						alpha = 0.82;
						width = 2.1;
					} else {
						alpha = 0.04;
					}
				} else {
					const inDivisorBox = divisorSet.has(edge.from) && divisorSet.has(edge.to);
					if (inDivisorBox) {
						alpha = 0.42;
						width = 1.6;
					} else if (edge.from === 1) {
						// Basis vector from 1 -> prime
						alpha = 0.34;
						width = 1.4;
					} else {
						alpha = 0.085;
					}
				}

				if (alpha > 0.01) {
					ctx.save();
					ctx.globalAlpha = alpha;
					ctx.strokeStyle = edge.color;
					ctx.lineWidth = width;
					ctx.beginPath();
					ctx.moveTo(s1.x, s1.y);
					ctx.lineTo(s2.x, s2.y);
					ctx.stroke();
					ctx.restore();
				}
			}

			// 3. Canonical tip-to-tail vector path from 1 -> focusN (in lattice mode)
			if (!isClosure && focusNode && focusNode.n > 1 && this.highlightPrime === null) {
				const pathSegs = PM.buildVectorPath(focusNode.vec, this.dataset.basis);
				for (const seg of pathSegs) {
					const a = this._getPos(seg.fromVal);
					const b = this._getPos(seg.toVal);
					const sa = this.worldToScreen(a.x, a.y);
					const sb = this.worldToScreen(b.x, b.y);
					this._drawArrow(ctx, sa.x, sa.y, sb.x, sb.y, seg.color, 2.8, 0.96, 8, false);

					// Step label ×p on midpoint
					const mx = (sa.x + sb.x) / 2;
					const my = (sa.y + sb.y) / 2;
					ctx.save();
					ctx.font = '600 10.5px "JetBrains Mono", ui-monospace, monospace';
					const txt = `×${seg.prime}`;
					const tw = ctx.measureText(txt).width;
					ctx.fillStyle = 'rgba(10, 13, 19, 0.86)';
					ctx.beginPath();
					ctx.roundRect(mx - tw / 2 - 4, my - 8, tw + 8, 16, 4);
					ctx.fill();
					ctx.fillStyle = seg.color;
					ctx.textAlign = 'center';
					ctx.textBaseline = 'middle';
					ctx.fillText(txt, mx, my + 0.5);
					ctx.restore();
				}
			}

			// 4. Multiplication Parallelogram when compareN is active (v(a) + v(b) = v(a*b))
			if (!isClosure && this.compareN && this.selectedN) {
				const nodeA = this.dataset.nodeMap.get(this.selectedN);
				const nodeB = this.dataset.nodeMap.get(this.compareN);
				if (nodeA && nodeB) {
					const posO = this.worldToScreen(0, 0);
					const pa = this._getPos(nodeA.n);
					const pb = this._getPos(nodeB.n);
					const sa = this.worldToScreen(pa.x, pa.y);
					const sb = this.worldToScreen(pb.x, pb.y);
					const prod = nodeA.n * nodeB.n;
					const prodWorld = { x: pa.x + pb.x, y: pa.y + pb.y };
					const sp = this.worldToScreen(prodWorld.x, prodWorld.y);

					// Translucent parallelogram fill
					ctx.save();
					ctx.fillStyle = 'rgba(167, 139, 250, 0.08)';
					ctx.beginPath();
					ctx.moveTo(posO.x, posO.y);
					ctx.lineTo(sa.x, sa.y);
					ctx.lineTo(sp.x, sp.y);
					ctx.lineTo(sb.x, sb.y);
					ctx.closePath();
					ctx.fill();
					ctx.restore();

					// Vector O -> B and translated edges A -> A*B, B -> A*B
					this._drawArrow(ctx, posO.x, posO.y, sb.x, sb.y, '#fbbf24', 2.2, 0.9, 7, false);
					this._drawArrow(ctx, sa.x, sa.y, sp.x, sp.y, '#fbbf24', 1.8, 0.72, 6, true);
					this._drawArrow(ctx, sb.x, sb.y, sp.x, sp.y, '#38bdf8', 1.8, 0.72, 6, true);
					// Resultant diagonal O -> A*B
					this._drawArrow(ctx, posO.x, posO.y, sp.x, sp.y, '#a78bfa', 2.4, 0.92, 8, false);

					// If product is outside limit, draw a ghost node at sp
					if (!this.dataset.nodeMap.has(prod)) {
						ctx.save();
						ctx.fillStyle = 'rgba(167, 139, 250, 0.18)';
						ctx.strokeStyle = '#a78bfa';
						ctx.lineWidth = 1.6;
						ctx.setLineDash([3, 3]);
						ctx.beginPath();
						ctx.arc(sp.x, sp.y, 13, 0, Math.PI * 2);
						ctx.fill();
						ctx.stroke();
						ctx.setLineDash([]);
						ctx.font = '700 11px "JetBrains Mono", ui-monospace, monospace';
						ctx.fillStyle = '#e9d5ff';
						ctx.textAlign = 'center';
						ctx.textBaseline = 'middle';
						ctx.fillText(String(prod), sp.x, sp.y);
						ctx.restore();
					}
				}
			}

			// 5. Nodes
			const gVal = !isClosure && this.compareN ? PM.gcd(this.selectedN, this.compareN) : null;
			const lVal = !isClosure && this.compareN ? PM.lcm(this.selectedN, this.compareN) : null;

			for (const node of this.dataset.nodes) {
				const p = this._getPos(node.n);
				const sp = this.worldToScreen(p.x, p.y);
				const r = this._nodeRadius(node);

				const isSelected = node.n === this.selectedN;
				const isHovered = node.n === this.hoveredN;
				const isCompare = !isClosure && node.n === this.compareN;
				const isDivisor = !isClosure && divisorSet.has(node.n);

				let nodeAlpha = 1;
				if (isClosure) {
					if (closureSet.has(node.n)) {
						nodeAlpha = 1;
					} else if (node.n === nextGap) {
						nodeAlpha = 0.95;
					} else {
						nodeAlpha = 0.16;
					}
				} else if (this.highlightPrime !== null) {
					const hasPrime = node.n % this.highlightPrime === 0 || node.n === 1;
					nodeAlpha = hasPrime ? 1 : 0.18;
				} else if (focusNode && !isDivisor && !isCompare && node.n !== gVal && node.n !== lVal) {
					nodeAlpha = 0.42;
				}

				ctx.save();
				ctx.globalAlpha = nodeAlpha;

				// Outer halo for special states
				if (isClosure && node.n === nextGap) {
					ctx.strokeStyle = '#fbbf24';
					ctx.lineWidth = 2;
					ctx.setLineDash([4, 3]);
					ctx.beginPath();
					ctx.arc(sp.x, sp.y, r + 6, 0, Math.PI * 2);
					ctx.stroke();
					ctx.setLineDash([]);
				} else if (isClosure && newlyAddedSet && newlyAddedSet.has(node.n) && node.n !== 1) {
					const pIdx = this.dataset.primes.indexOf(discoveredPrime);
					const col = pIdx >= 0 ? PM.primeColor(pIdx) : '#38bdf8';
					ctx.fillStyle = col;
					ctx.globalAlpha = 0.2;
					ctx.beginPath();
					ctx.arc(sp.x, sp.y, r + 6, 0, Math.PI * 2);
					ctx.fill();
					ctx.globalAlpha = nodeAlpha;
				} else if (isSelected || isHovered) {
					ctx.strokeStyle = isSelected ? '#38bdf8' : 'rgba(241, 245, 249, 0.7)';
					ctx.lineWidth = 2;
					ctx.beginPath();
					ctx.arc(sp.x, sp.y, r + 4.5, 0, Math.PI * 2);
					ctx.stroke();
				} else if (isCompare) {
					ctx.strokeStyle = '#fbbf24';
					ctx.lineWidth = 2;
					ctx.beginPath();
					ctx.arc(sp.x, sp.y, r + 4.5, 0, Math.PI * 2);
					ctx.stroke();
				}

				// Node fill & border
				let strokeColor = 'rgba(148, 163, 184, 0.35)';
				let fillColor = '#121826';
				if (node.isUnit) {
					fillColor = '#1e293b';
					strokeColor = '#f8fafc';
				} else if (node.isPrime) {
					const idx = this.dataset.primes.indexOf(node.n);
					strokeColor = PM.primeColor(idx);
					fillColor = '#0f1522';
				} else if (isSelected) {
					strokeColor = '#38bdf8';
					fillColor = '#14263d';
				} else if (isDivisor) {
					strokeColor = 'rgba(226, 232, 240, 0.65)';
					fillColor = '#182234';
				}

				ctx.beginPath();
				ctx.arc(sp.x, sp.y, r, 0, Math.PI * 2);
				ctx.fillStyle = fillColor;
				ctx.fill();
				ctx.lineWidth = node.isPrime || node.isUnit || isSelected ? 2 : 1.25;
				ctx.strokeStyle = strokeColor;
				ctx.stroke();

				// Integer label
				const fontSize = node.n >= 100 ? 9.5 : 10.5;
				ctx.font = `${node.isPrime || isSelected || node.isUnit ? 700 : 500} ${fontSize}px "JetBrains Mono", ui-monospace, monospace`;
				ctx.fillStyle = node.isPrime ? strokeColor : '#f1f5f9';
				ctx.textAlign = 'center';
				ctx.textBaseline = 'middle';
				ctx.fillText(String(node.n), sp.x, sp.y + 0.5);

				// Small badge for nextGap in closure mode
				if (isClosure && node.n === nextGap) {
					ctx.font = '600 10px "Inter", sans-serif';
					ctx.fillStyle = '#fbbf24';
					ctx.fillText(`next p=${node.n}`, sp.x, sp.y - r - 11);
				}

				// Small tags for gcd / lcm when comparing
				if (!isClosure && this.compareN && node.n === gVal && gVal !== this.selectedN && gVal !== this.compareN) {
					ctx.font = '600 9.5px "JetBrains Mono", monospace';
					ctx.fillStyle = '#34d399';
					ctx.fillText('gcd', sp.x, sp.y + r + 10);
				}
				if (!isClosure && this.compareN && node.n === lVal && lVal !== this.selectedN && lVal !== this.compareN) {
					ctx.font = '600 9.5px "JetBrains Mono", monospace';
					ctx.fillStyle = '#fb7185';
					ctx.fillText('lcm', sp.x, sp.y + r + 10);
				}

				ctx.restore();
			}
		}
	}

	global.PrimeLatticeCanvas = PrimeLatticeCanvas;
})(window);
