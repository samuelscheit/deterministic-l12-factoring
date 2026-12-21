#!/usr/bin/env python3
"""Generate a clean, unstretched Swiss black-and-white monochrome banner (assets/banner.png, 2x DPR)."""

import math
import pathlib
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
HTML_OUT = ROOT / "scratch" / "banner.html"
PNG_OUT = ROOT / "assets" / "banner.png"
CHROME = "/Applications/Google Chrome.app/Contents/MacOS/Google Chrome"


def build_svg() -> str:
    W, H = 1280, 520
    M_L = 52.0
    M_R = W - 52.0  # 1228.0

    # =========================================================================
    # SECTION 1 (TOP): PURE 1D LINEAR EXPONENT SCALE alpha in [1, 0]
    # =========================================================================
    a_x0 = 308.0          # alpha = 1 (Exp)
    a_x1 = M_R            # alpha = 0 (Poly) -> span = 920.0 px (230px per 0.25)
    a_w = a_x1 - a_x0

    def alpha_x(a: float) -> float:
        return a_x0 + (1.0 - a) * a_w

    y_a_top = 114.0
    y_a_rows = [138.0, 192.0, 246.0]
    y_a_axis = 276.0

    alpha_ticks = [
        (1.0, "1 · Exp", True, "start"),
        (0.75, "3/4", True, "middle"),
        (2.0 / 3.0, "2/3", True, "middle"),
        (0.5, "1/2", True, "middle"),
        (1.0 / 3.0, "1/3", True, "middle"),
        (0.25, "1/4", False, "middle"),
        (0.0, "Poly · 0", True, "end"),
    ]

    top_grid_svg = []
    for a, lbl, primary, anchor in alpha_ticks:
        tx = alpha_x(a)
        line_cls = "grid-major" if primary else "grid-minor"
        tick_cls = "tick-line-major" if primary else "tick-line-minor"
        lbl_cls = "tick-major" if primary else "tick-minor"
        t_len = 6.5 if primary else 4.0
        top_grid_svg.append(
            f'<line x1="{tx:.1f}" y1="{y_a_top:.1f}" x2="{tx:.1f}" y2="{y_a_axis:.1f}" class="{line_cls}"/>'
        )
        top_grid_svg.append(
            f'<line x1="{tx:.1f}" y1="{y_a_axis:.1f}" x2="{tx:.1f}" y2="{y_a_axis + t_len:.1f}" class="{tick_cls}"/>'
        )
        top_grid_svg.append(
            f'<text x="{tx:.1f}" y="{y_a_axis + 22:.1f}" text-anchor="{anchor}" class="{lbl_cls}">{lbl}</text>'
        )

    xa_1 = alpha_x(1.0)
    xa_34 = alpha_x(0.75)
    xa_23 = alpha_x(2.0 / 3.0)
    xa_12 = alpha_x(0.5)
    xa_13 = alpha_x(1.0 / 3.0)

    # =========================================================================
    # SECTION 2A (BOTTOM-LEFT): LOG10 CONSTANT SCALE c in [200, 0.3]
    # =========================================================================
    log_x0 = 308.0
    log_x1 = 788.0        # width = 480px
    log_hi = math.log10(200.0)
    log_lo = math.log10(0.3)

    def logc_x(c: float) -> float:
        return log_x0 + ((log_hi - math.log10(c)) / (log_hi - log_lo)) * (log_x1 - log_x0)

    y_c_top = 360.0
    y_c_rows = [384.0, 424.0]
    y_c_axis = 458.0

    log_ticks = [
        (200, "200", False, "start"),
        (100, "100", True, "middle"),
        (30, "30", False, "middle"),
        (10, "10", True, "middle"),
        (3, "3", False, "middle"),
        (1, "1", True, "middle"),
        (0.3, "0.3", False, "end"),
    ]
    log_ticks_svg = []
    for c_val, lbl, major, anchor in log_ticks:
        tx = logc_x(c_val)
        line_cls = "grid-major" if major else "grid-minor"
        tick_cls = "tick-line-major" if major else "tick-line-minor"
        lbl_cls = "tick-major" if major else "tick-minor"
        t_len = 6.5 if major else 4.0
        log_ticks_svg.append(
            f'<line x1="{tx:.1f}" y1="{y_c_top:.1f}" x2="{tx:.1f}" y2="{y_c_axis:.1f}" class="{line_cls}"/>'
        )
        log_ticks_svg.append(
            f'<line x1="{tx:.1f}" y1="{y_c_axis:.1f}" x2="{tx:.1f}" y2="{y_c_axis + t_len:.1f}" class="{tick_cls}"/>'
        )
        log_ticks_svg.append(
            f'<text x="{tx:.1f}" y="{y_c_axis + 21:.1f}" text-anchor="{anchor}" class="{lbl_cls}">{lbl}</text>'
        )

    xl_105 = logc_x(105.0)
    xl_2375 = logc_x(2.375)
    xl_13 = logc_x(13.0)
    xl_0707 = logc_x(0.707)

    # Tiny slice [1.95, 1.91] marked on the log10 axis to show the true macro width of the zoom
    xl_z0 = logc_x(1.95)
    xl_z1 = logc_x(1.91)
    xl_zmid = (xl_z0 + xl_z1) / 2.0

    # =========================================================================
    # SECTION 2B (BOTTOM-RIGHT): ZOOMED DETAIL c in [1.95, 1.91]
    # =========================================================================
    lin_x0 = 848.0
    lin_x1 = M_R          # 1228.0 -> span = 380px (95.0 px per 0.01)

    def linc_x(c: float) -> float:
        return lin_x0 + ((1.95 - c) / (1.95 - 1.91)) * (lin_x1 - lin_x0)

    x_gnfs = linc_x(1.923)
    x_1943 = linc_x(1.943)
    x_1914 = linc_x(1.914)

    lin_ticks_svg = []
    for c_tick in [1.95, 1.94, 1.93, 1.92, 1.91]:
        tx = linc_x(c_tick)
        anchor = "start" if c_tick == 1.95 else ("end" if c_tick == 1.91 else "middle")
        lin_ticks_svg.append(
            f'<line x1="{tx:.1f}" y1="{y_c_top:.1f}" x2="{tx:.1f}" y2="{y_c_axis:.1f}" class="grid-major"/>'
        )
        lin_ticks_svg.append(
            f'<line x1="{tx:.1f}" y1="{y_c_axis:.1f}" x2="{tx:.1f}" y2="{y_c_axis + 6.5:.1f}" class="tick-line-major"/>'
        )
        lin_ticks_svg.append(
            f'<text x="{tx:.1f}" y="{y_c_axis + 21:.1f}" text-anchor="{anchor}" class="tick-major">{c_tick:.2f}</text>'
        )

    svg = f'''<svg xmlns="http://www.w3.org/2000/svg" width="{W}" height="{H}" viewBox="0 0 {W} {H}">
  <defs>
    <marker id="arrow" viewBox="0 0 10 10" refX="8.2" refY="5" markerWidth="11" markerHeight="11" markerUnits="userSpaceOnUse" orient="auto">
      <path d="M 1 1.6 L 9 5 L 1 8.4 L 2.8 5 Z" fill="#111111"/>
    </marker>
  </defs>

  <style>
    .title {{ font-family: 'Helvetica Neue', Helvetica, Arial, sans-serif; font-size: 22px; font-weight: 700; letter-spacing: -0.02em; fill: #111111; }}
    .legend-muted {{ font-family: 'Helvetica Neue', Helvetica, Arial, sans-serif; font-size: 13px; font-weight: 500; fill: #444444; }}
    .legend-bold {{ font-family: 'Helvetica Neue', Helvetica, Arial, sans-serif; font-size: 13px; font-weight: 700; fill: #111111; }}

    .sec-head {{ font-family: 'Helvetica Neue', Helvetica, Arial, sans-serif; font-size: 12.5px; font-weight: 700; letter-spacing: 0.07em; fill: #111111; }}
    .sec-sub {{ font-family: 'Helvetica Neue', Helvetica, Arial, sans-serif; font-size: 12.5px; font-weight: 500; fill: #4A4A4A; }}

    .row-lbl {{ font-family: 'Helvetica Neue', Helvetica, Arial, sans-serif; font-size: 14.5px; font-weight: 700; fill: #111111; }}
    .row-sub {{ font-family: 'Helvetica Neue', Helvetica, Arial, sans-serif; font-size: 12px; font-weight: 500; fill: #4A4A4A; }}

    .val-before {{ font-family: 'STIX Two Text', Georgia, serif; font-size: 14.5px; font-weight: 400; fill: #4A4A4A; }}
    .val-here {{ font-family: 'STIX Two Text', Georgia, serif; font-size: 15.5px; font-weight: 700; fill: #111111; }}

    .gnfs-lbl {{ font-family: 'Helvetica Neue', Helvetica, Arial, sans-serif; font-size: 12.5px; font-weight: 700; fill: #111111; }}
    .gnfs-sub {{ font-family: 'Helvetica Neue', Helvetica, Arial, sans-serif; font-size: 12px; font-weight: 600; fill: #111111; }}
    .panel-tag {{ font-family: 'Helvetica Neue', Helvetica, Arial, sans-serif; font-size: 12px; font-weight: 600; fill: #4A4A4A; }}

    .tick-major {{ font-family: 'STIX Two Text', Georgia, serif; font-size: 13px; font-weight: 600; fill: #111111; }}
    .tick-minor {{ font-family: 'STIX Two Text', Georgia, serif; font-size: 12px; font-weight: 400; fill: #666666; }}
    .grid-major {{ stroke: #E2E2E2; stroke-width: 1; }}
    .grid-minor {{ stroke: #EFEFEF; stroke-width: 1; }}
    .tick-line-major {{ stroke: #111111; stroke-width: 1.2; }}
    .tick-line-minor {{ stroke: #888888; stroke-width: 1; }}

    .math-inline {{ font-family: 'STIX Two Text', Georgia, serif; font-size: 13px; fill: #4A4A4A; }}
    .math-head {{ font-family: 'STIX Two Text', Georgia, serif; font-size: 14px; font-weight: 700; fill: #111111; }}
    .foot {{ font-family: 'STIX Two Text', Georgia, serif; font-size: 13px; fill: #4A4A4A; }}
    .zoom-tag {{ font-family: 'Helvetica Neue', Helvetica, Arial, sans-serif; font-size: 11px; font-weight: 600; fill: #111111; }}
    .mi {{ font-style: italic; }}
    .sup {{ font-size: 10.5px; }}
    .sub {{ font-size: 10.5px; }}
  </style>

  <!-- Pure Swiss white canvas -->
  <rect width="{W}" height="{H}" fill="#FFFFFF"/>

  <!-- ==================== MASTHEAD ==================== -->
  <text x="{M_L:.0f}" y="44" class="title">Complexity Reductions</text>

  <!-- Flush-right monochrome legend aligned strictly to M_R = 1228 with uniform gaps -->
  <g transform="translate(0, 41)">
    <circle cx="904" cy="-4.5" r="5" fill="#FFFFFF" stroke="#111111" stroke-width="2"/>
    <text x="916" y="0" class="legend-muted">Prior best</text>

    <circle cx="1000" cy="-4.5" r="5" fill="#111111"/>
    <text x="1012" y="0" class="legend-bold">Here</text>

    <line x1="1064" y1="-4.5" x2="1088" y2="-4.5" stroke="#111111" stroke-width="1.6" stroke-dasharray="4.5 3.5"/>
    <text x="{M_R:.0f}" y="0" text-anchor="end" class="legend-muted">1.923 Heuristic GNFS</text>
  </g>

  <line x1="{M_L:.0f}" y1="62" x2="{M_R:.0f}" y2="62" stroke="#111111" stroke-width="1.3"/>

  <!-- ==================== SECTION 1: LINEAR EXPONENT alpha in [1, 0] ==================== -->
  <text x="{M_L:.0f}" y="96" class="sec-head">EXPONENT <tspan class="math-head mi">α</tspan></text>
  <text x="{a_x0:.1f}" y="96" class="sec-sub">Linear scale from <tspan class="math-inline mi">α</tspan> = 1 to <tspan class="math-inline mi">α</tspan> = 0 · smaller <tspan class="math-inline mi">α</tspan> is asymptotically faster →</text>

  {''.join(top_grid_svg)}

  <line x1="{a_x0:.1f}" y1="{y_a_rows[0]:.1f}" x2="{a_x1:.1f}" y2="{y_a_rows[0]:.1f}" stroke="#F2F2F2" stroke-width="1"/>
  <line x1="{a_x0:.1f}" y1="{y_a_rows[1]:.1f}" x2="{a_x1:.1f}" y2="{y_a_rows[1]:.1f}" stroke="#F2F2F2" stroke-width="1"/>
  <line x1="{a_x0:.1f}" y1="{y_a_rows[2]:.1f}" x2="{a_x1:.1f}" y2="{y_a_rows[2]:.1f}" stroke="#F2F2F2" stroke-width="1"/>

  <!-- Track 1: Class-group {2,3,5}-Sylow (deterministic, almost all, GRH prior best) -->
  <g>
    <text x="{M_L:.0f}" y="{y_a_rows[0] - 2:.1f}" class="row-lbl">Class-group {{2,3,5}}-Sylow</text>
    <text x="{M_L:.0f}" y="{y_a_rows[0] + 15:.1f}" class="row-sub">deterministic · almost all · GRH</text>

    <line x1="{xa_1 + 6.5:.1f}" y1="{y_a_rows[0]:.1f}" x2="{xa_12 - 11.5:.1f}" y2="{y_a_rows[0]:.1f}" stroke="#111111" stroke-width="2.2" marker-end="url(#arrow)"/>
    <circle cx="{xa_1:.1f}" cy="{y_a_rows[0]:.1f}" r="5" fill="#FFFFFF" stroke="#111111" stroke-width="2"/>
    <circle cx="{xa_12:.1f}" cy="{y_a_rows[0]:.1f}" r="5" fill="#111111"/>

    <text x="{xa_1 + 12:.1f}" y="{y_a_rows[0] - 11:.1f}" class="val-before"><tspan class="mi">O</tspan>(<tspan class="mi">D</tspan><tspan dy="-4.5" class="sup">1/5+<tspan class="mi">ε</tspan></tspan><tspan dy="4.5">)</tspan></text>
    <text x="{xa_12 + 13:.1f}" y="{y_a_rows[0] + 5:.1f}" class="val-here"><tspan class="mi">L</tspan><tspan dy="3" class="sub mi">D</tspan><tspan dy="-3">[1/2, 6.5]</tspan></text>
  </g>

  <!-- Track 2: Deterministic factoring (worst case, all N, GRH) -->
  <g>
    <text x="{M_L:.0f}" y="{y_a_rows[1] - 2:.1f}" class="row-lbl">Deterministic factoring</text>
    <text x="{M_L:.0f}" y="{y_a_rows[1] + 15:.1f}" class="row-sub">worst case · all <tspan class="math-inline mi">N</tspan> · GRH</text>

    <line x1="{xa_34 + 6.5:.1f}" y1="{y_a_rows[1]:.1f}" x2="{xa_23 - 11.5:.1f}" y2="{y_a_rows[1]:.1f}" stroke="#111111" stroke-width="2.2" marker-end="url(#arrow)"/>
    <circle cx="{xa_34:.1f}" cy="{y_a_rows[1]:.1f}" r="5" fill="#FFFFFF" stroke="#111111" stroke-width="2"/>
    <circle cx="{xa_23:.1f}" cy="{y_a_rows[1]:.1f}" r="5" fill="#111111"/>

    <text x="{xa_34 - 13:.1f}" y="{y_a_rows[1] + 5:.1f}" text-anchor="end" class="val-before">exp(3(ln <tspan class="mi">N</tspan>)<tspan dy="-4.5" class="sup">3/4</tspan><tspan dy="4.5">)</tspan></text>
    <text x="{xa_23 + 13:.1f}" y="{y_a_rows[1] + 5:.1f}" class="val-here"><tspan class="mi">L</tspan><tspan dy="3" class="sub mi">N</tspan><tspan dy="-3">[2/3, </tspan><tspan class="mi">O</tspan>(1)]</text>
  </g>

  <!-- Track 3: Almost-all factoring (deterministic, no GRH) -->
  <g>
    <text x="{M_L:.0f}" y="{y_a_rows[2] - 2:.1f}" class="row-lbl">Almost-all factoring</text>
    <text x="{M_L:.0f}" y="{y_a_rows[2] + 15:.1f}" class="row-sub">deterministic · no GRH</text>

    <line x1="{xa_34 + 6.5:.1f}" y1="{y_a_rows[2]:.1f}" x2="{xa_12 - 11.5:.1f}" y2="{y_a_rows[2]:.1f}" stroke="#111111" stroke-width="2.2" marker-end="url(#arrow)"/>
    <line x1="{xa_12 + 6.5:.1f}" y1="{y_a_rows[2]:.1f}" x2="{xa_13 - 11.5:.1f}" y2="{y_a_rows[2]:.1f}" stroke="#111111" stroke-width="2.2" marker-end="url(#arrow)"/>
    <circle cx="{xa_34:.1f}" cy="{y_a_rows[2]:.1f}" r="5" fill="#FFFFFF" stroke="#111111" stroke-width="2"/>
    <circle cx="{xa_12:.1f}" cy="{y_a_rows[2]:.1f}" r="5" fill="#111111"/>
    <circle cx="{xa_13:.1f}" cy="{y_a_rows[2]:.1f}" r="5" fill="#111111"/>

    <!-- Clean white knockout pads behind labels crossing vertical gridlines -->
    <rect x="{xa_12 - 36:.1f}" y="{y_a_rows[2] - 26:.1f}" width="72" height="19" fill="#FFFFFF"/>
    <rect x="{xa_13 + 10:.1f}" y="{y_a_rows[2] - 10:.1f}" width="112" height="21" fill="#FFFFFF"/>

    <text x="{xa_34 - 13:.1f}" y="{y_a_rows[2] + 5:.1f}" text-anchor="end" class="val-before"><tspan class="mi">L</tspan><tspan dy="3" class="sub mi">N</tspan><tspan dy="-3">[3/4, </tspan><tspan class="mi">o</tspan>(1)]</text>
    <text x="{xa_12:.1f}" y="{y_a_rows[2] - 11:.1f}" text-anchor="middle" class="val-here"><tspan class="mi">L</tspan><tspan dy="3" class="sub mi">N</tspan><tspan dy="-3">[1/2, 6]</tspan></text>
    <text x="{xa_13 + 13:.1f}" y="{y_a_rows[2] + 5:.1f}" class="val-here"><tspan class="mi">L</tspan><tspan dy="3" class="sub mi">N</tspan><tspan dy="-3">[1/3 + </tspan><tspan class="mi">o</tspan>(1)]</text>
  </g>

  <line x1="{a_x0:.1f}" y1="{y_a_axis:.1f}" x2="{a_x1:.1f}" y2="{y_a_axis:.1f}" stroke="#111111" stroke-width="1.2"/>

  <!-- ==================== SECTION DIVIDER ==================== -->
  <line x1="{M_L:.0f}" y1="316" x2="{M_R:.0f}" y2="316" stroke="#CCCCCC" stroke-width="1"/>

  <!-- ==================== SECTION 2A: LOG10 CONSTANT SCALE ==================== -->
  <text x="{M_L:.0f}" y="346" class="sec-head">CONSTANT <tspan class="math-head mi">c</tspan></text>
  <text x="{log_x0:.1f}" y="346" class="sec-sub">No GRH · <tspan class="math-inline">log<tspan dy="2.5" class="sub">10</tspan><tspan dy="-2.5"> </tspan><tspan class="mi">c</tspan></tspan> scale · smaller <tspan class="math-inline mi">c</tspan> →</text>

  {''.join(log_ticks_svg)}

  <!-- Exact [1.95, 1.91] slice marker on the log10 axis -->
  <rect x="{xl_z0:.1f}" y="{y_c_axis - 7:.1f}" width="{max(3.0, xl_z1 - xl_z0):.1f}" height="7" fill="#111111"/>
  <rect x="{xl_zmid - 18:.1f}" y="{y_c_axis - 22:.1f}" width="36" height="13" fill="#FFFFFF"/>
  <text x="{xl_zmid:.1f}" y="{y_c_axis - 11:.1f}" text-anchor="middle" class="zoom-tag">zoom</text>

  <line x1="{log_x0:.1f}" y1="{y_c_rows[0]:.1f}" x2="{log_x1:.1f}" y2="{y_c_rows[0]:.1f}" stroke="#F2F2F2" stroke-width="1"/>
  <line x1="{log_x0:.1f}" y1="{y_c_rows[1]:.1f}" x2="{log_x1:.1f}" y2="{y_c_rows[1]:.1f}" stroke="#F2F2F2" stroke-width="1"/>

  <!-- Log-c Row 1: Las Vegas factoring (no GRH, L_N[1/3, c]) -->
  <g>
    <text x="{M_L:.0f}" y="{y_c_rows[0] - 1:.1f}" class="row-lbl">Las Vegas factoring</text>
    <text x="{M_L:.0f}" y="{y_c_rows[0] + 15:.1f}" class="row-sub">all <tspan class="math-inline mi">N</tspan> · no GRH · <tspan class="math-inline"><tspan class="mi">L</tspan><tspan dy="2.5" class="sub mi">N</tspan><tspan dy="-2.5">[1/3, </tspan><tspan class="mi">c</tspan>]</tspan></text>

    <line x1="{xl_105 + 6.5:.1f}" y1="{y_c_rows[0]:.1f}" x2="{xl_2375 - 11.5:.1f}" y2="{y_c_rows[0]:.1f}" stroke="#111111" stroke-width="2.2" marker-end="url(#arrow)"/>
    <circle cx="{xl_105:.1f}" cy="{y_c_rows[0]:.1f}" r="5" fill="#FFFFFF" stroke="#111111" stroke-width="2"/>
    <circle cx="{xl_2375:.1f}" cy="{y_c_rows[0]:.1f}" r="5" fill="#111111"/>

    <rect x="{xl_105 - 36:.1f}" y="{y_c_rows[0] - 9:.1f}" width="28" height="18" fill="#FFFFFF"/>
    <text x="{xl_105 - 11:.1f}" y="{y_c_rows[0] + 5:.1f}" text-anchor="end" class="val-before">105</text>
    <text x="{xl_2375 + 12:.1f}" y="{y_c_rows[0] + 5:.1f}" class="val-here">2.375</text>
  </g>

  <!-- Log-c Row 2: Quadratic nonresidues (deterministic, no GRH, L_p[1/2, c]) -->
  <g>
    <text x="{M_L:.0f}" y="{y_c_rows[1] - 1:.1f}" class="row-lbl">Quadratic nonresidues</text>
    <text x="{M_L:.0f}" y="{y_c_rows[1] + 15:.1f}" class="row-sub">deterministic · no GRH · <tspan class="math-inline"><tspan class="mi">L</tspan><tspan dy="2.5" class="sub mi">p</tspan><tspan dy="-2.5">[1/2, </tspan><tspan class="mi">c</tspan>]</tspan></text>

    <line x1="{xl_13 + 6.5:.1f}" y1="{y_c_rows[1]:.1f}" x2="{xl_0707 - 11.5:.1f}" y2="{y_c_rows[1]:.1f}" stroke="#111111" stroke-width="2.2" marker-end="url(#arrow)"/>
    <circle cx="{xl_13:.1f}" cy="{y_c_rows[1]:.1f}" r="5" fill="#FFFFFF" stroke="#111111" stroke-width="2"/>
    <circle cx="{xl_0707:.1f}" cy="{y_c_rows[1]:.1f}" r="5" fill="#111111"/>

    <text x="{xl_13 - 11:.1f}" y="{y_c_rows[1] + 5:.1f}" text-anchor="end" class="val-before">13</text>
    <text x="{xl_0707 + 12:.1f}" y="{y_c_rows[1] + 5:.1f}" class="val-here">0.707</text>
  </g>

  <line x1="{log_x0:.1f}" y1="{y_c_axis:.1f}" x2="{log_x1:.1f}" y2="{y_c_axis:.1f}" stroke="#111111" stroke-width="1.2"/>

  <!-- Clean vertical divider -->
  <line x1="818" y1="334" x2="818" y2="482" stroke="#D8D8D8" stroke-width="1"/>

  <!-- ==================== SECTION 2B: ZOOMED DETAIL c in [1.95, 1.91] ==================== -->
  <text x="{lin_x0:.1f}" y="346" class="sec-head">ZOOMED DETAIL · GRH</text>
  <text x="{lin_x1:.1f}" y="346" text-anchor="end" class="sec-sub">linear <tspan class="math-inline"><tspan class="mi">c</tspan> ∈ [1.95, 1.91] · <tspan class="mi">L</tspan><tspan dy="2.5" class="sub mi">N</tspan><tspan dy="-2.5">[1/3, </tspan><tspan class="mi">c</tspan>]</tspan></text>

  <!-- Subtle archival shading strictly past 1.923 GNFS -->
  <rect x="{x_gnfs:.1f}" y="{y_c_top:.1f}" width="{lin_x1 - x_gnfs:.1f}" height="{y_c_axis - y_c_top:.1f}" fill="#F3F3F3"/>

  {''.join(lin_ticks_svg)}

  <!-- White/tinted knockout pads behind zoomed panel labels -->
  <rect x="{lin_x0 + 4:.1f}" y="{y_c_top + 4:.1f}" width="114" height="17" fill="#FFFFFF"/>
  <text x="{lin_x0 + 6:.1f}" y="{y_c_top + 16:.1f}" class="panel-tag">Las Vegas factoring</text>

  <!-- Heuristic GNFS 1.923 vertical dashed barrier (sole dashed line in the graphic) -->
  <line x1="{x_gnfs:.1f}" y1="{y_c_top:.1f}" x2="{x_gnfs:.1f}" y2="{y_c_axis:.1f}" stroke="#111111" stroke-width="1.6" stroke-dasharray="4.5 3.5"/>
  <rect x="{x_gnfs - 82:.1f}" y="{y_c_top + 3:.1f}" width="76" height="18" fill="#FFFFFF"/>
  <text x="{x_gnfs - 8:.1f}" y="{y_c_top + 16:.1f}" text-anchor="end" class="gnfs-lbl">1.923 GNFS</text>

  <!-- Linear drop 1.943 -> 1.914 crossing 1.923 -->
  <line x1="{lin_x0:.1f}" y1="414" x2="{lin_x1:.1f}" y2="414" stroke="#EFEFEF" stroke-width="1"/>
  <line x1="{x_1943 + 6.5:.1f}" y1="414" x2="{x_1914 - 11.5:.1f}" y2="414" stroke="#111111" stroke-width="2.2" marker-end="url(#arrow)"/>
  <circle cx="{x_1943:.1f}" cy="414" r="5" fill="#FFFFFF" stroke="#111111" stroke-width="2"/>
  <circle cx="{x_1914:.1f}" cy="414" r="5" fill="#111111"/>

  <rect x="{x_1943 - 22:.1f}" y="387" width="44" height="17" fill="#FFFFFF"/>
  <text x="{x_1943:.1f}" y="400" text-anchor="middle" class="val-before">1.943</text>

  <rect x="{x_1914 - 24:.1f}" y="387" width="48" height="17" fill="#F3F3F3"/>
  <text x="{x_1914:.1f}" y="400" text-anchor="middle" class="val-here">1.914</text>

  <rect x="{(x_gnfs + lin_x1) / 2 - 38:.1f}" y="425" width="76" height="17" fill="#F3F3F3"/>
  <text x="{(x_gnfs + lin_x1) / 2:.1f}" y="438" text-anchor="middle" class="gnfs-sub">below GNFS</text>

  <line x1="{lin_x0:.1f}" y1="{y_c_axis:.1f}" x2="{lin_x1:.1f}" y2="{y_c_axis:.1f}" stroke="#111111" stroke-width="1.2"/>

  <!-- ==================== FOOTER ==================== -->
  <text x="{M_L:.0f}" y="{H - 14}" class="foot">
    <tspan class="mi">L</tspan><tspan dy="2.5" class="sub mi">N</tspan><tspan dy="-2.5">[</tspan><tspan class="mi">α</tspan>, <tspan class="mi">c</tspan>] = exp(<tspan class="mi">c</tspan> (ln <tspan class="mi">N</tspan>)<tspan dy="-4.5" class="sup mi">α</tspan><tspan dy="4.5"> (ln ln </tspan><tspan class="mi">N</tspan>)<tspan dy="-4.5" class="sup">1−<tspan class="mi">α</tspan></tspan><tspan dy="4.5">)</tspan>
  </text>
</svg>'''

    assert "\u2014" not in svg, "Em dash found in SVG!"
    return svg


def main():
    svg = build_svg()
    html = f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<style>
  * {{ box-sizing: border-box; margin: 0; padding: 0; }}
  html, body {{ width: 1280px; height: 520px; overflow: hidden; background: #FFFFFF; }}
  svg {{ display: block; width: 1280px; height: 520px; }}
</style>
</head>
<body>
{svg}
</body>
</html>
"""
    HTML_OUT.parent.mkdir(parents=True, exist_ok=True)
    PNG_OUT.parent.mkdir(parents=True, exist_ok=True)
    HTML_OUT.write_text(html, encoding="utf-8")

    cmd = [
        CHROME,
        "--headless=new",
        "--disable-gpu",
        "--hide-scrollbars",
        "--force-device-scale-factor=2",
        "--window-size=1280,520",
        f"--screenshot={PNG_OUT}",
        f"file://{HTML_OUT}",
    ]
    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        print(res.stderr, file=sys.stderr)
        sys.exit(res.returncode)
    print(f"Rendered {PNG_OUT} ({PNG_OUT.stat().st_size} bytes)")


if __name__ == "__main__":
    main()
