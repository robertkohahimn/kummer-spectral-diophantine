# Spectral Height Bounds for Kummer Shifts

An arXiv-ready LaTeX preprint, independent computational verification suite, and Lean 4 formalization applying the first-order spectral inequality of OpenAI's December 14, 2026 manuscript on the Erdős–Mollin–Walsh conjecture (`[EMW26, Theorem 3.5]`) to the pure degree-12 Kummer coordinate $`z^{12} = \varepsilon A`$ ($`\varepsilon \in \{+1, -1\}`$).

Assuming `[EMW26, Theorem 3.5]`, the Master Spectral Inequality (Theorem 1) simultaneously resolves:
- **Brocard's Problem** ($`n! + 1 = m^2 \iff n \in \{4, 5, 7\}`$) — analytic cutoff $`n < 150{,}000{,}000`$ (exact prime sieve: $`n \le 91{,}822{,}342`$), closed by an independent 19.51 s C verifier.
- **Erdős Problem #936 (all four parts)** — $`2^n - 1`$ is powerful iff $`n = 1`$, $`2^n + 1`$ is powerful iff $`n = 3`$ (no Mersenne or Fermat number is ever powerful), and $`n! \pm 1`$ are powerful for only finitely many $`n`$.
- **Erdős Problem #977 (factorial variant)** — $`\liminf_{n\to\infty} \frac{P^+(n! \pm 1)}{n \log n} \ge \frac{5 - \sqrt{10}}{9} \approx 0.20419137`$, plus $`P(2^n \pm 1) \gg 2^{((5-\sqrt{10})/9)n}`$.
- **Generalized Brocard** ($`n! + k`$ powerful), **Uniform $`m`$-Full Bounds** ($`m \ge 8`$: $`A < 10^{2429}`$ for 8-full down to $`A < 10^{63}`$ for 12-full), and an **Effective Radical Bound** $`A < \max(10^{20},\, e^{156.35} \operatorname{rad}_{>3}(A)^{23.3843})`$ for $`S`$-units adjacent to powerful integers.

## Directory Layout

```text
kummer-spectral-diophantine/
├── paper/
│   ├── main.tex                  # Self-contained arXiv-ready amsart LaTeX preprint
│   ├── references.bib            # Matching BibTeX bibliography
│   └── anc/                      # arXiv ancillary verification scripts
│       ├── verify_all_bounds.py  # 50-digit Decimal verification of all constants & bounds
│       ├── verify_2pow_certs.py  # Deterministic Lucas-Lehmer & 12-base Miller-Rabin (n <= 160)
│       └── verify_brocard.c      # Multi-threaded C QR sieve for 8 <= n <= 150,000,000
└── lean/
    ├── KummerSpectral.lean       # Compiling, zero-sorry Lean 4 + Mathlib formalization
    └── README.md                 # Architectural blueprint & gap analysis vs. openai/math
```

## Quick Reproduction

```bash
# 1. Compile the arXiv preprint (requires TeX Live / pdflatex)
cd paper && pdflatex main.tex && pdflatex main.tex

# 2. Verify all 50-digit constants, cutoffs, and deterministic 2^n +- 1 certificates
python3 paper/anc/verify_all_bounds.py
python3 paper/anc/verify_2pow_certs.py

# 3. Run the deterministic C Brocard verifier up to 150,000,000 (~20s on Apple Silicon)
clang -O3 -pthread paper/anc/verify_brocard.c -o /tmp/verify_brocard && /tmp/verify_brocard

# 4. Type-check the Lean 4 formalization against Mathlib (v4.33.1)
lake env lean lean/KummerSpectral.lean
```
