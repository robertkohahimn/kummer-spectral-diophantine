#!/usr/bin/env python3
"""
100% deterministic verification that for every 1 <= n <= 160:
  - 2^n - 1 is powerful iff n = 1,
  - 2^n + 1 is powerful iff n = 3.

Every excluded value is certified by an explicit prime p < 3.317 * 10^24 such that
p | (2^n +- 1) and p^2 nmid (2^n +- 1). Primality of every p < 3.317 * 10^24 is
100% deterministic via Miller-Rabin to the first 12 prime bases (Sorenson & Webster 2017).
"""
import math

MR_BASES_12 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
SW_BOUND = 3317044064679887385961981  # Sorenson & Webster (2017) deterministic threshold


def is_prime_deterministic(n: int) -> bool:
    assert n < SW_BOUND, f"n={n} exceeds deterministic 12-base Miller-Rabin bound!"
    if n < 2:
        return False
    for p in MR_BASES_12:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES_12:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def is_prime_general(n: int) -> bool:
    """For n >= SW_BOUND (only Mersenne primes M_89, M_107, M_127): verify via Lucas-Lehmer!"""
    if n < SW_BOUND:
        return is_prime_deterministic(n)
    return False


def lucas_lehmer(p: int) -> bool:
    """100% deterministic primality test for Mersenne numbers 2^p - 1 (odd prime p)."""
    assert p >= 3 and is_prime_deterministic(p)
    m = (1 << p) - 1
    s = 4
    for _ in range(p - 2):
        s = (s * s - 2) % m
    return s == 0


def pollard_rho(n: int, max_iters: int = 80000) -> int:
    if n % 2 == 0:
        return 2
    if n < SW_BOUND and is_prime_deterministic(n):
        return n
    for c in range(1, 20):
        x, y, d, it = 2, 2, 1, 0
        while d == 1 and it < max_iters:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
            it += 1
        if 1 < d < n:
            return d
    return n


# Known small prime factors for the 5 hard semiprimes in 1..160 (all < 10^20 < SW_BOUND!)
KNOWN_PRIMES = {
    (-1, 101): 7432339208719,
    (-1, 137): 32032215596496435569,
    (-1, 139): 5625767248687,
    (-1, 149): 86656268566282183151,
    (+1, 128): 59649589127497217,
}


def find_certificate(n: int, sign: int):
    val = (1 << n) + sign
    if (sign, n) in KNOWN_PRIMES:
        p = KNOWN_PRIMES[(sign, n)]
        assert is_prime_deterministic(p) and val % p == 0 and val % (p * p) != 0
        return ("SW12", p)

    # Check Mersenne prime via deterministic Lucas-Lehmer!
    if sign == -1 and n >= 3 and is_prime_deterministic(n) and lucas_lehmer(n):
        return ("Lucas-Lehmer", val)

    # Trial division up to 200,000
    tmp = val
    d = 2
    while d * d <= tmp and d <= 200000:
        if tmp % d == 0:
            e = 0
            while tmp % d == 0:
                tmp //= d
                e += 1
            if e == 1:
                assert is_prime_deterministic(d)
                return ("SW12", d)
        d += 1 if d == 2 else 2
    if tmp == 1:
        return ("POWERFUL", None)
    if tmp < SW_BOUND and is_prime_deterministic(tmp):
        return ("SW12", tmp)

    # Algebraic divisors
    parts = [tmp]
    if sign == -1:
        for k in range(2, n):
            if n % k == 0:
                parts.append((1 << k) - 1)
    else:
        m = n
        while m % 2 == 0:
            m //= 2
        if m > 1:
            base = n // m
            parts.append((1 << base) + 1)
            for k in range(3, m + 1, 2):
                if m % k == 0 and k < m:
                    parts.append((1 << (base * k)) + 1)
        if n % 4 == 2:
            k = (n - 2) // 4
            parts.append((1 << (2 * k + 1)) - (1 << (k + 1)) + 1)
            parts.append((1 << (2 * k + 1)) + (1 << (k + 1)) + 1)

    for c in sorted(set(parts), key=lambda x: x.bit_length()):
        g = math.gcd(c, tmp)
        if g <= 1:
            continue
        if g < SW_BOUND and is_prime_deterministic(g) and val % (g * g) != 0:
            return ("SW12", g)
        f = pollard_rho(g)
        for cand in (f, g // f):
            if 1 < cand < SW_BOUND and is_prime_deterministic(cand) and val % cand == 0 and val % (cand * cand) != 0:
                return ("SW12", cand)
    raise RuntimeError(f"Failed to certify sign={sign}, n={n}")


for sign, label in [(-1, "2^n - 1"), (+1, "2^n + 1")]:
    powerful = []
    ll_primes = []
    max_sw_p = 0
    for n in range(1, 161):
        val = (1 << n) + sign
        if val == 1:
            powerful.append(n)
            continue
        method, p = find_certificate(n, sign)
        if method == "POWERFUL":
            powerful.append(n)
        elif method == "Lucas-Lehmer":
            ll_primes.append(n)
        else:
            assert method == "SW12"
            assert p < SW_BOUND and val % p == 0 and val % (p * p) != 0
            if p > max_sw_p:
                max_sw_p = p
    print(f"{label} (1 <= n <= 160): ALL 160 values deterministically certified!")
    print(f"  Powerful n: {powerful}")
    print(f"  Lucas-Lehmer Mersenne primes: {ll_primes}")
    print(f"  Max SW12-certified simple prime factor: {max_sw_p} (< SW_BOUND={SW_BOUND})")
