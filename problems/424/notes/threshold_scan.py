"""Exploratory deterministic quadrature for a two-block maximum threshold gate."""
import numpy as np
from numpy.polynomial.legendre import leggauss
from scipy.special import ndtr


def scan(rho, q_values, step=0.025):
    grid = np.arange(-9, 10 + step / 2, step)
    x = grid[:, None]
    y = grid[None, :]
    angle = np.arcsin(rho)
    nodes, weights = leggauss(40)
    cdf = ndtr(x) * ndtr(y)
    for node, weight in zip(nodes, weights):
        theta = (node + 1) * angle / 2
        exponent = -(x-y)**2/(2*np.cos(theta)**2) - x*y/(1+np.sin(theta))
        cdf += weight * angle/(4*np.pi) * np.exp(exponent)
    cdf = np.clip(cdf, 0, 1)
    density = np.exp(-(x-y)**2/(2*(1-rho**2)) - x*y/(1+rho))/(2*np.pi*np.sqrt(1-rho**2))
    for q in q_values:
        integrand = q * density * cdf**(q-1)
        cells = (integrand[1:, 1:] + integrand[:-1, 1:] +
                 integrand[1:, :-1] + integrand[:-1, :-1]) * (step**2/4)
        upper = cells[::-1, ::-1].cumsum(0).cumsum(1)[::-1, ::-1]
        baseline = upper[0, 0]
        # Fallback when the first maximum is at or below threshold t.
        values = []
        for i, t in enumerate(grid[:-1]):
            marginal = ndtr(t)**q
            if not 0.10 <= marginal <= 0.90:
                continue
            both_low = cdf[i,i]**q
            both_high = 1 - 2*marginal + both_low
            mixed = 1 - both_low - both_high
            gated = upper[i,i] + mixed/q + both_low*baseline
            values.append((gated-baseline,t))
        gap, threshold = max(values)
        print(f"{q:4} {rho:5.2f} {baseline:11.8f} {gap:12.8f} {threshold:7.3f}")


if __name__ == "__main__":
    print("   q   rho     simplex     best gap       t")
    for r in [0.10, 0.40, 0.70, 0.90, 0.98]:
        scan(r, [3, 4, 8, 32, 128])
