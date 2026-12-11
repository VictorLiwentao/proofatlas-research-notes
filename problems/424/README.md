# 424 · Plurality Is Stablest: Balanced Positive-Correlation Clause

**Partial progress** · Theoretical computer science

## Question

For every integer q>=3, 0<rho<1 and epsilon>0, prove or disprove that some tau>0 works for all n and all balanced functions f:[q]^n->Delta_q with Inf_i(f_j)=E[Var_{x_i}(f_j)]<=tau for every i,j: Stab_rho(f)<=lim_{m->infinity}Stab_rho(PLUR_{q,m})+epsilon. Here X is uniform on [q]^n, Y independently retains each coordinate with probability rho and otherwise resamples it uniformly, Stab_rho(f)=E[<f(X),f(Y)>], balance means E f_j=1/q, and PLUR chooses the plurality winner with symmetric tie treatment.

## Progress

The notes study the small-correlation expansion under a centroid condition and test selectors based on Gaussian block maxima.

## Research files

- [notes/centroids.md](notes/centroids.md)
- [notes/centroids.pdf](notes/centroids.pdf)
- [notes/maximum-selectors.md](notes/maximum-selectors.md)
- [notes/maximum-selectors.pdf](notes/maximum-selectors.pdf)
- [notes/threshold_scan.py](notes/threshold_scan.py)

[Source for the question](https://arxiv.org/html/2306.03312)

[Return to the problem index](../../README.md)
