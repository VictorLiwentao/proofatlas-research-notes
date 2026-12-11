# 421 · Nonrecursive Combinatorial Interpretation of Kazhdan-Lusztig Polynomials

**Experiment** · Algebra, representation & category theory

## Question

For every Coxeter system and u less than or equal to v, construct an explicit finite combinatorial set M(u,v) and statistic s with P_{u,v}(q)=sum over a in M(u,v) of q raised to s(a), without a recursive definition of M.

## Progress

In a four-letter permutation example, two subexpression masks share endpoint and degree while the computed coefficient is one. Counting all such masks overcounts.

Run `python masks.py` with Python 3. For the reduced word (1, 2, 3, 2, 1) of the permutation (4, 2, 3, 1), both masks (0, 1, 0, 1, 0) and (1, 0, 0, 0, 1) reach the identity at the script’s degree 3. Its recursive reference calculation returns coefficient 1 at that degree. Selecting the right masks uniformly over Coxeter systems is the unresolved step.

## Research files

- [masks.py](masks.py)

[Source for the question](https://www.samuelfhopkins.com/OPAC/files/proceedings/brenti.pdf)

[Return to the problem index](../../README.md)
