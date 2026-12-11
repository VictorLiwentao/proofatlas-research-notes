# 120 · Log-Rank Conjecture in Communication Complexity

**Partial progress** · Theoretical computer science

## Question

Prove that there is a universal constant C >= 1 such that, for every Boolean function f:X x Y -> {-1,1} on finite nonempty sets X,Y, D(f) <= C[log_2 max{2,rank_R(M_f)}]^C, where M_f(x,y)=f(x,y) is its sign communication matrix and D(f) is deterministic two-party communication complexity in bits.

## Progress

Signed rectangle representations give a communication bound when negative overlaps are small. Finding such a representation for every low-rank matrix remains open.

## Research files

- [log-rank/README.md](log-rank/README.md)
- [log-rank/check.py](log-rank/check.py)

[Source for the question](https://arxiv.org/html/1306.1877v2)

[Return to the problem index](../../README.md)
