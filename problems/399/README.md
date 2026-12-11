# 399 · Trifference Problem: Exponential Rate of Ternary Perfect 3-Hash Codes

**Partial progress** · Theoretical computer science

## Question

For n>=1 let T(n) be the largest cardinality of a set C subset {0,1,2}^n such that every three distinct words x,y,z in C have some coordinate i with {x_i,y_i,z_i}={0,1,2}. Determine R_3 = limsup as n tends to infinity of log_2(T(n))/n by proving matching asymptotic lower and upper bounds. Resolution requires identifying the value of R_3, not merely improving one side, computing finitely many T(n), or restating this variational definition. Codes are unrestricted, not necessarily linear. The chosen entity is the classical ternary k=3 problem, not the simultaneous determination of every perfect k-hash rate.

## Progress

A lower bound on the number of Sherali–Adams rounds limits the box-counting approach. The optimal trifference rate remains unknown.

## Research files

- [notes/box-relaxation.md](notes/box-relaxation.md)
- [notes/box-relaxation.pdf](notes/box-relaxation.pdf)

[Source for the question](https://arxiv.org/pdf/1805.04151v1)

[Return to the problem index](../../README.md)
