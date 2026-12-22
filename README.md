# The table of relative cyclic orders in the proof for connectivity at most seven

## Original statement

For each $t$ from $2$ to $6$, identify a cyclic order of the sites $0,1,\dots,t-1$ with its set of consecutive pairs, and let the maps $i\mapsto a+i$ and $i\mapsto a-i$ modulo $t$ act on these sets. Then the words of the table for $t$ sites, namely $01$; $012$; $0123, 0132$; $01234, 01243, 01342, 02413$; and $012345, 012354, 012453, 012543, 013254, 013524, 013542, 014253, 014352, 014523, 015342, 024153$, list each site once, every cyclic order lies in the orbit of one listed word, distinct words have disjoint orbits, and the orbit sizes are the subscripts $1$; $1$; $1, 2$; $1, 5, 5, 1$; and $1, 6, 12, 3, 6, 6, 6, 6, 6, 2, 3, 3$. For $t$ from $3$ to $6$ the subscripts sum to $(t-1)!/2$.

## Source or original work

Xingzhi Zhan, Intersection of a longest path and a longest cycle in a k-connected graph, arXiv preprint 2612.14683, version 1, December 2026. Section 2, table of blue cyclic orders and the paragraph that follows it, page 5.

## Definitions and assumptions

Sites are labelled $0,1,\dots,t-1$ in their order along the red cycle. A blue cyclic order is recorded by its set of unordered consecutive pairs, so reversing a word gives the same order. The symmetries are the rotations $i\mapsto a+i$ and reflections $i\mapsto a-i$ modulo $t$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Intersection of a longest path and a longest cycle in a k-connected graph

https://arxiv.org/pdf/2612.14683v1

File SHA-256: 5fe28b8577a7fba52a5ae5070ace55afef3a0cd71cd6857eb61c60e9961b62af

Section 2, table of blue cyclic orders, page 5

Label the sites $0, 1, \ldots, t-1$ in red order. The table lists the blue orders up to rotations and reflections of the red order. Each subscript gives the number of unoriented labeled orders represented by that entry. $t$ Blue cyclic orders 2 $01_1$ 3 $012_1$ 4 $0123_1$, $0132_2$ 5 $01234_1$, $01243_5$, $01342_5$, $02413_1$ 6 $012345_1$, $012354_6$, $012453_{12}$, $012543_3$, $013254_6$, $013524_6$, $013542_6$, $014253_6$, $014352_6$, $014523_2$, $015342_3$, $024153_3$ Here is a way to check exhaustiveness by hand. A word is read cyclically in either direction. To normalize it, try each starting site, subtract its label modulo $t$, allow either sign for all the labels, and keep the lexicographically least reading. Each displayed word is already its least reading, so different entries have distinct orbits. Its subscript is found by applying $i \mapsto a + i$ and $i \mapsto a - i$ and counting distinct edge sets. For example, the blue order $013524$ has just one pair of consecutive sites in common with the red order, namely $01$, and its only nonidentity symmetry is $i \mapsto 1 - i$, giving $12/2 = 6$ orders. For each $t \ge 3$ the subscripts sum to $(t-1)!/2$, as required.
