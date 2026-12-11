# Complete EFX allocations and the order of insertion

For finite goods and agents, write a complete allocation as one bundle per agent. EFX requires each agent to value her own bundle at least as much as any other bundle after deleting any one of its goods, including a good she values at zero. Whether this always exists for arbitrary nonnegative additive valuations remains open in the sources checked on 10 December 2026.

## A reverse step valid for every EFX partition

Suppose a partition of a nonempty set of goods admits an EFX assignment. It has an EFX reassignment from which at least one good can be removed while preserving EFX. This holds for all normalized monotone valuations, including nonadditive ones.

Label each bundle by its current owner. For each agent $i$, let $t_i$ be the maximum of $v_i(B\setminus\{g\})$ over all nonempty bundles $B$ and all $g\in B$. Including the agent's own bundle does not change the EFX test, by monotonicity. Each agent points to the owner of a nonempty bundle that realizes her maximum. This finite directed graph contains a cycle, possibly a self-loop. Rotate the bundles along this cycle so that each cycle agent receives her chosen bundle. A new owner's value is at least $t_i$. All other agents keep their EFX bundles, and the partition itself is unchanged.

For one cycle agent, delete a good attaining the trimmed maximum in her newly assigned bundle. Her remaining utility is $t_i$. Every trimmed target after the deletion is contained in a target trimmed at the same surviving good before the deletion. No observer's trimmed threshold has increased. The new allocation is therefore EFX. The same reasoning allows one such deletion at every cycle vertex, simultaneously or one at a time.

Iterating gives a path from any EFX partition to the empty allocation by EFX bundle reassignments and individual deletions. Reversing gives an adaptive insertion order and EFX reassignments. Finding such a path to a complete allocation without already having one is the missing implication. The fact that the lemma also works for monotone weighted-coverage valuations, where EFX can fail, makes this gap material.

## An instance defeating every individual agent's order

Consider five goods $x,y,a,b,c$ and four agents. The first two have item values $(8,1,2,2,2)$ in that order and the last two have $(1,8,2,2,2)$. Every complete EFX allocation must make both $x$ and $y$ singletons. If another good $h$ shared a bundle with $x$, at least one of the first two agents would lack $x$. Her entire bundle would be worth at most $7$, while removing $h$ from the target would leave value at least $8$. The last two agents force the analogous conclusion for $y$.

Deleting $x$ or $y$ from a complete EFX allocation leaves an empty bundle and four goods distributed among three other bundles. A bundle with two or more goods violates EFX for the empty-bundle owner, whoever that owner is, by strict positivity. Consequently, starting from any EFX partition of the other four goods, no insertion of $x$ or $y$ as the last good can work, even if the algorithm can rematch all agents to bundles. Every agent ranks one of $x,y$ uniquely last, so decreasing order for any single agent fails. The complete allocation $(\{x\},\{a,b\},\{y\},\{c\})$ is EFX. An exhaustive independent check found 24 EFX assignments out of 1,024.

## A maximum-product matching can also fix the wrong owners

Suppose an algorithm initially chooses a matching of agents to single goods maximizing the product of their assigned singleton values. If it is then required to keep those goods with those owners, it can fail even with two agents. Take four goods $A,B,C,D$ and two rows $(3,2,2,2)$ and $(7,5,1,1)$. The unique maximum assigns $A$ to agent 1 and $B$ to agent 2, with product $15$ versus at most $14$ for every other matching. If agent 1 keeps $A$ alone, she compares it to $B,C$ worth $4$ after deleting $D$ from the other bundle. If she receives one or both of $C,D$, agent 2 owns goods worth at most $6$ and objects to leaving $A$ worth $7$ in the other bundle after a deletion. Yet $\{B,C\}$ for agent 1 and $\{A,D\}$ for agent 2 are EFX. This rules out fixing the owners. Allowing unrestricted reassignment of the matched goods is a stronger approach left open by the example.

## Literature and scope

- Three distinct additive valuations suffice for any number of agents. [EFX Exists for Three Types of Agents](https://arxiv.org/abs/2410.13580)
- Four additive agents and at most nine goods admit a complete allocation even for the all-goods deletion convention. [Alkassar, Fouz and Mehlhorn](https://arxiv.org/abs/2608.08590)
- For arbitrary numbers of additive agents and goods, the November 2026 preprint proves complete $\alpha$-EFX for $\alpha\approx0.647799$. [Vishwa Prakash HV](https://arxiv.org/abs/2611.41829)
- The three-agent, eight-good impossibility uses weighted-coverage valuations. [Akrami et al.](https://arxiv.org/abs/2604.18216)
- The impossibility for additive costs concerns chores. [EFX for Additive Chores](https://arxiv.org/abs/2606.08872)
