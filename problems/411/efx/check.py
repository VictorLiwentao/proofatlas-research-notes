"""Exhaustively check the four-agent forward-order obstruction."""
from itertools import product, permutations

VALUES = ((8, 1, 2, 2, 2), (8, 1, 2, 2, 2), (1, 8, 2, 2, 2), (1, 8, 2, 2, 2))


def efx(bundles, profile=VALUES):
    for agent, values in enumerate(profile):
        own = sum(values[g] for g in bundles[agent])
        for j, other in enumerate(bundles):
            if j == agent:
                continue
            total = sum(values[g] for g in other)
            if any(own < total - values[g] for g in other):
                return False
    return True


def all_allocations():
    for owners in product(range(4), repeat=5):
        yield tuple(tuple(g for g, owner in enumerate(owners) if owner == i) for i in range(4))


def delete_good(bundles, removed):
    return tuple(tuple(g for g in bundle if g != removed) for bundle in bundles)


def check_reverse_step(bundles):
    agents = range(len(bundles))
    nonempty = [j for j in agents if bundles[j]]
    if not nonempty:
        return
    new = list(bundles)
    arrows = {}
    for i in agents:
        def trimmed(j):
            return sum(VALUES[i][g] for g in bundles[j]) - min(VALUES[i][g] for g in bundles[j])
        arrows[i] = max(nonempty, key=trimmed)
    path = []
    j = 0
    while j not in path:
        path.append(j)
        j = arrows[j]
    cycle = path[path.index(j):]
    for i in cycle:
        new[i] = bundles[arrows[i]]
    assert efx(new)
    for i in cycle:
        smallest = min(new[i], key=lambda g: VALUES[i][g])
        new[i] = tuple(g for g in new[i] if g != smallest)
    assert efx(new)
    check_reverse_step(new)


if __name__ == '__main__':
    complete = [bundles for bundles in all_allocations() if efx(bundles)]
    assert complete
    for bundles in complete:
        assert all(len(bundle) == 1 for bundle in bundles if 0 in bundle or 1 in bundle)
        for last in (0, 1):
            reduced = delete_good(bundles, last)
            assert not any(efx(reassignment) for reassignment in permutations(reduced))
        check_reverse_step(bundles)
    print(f'{len(complete)} of {4**5} labelled allocations are EFX.')
    print('No complete EFX partition admits deletion of x or y followed by an EFX rematching.')
    print('Reverse-cycle deletion terminates at the empty partition from every complete EFX allocation.')

    second_profile = ((3, 2, 2, 2), (7, 5, 1, 1))
    products = {
        pair: second_profile[0][pair[0]] * second_profile[1][pair[1]]
        for pair in permutations(range(4), 2)
    }
    assert [pair for pair, value in products.items() if value == max(products.values())] == [(0, 1)]
    for goods in product(range(2), repeat=2):
        owners = (0, 1) + goods
        bundles = tuple(tuple(g for g, owner in enumerate(owners) if owner == i) for i in range(2))
        assert not efx(bundles, second_profile)
    assert efx(((1, 2), (0, 3)), second_profile)
    print('The unique maximum-product singleton matching has no extension with its original owners.')
