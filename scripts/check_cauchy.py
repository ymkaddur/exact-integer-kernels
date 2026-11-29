"""Enumerate every vector of weight at most two over four coordinates in F_11."""
from itertools import combinations, product

def check():
    prime = 11
    positions = range(4)
    points = range(4, 10)
    response = {}
    for weight in range(3):
        for indices in combinations(positions, weight):
            for values in product(range(1, prime), repeat=weight):
                sparse = tuple(zip(indices, values))
                response[sparse] = tuple(
                    sum(value * pow(x - index, -1, prime) for index, value in sparse) % prime
                    for x in points
                )
    assert len(response) == 641
    codes = list(response.values())
    distance = min(sum(a != b for a, b in zip(left, right))
                   for left, right in combinations(codes, 2))
    assert distance == 3
    assert len({code[:3] for code in codes}) < len(codes)
    return len(codes), distance

if __name__ == "__main__":
    print("words, minimum distance:", check())
