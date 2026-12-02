"""Count rooted walks directly and, independently, their square-symmetry orbits."""
from argparse import ArgumentParser
from collections import Counter

DIRECTIONS = ((1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1))
SYMMETRIES = [bytes.maketrans(bytes(range(8)), bytes((shift + sign * i) % 8 for i in range(8)))
              for shift in range(0, 8, 2) for sign in (1, -1)]


def enumerate_walks(max_length):
    total, shapes = Counter(), Counter()
    visited = {(0, 0)}

    def visit(x, y, word, diagonal):
        length = len(word)
        key = (length - diagonal, diagonal)
        total[key] += 1
        if all(word <= word.translate(symmetry) for symmetry in SYMMETRIES):
            shapes[key] += 1
        if length == max_length:
            return
        for direction, (dx, dy) in enumerate(DIRECTIONS):
            point = (x + dx, y + dy)
            if point not in visited:
                visited.add(point)
                visit(*point, word + bytes([direction]), diagonal + direction % 2)
                visited.remove(point)

    visit(0, 0, b'', 0)
    for (axial, diagonal), number in total.items():
        correction = 7 if axial + diagonal == 0 else 4 if min(axial, diagonal) == 0 else 0
        assert 8 * shapes[axial, diagonal] == number + correction
    return total, shapes


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--max-length', default=6, type=int)
    length = parser.parse_args().max_length
    if length < 0:
        parser.error('max-length must be nonnegative')
    total, shapes = enumerate_walks(length)
    print('steps | rooted counts by number of diagonals | symmetry classes')
    for k in range(length + 1):
        print(k, [total[k-j, j] for j in range(k+1)], [shapes[k-j, j] for j in range(k+1)], sep=' | ')
