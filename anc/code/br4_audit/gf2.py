"""Binary column vectors represented by nonnegative Python integers."""


def support(row):
    while row:
        bit = row & -row
        yield bit.bit_length() - 1
        row -= bit


def apply(row, columns):
    result = 0
    for i in support(row):
        result ^= columns[i]
    return result


class Echelon:
    def __init__(self):
        self.rows = {}
        self.queue = []

    def insert(self, row):
        while row:
            column = row.bit_length() - 1
            if column not in self.rows:
                self.rows[column] = row
                self.queue.append(row)
                return
            row ^= self.rows[column]

    def quotient(self, width):
        kept = []
        images = []
        for i in range(width):
            if i in self.rows:
                images.append(apply(self.rows[i] ^ (1 << i), images))
            else:
                images.append(1 << len(kept))
                kept.append(i)
        return kept, images


def orbit(rows, maps):
    space = Echelon()
    for row in rows:
        space.insert(row)
    for row in space.queue:
        for columns in maps:
            space.insert(apply(row, columns))
    return space
