# Replaying the proof

This directory is the computational appendix to *The order of the six-generator free Burnside group of exponent four*. The mathematical argument, including the proof of the cubic criterion, is in the paper. The two main programs are independent and take no input files or proposed dimensions.

## Both bounds

In this directory, with Python 3.12 and GNU C++17 available, run

```sh
python3 replay.py
```

This builds in a fresh temporary directory, runs both programs and compares the resulting transcripts with the copies in `logs/`. It also checks column counts, nullities, the enumeration of the initial power words, interval coverage and the conversion between central series. The final message confirms that both replays match. No package installation or network connection is needed. The temporary directory must allow local executables.

On the research host, a typical single-process run of the Python program took about a minute. The C++ calculation took about six minutes. Peak resident memory for each of the two programs was below 1 GiB in the ordinary optimized builds. Resources vary with hardware, Python version and compiler. Allow at least 2 GiB of available memory.

## Separate calculations

```sh
python3 upper.py
g++ -O3 -std=c++17 lower.cpp -o lower
./lower
```

Both programs must exit successfully. The full reference outputs are `logs/upper.txt` and `logs/lower.txt`. The optional `-march=native` flag in the C++ source comment is unnecessary.

- `upper.py` implements Sections 3–4. The first table works in the exponent-two filtration. In the second table `other` is a redundant spanning count for the preceding weight. Only `deep` adds to the running bound. The last zero forces termination using Section 2.
- `lower.cpp` implements Sections 5–7. The sample words generate candidate multiplication data. The checker tests the required properties of the entire table. Independent group-word evaluation and binary elimination give ranks on disjoint intervals. Only the checked ranks and the abelianization contribute to the lower bound.
- `python3 replay.py --logs-only` checks the numerical joins without performing either mathematical computation.

## Checksums

SHA-256 for the proof programs, using LF line endings, is recorded below. These identify the source texts and do not stand in for checking the mathematics.

```text
5b065078733d826d3ef0a5e8955da13ae90f5e845a540269e58f6a9374f6be9b  upper.py
80b944bc7131b189bb20f867c79f8f5fd076e5bc143906636acfa01a8f2c8369  lower.cpp
```
