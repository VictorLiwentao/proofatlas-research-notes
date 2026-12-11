ProofAtlas #411. Research search, 7 Dec 2026.
Read last-agent.tex or the accompanying PDF for theorems and limits.
To verify all recorded reservation witnesses (Python standard library):
    python3 check-witnesses.py data/*.csv
To reproduce the nonadditive control:
    python3 nonadditive-control.py
To regenerate the profile files on the build platform (g++ with C++20):
    g++ -std=c++20 -O3 unknown-agent.cpp -o search
    ./search 4 10 1200 4112026 > data/four10.csv
    ./search 5 10 600 512026 > data/five10.csv
    ./search 4 11 360 4111126 > data/four11.csv
    ./search 4 10 4000 41510 attack > data/attack410.csv
    ./search 5 10 2200 415510 attack > data/attack510.csv
    ./search 4 11 1400 41511 attack > data/attack411.csv
The last field of each CSV is a partition as a list of integer bit masks. The
previous field contains the known agents' weights row by row. The certificate
checker does not use the C++ enumeration or its Hall test.
Separate continuous-model searches require NumPy and libz3:
    python3 synthesize.py 45 12 411 4000
    python3 synthesize.py 36 24 46 4000
Solver versions and time limits can affect the models returned. The logs
contain the exact, integer-rescaled rows used in the recorded experiment.
Neither solver run exhausted all valuation profiles.
