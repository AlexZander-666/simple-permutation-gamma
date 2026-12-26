# Finite examples

In this directory, run the following commands with Python 3.12, Bash and a C++17 compiler.

~~~bash
set -eu
sha256sum -c --quiet files.sha256
python3 -IB first_check.py > first.actual
cmp first.actual first_check.log
python3 -IB positive.py > positive.actual
cmp positive.actual positive.log
bash run3.sh > layer3.actual
cmp layer3.actual layer3.log
python3 -IB crosscheck.py > crosscheck.actual
cmp crosscheck.actual crosscheck.log
~~~

The two polynomial algorithms use matrix counting followed by series reversion and the recurrence in the paper, respectively. The full labelling comparison on raw permutations runs through length nine. At length fourteen the four-letter enumeration tests the labels arriving in row three. It does not enumerate all permutations of length fourteen. The formulas for all lengths are proved separately in the paper.

由 Bowen Zuo 提供思路、决策和方法，AI 负责撰写代码等工作。
