#!/bin/bash
# launch tasks A and B (osp) on the build server
cd "$(dirname "$0")"
O="${OUT:?set OUT to an absolute output directory}"
mkdir -p "$O"
rm -rf $O/test $O/taskA_* $O/taskB_*
for mn in "4 1" "3 2" "6 1" "4 2" "5 2" "3 3"; do
  set -- $mn
  (nohup bash -c "nice -n 10 python3 taskA.py $O $1 $2 > $O/taskA_$1_$2.log 2>&1; nice -n 10 python3 taskB.py $O $1 $2 > $O/taskB_$1_$2.log 2>&1" > /dev/null 2>&1 &)
done
(nohup bash -c "nice -n 10 python3 taskA.py $O 6 2 > $O/taskA_6_2.log 2>&1" > /dev/null 2>&1 &)
for p in 0 1 2 3; do
  (nohup bash -c "nice -n 10 python3 taskB.py $O 6 2 --part $p/4 > $O/taskB_6_2_p$p.log 2>&1" > /dev/null 2>&1 &)
done
