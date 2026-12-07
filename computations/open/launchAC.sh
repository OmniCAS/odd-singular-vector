#!/bin/bash
# rerun tasks A (osp) and C (G3, F4) on the build server
cd "$(dirname "$0")"
O="${OUT:?set OUT to an absolute output directory}"
mkdir -p "$O"
for mn in "4 1" "3 2" "6 1" "4 2" "5 2" "3 3" "6 2"; do
  set -- $mn
  (nohup bash -c "nice -n 10 python3 taskA.py $O $1 $2 > $O/taskA_$1_$2.log 2>&1" > /dev/null 2>&1 &)
done
for k in G3 F4; do
  (nohup bash -c "nice -n 10 python3 taskC.py $k --budget 7200 --json $O/taskC_$k.json > $O/taskC_$k.log 2>&1" > /dev/null 2>&1 &)
done
