#!/bin/bash
# task F on the build server: f1, the listings, and the stratifications (G(3) in 4 parts, D(2,1;alpha) for alpha = 2, 5/7,
# F(4) Borel [3] in 3 parts)
cd "$(dirname "$0")"
O="${OUT:?set OUT to an absolute output directory}"
mkdir -p "$O"
(nohup bash -c "nice -n 10 python3 taskF.py f1 > $O/taskF_f1.log 2>&1" > /dev/null 2>&1 &)
for k in G3 F4; do
  (nohup bash -c "nice -n 10 python3 taskF.py list $k > $O/taskF_list_$k.log 2>&1" > /dev/null 2>&1 &)
done
(nohup bash -c "nice -n 10 python3 taskF.py list D21 2 > $O/taskF_list_D21_2.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskF.py list D21 5/7 > $O/taskF_list_D21_5_7.log 2>&1" > /dev/null 2>&1 &)
for i in 0 1 2 3; do
  (nohup bash -c "nice -n 10 python3 taskF.py strat G3 --part $i/4 --budget 7200 --json $O/taskF_G3_p$i.json > $O/taskF_G3_p$i.log 2>&1" > /dev/null 2>&1 &)
done
(nohup bash -c "nice -n 10 python3 taskF.py strat D21 2 --budget 7200 --json $O/taskF_D21_2.json > $O/taskF_D21_2.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskF.py strat D21 5/7 --budget 7200 --json $O/taskF_D21_5_7.json > $O/taskF_D21_5_7.log 2>&1" > /dev/null 2>&1 &)
for i in 0 1 2; do
  (nohup bash -c "nice -n 10 python3 taskF.py strat F4 --borels 3 --part $i/3 --budget 7200 --json $O/taskF_F4_p$i.json > $O/taskF_F4_p$i.log 2>&1" > /dev/null 2>&1 &)
done
