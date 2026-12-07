#!/bin/bash
# task D on the build server (background processes, outputs in $OUT)
cd "$(dirname "$0")"
O="${OUT:?set OUT to an absolute output directory}"
mkdir -p "$O"
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 0:7:2 --budget 20000 > $O/taskD_sym_p0.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 1:7:2 --budget 20000 > $O/taskD_sym_p1.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 0:6:2 --budget 20000 > $O/taskD_sym_p2.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 2:7:2,3:4:1 --budget 20000 > $O/taskD_sym_p3.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 0:5:2,3:5:3 --budget 20000 > $O/taskD_sym_p4.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 1:6:2,3:6:3 --budget 20000 > $O/taskD_sym_p5.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 0:7:1,1:7:3,2:6:1,2:6:3,3:4:3 --budget 20000 > $O/taskD_sym_p6.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 3:7:2,2:7:1,1:5:1,2:4:1 --budget 20000 > $O/taskD_sym_p7.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 0:4:2,0:5:1,1:6:3,0:4:3 --budget 20000 > $O/taskD_sym_p8.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 2:6:2,3:5:2,3:7:1,1:4:1,2:5:3 --budget 20000 > $O/taskD_sym_p9.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 1:5:2,2:4:2,0:4:1,3:7:3,1:4:3 --budget 20000 > $O/taskD_sym_p10.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 3:6:2,2:5:2,0:6:3,0:5:3,1:5:3 --budget 20000 > $O/taskD_sym_p11.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 1:4:2,0:7:3,1:6:1,2:7:3,2:5:1 --budget 20000 > $O/taskD_sym_p12.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskD.py sym 4 --only 1:7:1,0:6:1,3:4:2,3:6:1,3:5:1,2:4:3 --budget 20000 > $O/taskD_sym_p13.log 2>&1" > /dev/null 2>&1 &)
