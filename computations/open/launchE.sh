#!/bin/bash
# task E on the build server (background processes, outputs in $OUT)
cd "$(dirname "$0")"
O="${OUT:?set OUT to an absolute output directory}"
mkdir -p "$O"
(nohup bash -c "nice -n 10 python3 taskE.py osp 1 6 > $O/taskE_osp_2_2.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskE.py osp 2 3 > $O/taskE_osp_2_4.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskE.py osp 3 2 > $O/taskE_osp_2_6.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskE.py gl 1 1 3 > $O/taskE_gl_1_1.log 2>&1; nice -n 10 python3 taskE.py gl 2 1 2 > $O/taskE_gl_2_1.log 2>&1; nice -n 10 python3 taskE.py gl 1 2 2 > $O/taskE_gl_1_2.log 2>&1" > /dev/null 2>&1 &)
(nohup bash -c "nice -n 10 python3 taskE.py gl 2 2 1 > $O/taskE_gl_2_2.log 2>&1; nice -n 10 python3 taskE.py gl 3 1 1 > $O/taskE_gl_3_1.log 2>&1" > /dev/null 2>&1 &)
