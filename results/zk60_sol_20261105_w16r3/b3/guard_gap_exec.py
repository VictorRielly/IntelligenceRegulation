#!/usr/bin/env python3
"""Reserve a ten-second quiet gap inside the guard's heavy lock, then exec."""
import os
import sys
import time

assert os.environ.get('ZK60_GUARD_RUN_ID') and os.environ.get('ZK60_GUARD_JOB')
assert 'heavy' in os.environ.get('ZK60_GUARD_HELD_LOCKS','').split(',')
assert len(sys.argv)>1,'native leaf command required'
print('B1 guard gap: heavy lock held; 10 seconds before native leaf (excluded from native clocks)',flush=True)
time.sleep(10)
os.execvp(sys.argv[1],sys.argv[1:])
