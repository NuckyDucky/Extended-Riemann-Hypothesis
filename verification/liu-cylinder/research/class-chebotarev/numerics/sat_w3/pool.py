"""Run many (mix, solver) jobs with bounded concurrency.  usage: python pool.py WORKERS TIMEOUT_S JOBFILE
JOBFILE: lines 'W counts solver [extra args]'."""
import sys, os, subprocess, threading, time
here = os.path.dirname(os.path.abspath(__file__))
K = int(sys.argv[1]); TO = sys.argv[2]
jobs = [l.split() for l in open(sys.argv[3]) if l.strip() and not l.startswith('#')]
lock = threading.Lock()
idx = [0]
def worker():
    while True:
        with lock:
            if idx[0] >= len(jobs):
                return
            j = jobs[idx[0]]; idx[0] += 1
        W, counts, solver = j[:3]
        extra = j[3:]
        name = f"w{W}_{counts.replace(',', '-')}_{solver}" + ''.join('_' + e for e in extra)
        with open(os.path.join(here, 'logs', name + '.log'), 'w') as f:
            try:
                subprocess.run([sys.executable, os.path.join(here, 'run.py'), W, counts, TO, solver] + extra,
                               stdout=f, stderr=subprocess.STDOUT, timeout=float(TO) + 600)
            except subprocess.TimeoutExpired:
                f.write('OUTER TIMEOUT\n')
        print(time.strftime('%H:%M:%S'), 'done', name, flush=True)
ts = [threading.Thread(target=worker) for _ in range(K)]
for t in ts: t.start()
for t in ts: t.join()
print('ALL DONE', flush=True)
