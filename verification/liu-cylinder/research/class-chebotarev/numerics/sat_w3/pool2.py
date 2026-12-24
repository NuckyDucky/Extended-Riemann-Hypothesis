"""Throttled job pool: launch a job only while fewer than LIMIT python3.11 processes run machine-wide.
usage: python pool2.py LIMIT TIMEOUT_S JOBFILE   (JOBFILE lines: 'W counts solver [extra args]')"""
import sys, os, subprocess, threading, time
here = os.path.dirname(os.path.abspath(__file__))
LIMIT = int(sys.argv[1]); TO = sys.argv[2]
jobs = [l.split() for l in open(sys.argv[3]) if l.strip() and not l.startswith('#')]
lock = threading.Lock()
idx = [0]
def nproc():
    try:
        out = subprocess.run(['powershell', '-NoProfile', '-Command',
                              "(Get-CimInstance Win32_Process -Filter \"Name='python3.11.exe'\" | Where-Object { $_.CommandLine -match 'run\\.py|pin_control|soundness_random|ansatz' } | Measure-Object).Count"],
                             capture_output=True, text=True, timeout=60).stdout
        return int(out.strip().splitlines()[-1])
    except Exception:
        return 10 ** 6
def worker():
    while True:
        with lock:
            if idx[0] >= len(jobs):
                return
            while nproc() >= LIMIT:
                time.sleep(10)
            j = jobs[idx[0]]; idx[0] += 1
            W, counts, solver = j[:3]
            extra = j[3:]
            name = f"w{W}_{counts.replace(',', '-')}_{solver}" + ''.join('_' + e.replace('=', '') for e in extra)
            f = open(os.path.join(here, 'logs', name + '.log'), 'w')
            p = subprocess.Popen([sys.executable, os.path.join(here, 'run.py'), W, counts, TO, solver] + extra,
                                 stdout=f, stderr=subprocess.STDOUT)
            print(time.strftime('%H:%M:%S'), 'start', name, flush=True)
            time.sleep(3)
        try:
            p.wait(timeout=float(TO) + 600)
        except subprocess.TimeoutExpired:
            p.kill(); f.write('OUTER TIMEOUT\n')
        f.close()
        print(time.strftime('%H:%M:%S'), 'done', name, flush=True)
ts = [threading.Thread(target=worker) for _ in range(40)]
for t in ts: t.start()
for t in ts: t.join()
print('ALL DONE', flush=True)
