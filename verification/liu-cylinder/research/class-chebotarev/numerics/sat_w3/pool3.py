"""Generic throttled pool: launch a job only while fewer than LIMIT of our solver processes run.
usage: python pool3.py LIMIT JOBFILE   (JOBFILE lines: 'NAME script.py arg1 arg2 ...'; timeout = 3rd arg? no: OUTER = 4000 s)"""
import sys, os, subprocess, threading, time
here = os.path.dirname(os.path.abspath(__file__))
LIMIT = int(sys.argv[1]); TO = '3400'
jobs = [l.split() for l in open(sys.argv[2]) if l.strip() and not l.startswith('#')]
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
            name, script, args = j[0], j[1], j[2:]
            f = open(os.path.join(here, 'logs', name + '.log'), 'w')
            p = subprocess.Popen([sys.executable, os.path.join(here, script)] + args,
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
