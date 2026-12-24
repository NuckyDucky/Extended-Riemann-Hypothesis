"""Enforce wall-clock limits on CaDiCaL jobs started before the conf_budget fix (their timer could not fire).
Kills run.py/ansatz.py cadical processes older than TO+60 s and appends an UNKNOWN record to the job log."""
import subprocess, json, time, os, re, datetime
here = os.path.dirname(os.path.abspath(__file__))
PS = r"""Get-CimInstance Win32_Process -Filter "Name='python3.11.exe'" | Where-Object { $_.CommandLine -match 'run\.py .* cadical' } | ForEach-Object { '{0}|{1}|{2}' -f $_.ProcessId, $_.CreationDate.ToString('o'), $_.CommandLine }"""
def logname(args):
    if args[0].endswith('ansatz.py'):
        return None
    W, counts, TO, solver = args[1:5]; extra = args[5:]
    if W == '2':
        return f"w{W}_{counts.replace(',', '-')}_{solver}" + ''.join('_' + e for e in extra)
    return f"w{W}_{counts.replace(',', '-')}_{solver}" + ''.join('_' + e.replace('=', '') for e in extra)
while True:
    try:
        out = subprocess.run(['powershell', '-NoProfile', '-Command', PS], capture_output=True, text=True, timeout=120).stdout
    except Exception:
        out = ''
    for line in out.splitlines():
        try:
            pid, created, cmd = line.split('|', 2)
            args = re.findall(r'\S+', cmd.split('python.exe', 1)[-1].replace('"', ''))
            args = [a for a in args if not a.startswith('-')]
            script = os.path.basename(args[0]); TO = float(args[3] if script == 'run.py' else args[3])
            age = (datetime.datetime.now(datetime.timezone.utc) - datetime.datetime.fromisoformat(created).astimezone(datetime.timezone.utc)).total_seconds()
            if age > TO + 60:
                subprocess.run(['taskkill', '/PID', pid, '/F'], capture_output=True)
                name = logname([script] + args[1:]) if script == 'run.py' else 'ansatz_' + args[2]
                rec = {'result': 'UNKNOWN', 'solve_s': round(age, 1), 'note': 'killed at wall-clock limit by reaper.py (old timer bug)'}
                with open(os.path.join(here, 'logs', name + '.log'), 'a') as f:
                    f.write(repr(rec) + '\n')
                print(time.strftime('%H:%M:%S'), 'reaped', pid, name, round(age), flush=True)
        except Exception as e:
            print('err', e, line[:200], flush=True)
    time.sleep(30)
