"""Release cold pages of this session's own new Wolfram child after its import.
No service, registry, other process, proof, or system-wide memory settings are changed.
"""
import ctypes as c, subprocess
from pathlib import Path
def trim_child(proc,pid):
    if not isinstance(pid,int) or pid<1 or proc.poll() is not None:return False
    api=c.WinDLL("kernel32",use_last_error=True)
    api.OpenProcess.restype=c.c_void_p
    h=c.c_void_p(api.OpenProcess(0x1000|0x0100,False,pid))
    if not h:return False
    try:
        buf=c.create_unicode_buffer(4096)
        length=c.c_ulong(len(buf))
        if not api.QueryFullProcessImageNameW(h,0,buf,c.byref(length)):return False
        exe=Path(buf.value)
        if exe.name.lower()!='wolfram.exe' or not exe.is_relative_to(Path(r"C:\Program Files\Wolfram Research\Wolfram Engine\15.0")):return False
        # Check direct parent while keeping the handle to the original process.
        parent=subprocess.check_output(["powershell.exe","-NoProfile","-NonInteractive","-Command",
             f'(Get-CimInstance Win32_Process -Filter "ProcessId={pid}").ParentProcessId'],
             timeout=8,creationflags=subprocess.CREATE_NO_WINDOW,text=True).strip()
        if parent!=str(proc.pid) or proc.poll() is not None:return False
        return bool(c.WinDLL("psapi").EmptyWorkingSet(h))
    finally:api.CloseHandle(h)
