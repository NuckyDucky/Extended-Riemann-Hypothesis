@echo off
setlocal
where py.exe >nul 2>nul
if errorlevel 1 (
    python.exe -X utf8 "%~dp0replay_local.py" %*
) else (
    py.exe -3 -X utf8 "%~dp0replay_local.py" %*
)
set "result=%errorlevel%"
if not "%result%"=="0" echo Local replay incomplete. See the reported log directory.
if "%~1"=="" pause
exit /b %result%
