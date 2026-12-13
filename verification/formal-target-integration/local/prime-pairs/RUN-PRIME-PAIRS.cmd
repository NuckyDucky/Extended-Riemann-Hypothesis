@echo off
setlocal
set "PYTHONOPTIMIZE="
set "PYTHONDONTWRITEBYTECODE=1"
set "ERHPY=%USERPROFILE%\.cache\codex-runtimes\codex-primary-runtime\dependencies\python\python.exe"
if exist "%ERHPY%" (
    "%ERHPY%" -X utf8 -u "%~dp0replay_local.py" %*
) else (
    where py.exe >nul 2>nul
    if errorlevel 1 (
        python.exe -X utf8 -u "%~dp0replay_local.py" %*
    ) else (
        py.exe -3 -X utf8 -u "%~dp0replay_local.py" %*
    )
)
set "result=%errorlevel%"
if not "%result%"=="0" echo Local replay incomplete. Check the error or the reported logs.
if "%~1"=="" pause
exit /b %result%
