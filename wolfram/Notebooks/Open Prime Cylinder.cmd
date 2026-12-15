@echo off
setlocal
set "file=%~dp0PrimeCylinder.nb"
if not exist "%file%" exit /b 2
set "player=%ProgramFiles%\Wolfram Research\Wolfram Engine\15.0\WolframPlayer.exe"
if /i "%~1"=="--check" (
  if not exist "%player%" exit /b 3
  echo Found notebook and Wolfram Player 15.
  exit /b 0
)
if exist "%player%" (
  start "" "%player%" "%file%"
) else (
  start "" "%file%"
)
