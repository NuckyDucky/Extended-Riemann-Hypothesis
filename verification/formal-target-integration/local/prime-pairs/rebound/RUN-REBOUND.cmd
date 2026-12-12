@echo off
setlocal
pushd "%~dp0"
if not exist results mkdir results
pushd results
node.exe ..\late-search.cjs late.bin > search.json
if errorlevel 1 goto fail
node.exe ..\enclose.cjs late.bin > enclosure.json
if errorlevel 1 goto fail
node.exe ..\profile.cjs late.bin > profile.json
if errorlevel 1 goto fail
if exist "%ProgramFiles%\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat" call "%ProgramFiles%\Microsoft Visual Studio\2022\Community\VC\Auxiliary\Build\vcvars64.bat" >nul
where cl.exe >nul 2>nul
if errorlevel 1 goto nocpp
cl.exe /nologo /std:c++17 /O2 /openmp /EHsc ..\check-cubic.cpp /Fe:check-cubic.exe
if errorlevel 1 goto fail
check-cubic.exe late.bin > cubic-check.json
if errorlevel 1 goto fail
check-cubic.exe late.bin full > cubic-full.json
if errorlevel 1 goto fail
type cubic-check.json
type cubic-full.json
echo REBOUND_CONFIRMED
goto done
:nocpp
echo The two-form scan and integer enclosure completed. Install the MSVC x64 compiler to run the independent cubic check.
goto fail
:fail
echo Verification incomplete. See the messages above.
if "%~1"=="" pause
exit /b 1
:done
popd
popd
if "%~1"=="" pause
exit /b 0
