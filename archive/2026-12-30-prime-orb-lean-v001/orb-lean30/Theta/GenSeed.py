from pathlib import Path
from math import isqrt
from fractions import Fraction
N=84
B=10**110
L=3141592653589793238462643383279502884197169399375
assert len(str(L))==49
def gen(lower):
 x=0
 a=[]
 for _ in range(N):
  z=(2*B+x)*B
  x=isqrt(z)+int(lower)
  a.append(str(x)+'/'+str(B))
 if lower:
  assert 2-Fraction(x,B)>=(Fraction(L,10**48)/2**(N+1))**2
 else:
  assert 2-Fraction(x,B)<=((Fraction(L+1,10**48)-Fraction(1,4**N))/2**(N+1))**2
 return ',\n   '.join(a)
s=f"""
namespace OrbThetaEval
open Real
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
def piLo : ℝ := {L}/10^48
def piHi : ℝ := {L+1}/10^48

theorem pi_lo : piLo < π := by
  unfold piLo
  pi_lower_bound [
   {gen(True)}]

theorem pi_hi : π < piHi := by
  unfold piHi
  pi_upper_bound [
   {gen(False)}]

theorem a_bounds :
    R A0 ≤ 2*π/√23 ∧ 2*π/√23 ≤ R A0+1/10^46 := by
  have hq : 0 < √(23:ℝ) := by positivity
  have hs : (√(23:ℝ))^2 = 23 := Real.sq_sqrt (by norm_num)
  have ha : R A0 = 13101347027385727772685113367482242767531173191 / 10^46 := by
    norm_num [R,A0,S]
  rw [ha]
  constructor
  · rw [le_div_iff₀ hq]
    refine le_trans (b:=2*piLo) ?_ (by linarith [pi_lo])
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by unfold piLo; positivity)
    rw [mul_pow,hs]
    norm_num [piLo]
  · rw [div_le_iff₀ hq]
    refine le_trans (b:=2*piHi) (by linarith [pi_hi]) ?_
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (by positivity)
    rw [mul_pow,mul_pow,hs]
    norm_num [piHi]

#print axioms pi_lo
#print axioms pi_hi
#print axioms a_bounds
end OrbThetaEval
"""
Path('PiSeed.txt').write_text(s.replace('def pi','noncomputable def pi'),encoding='utf8')
