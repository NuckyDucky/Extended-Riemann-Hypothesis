from pathlib import Path
names=[('FA',287133975),('DA',287133975),('FB',287133995),('DB',287133995),
       ('FTwo',574267970),('DTwo',574267970),('FThree',861401955),('DThree',861401955)]
s="""namespace OrbThetaEval
open OrbThetaFull30
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

theorem cols (xs : List (List ℕ)) (len : xs.length = 16)
    (r : Bool) (t : ℕ) (ht : t ≤ 900000000)
"""
for j in range(16):
 s+=f"    (h{j} : ok {j} t r (xs[{j}]?.getD []) = true)\n"
s+="""
    : Quad.cells xs t (key r) := by
  intro j hj
  have hh : ok j t r (xs[j]?.getD []) = true := by
    have hu : j < 16 := by omega
    interval_cases j <;> assumption
  rw [List.getElem?_eq_getElem hj] at hh
  change ok j t r xs[j] = true at hh
  rw [ok,Bool.and_eq_true,Nat.ble_eq] at hh
  convert sweep_sound r ht j xs[j] hh.1 hh.2 using 1
  funext k
  rw [math_eq,X]
  push_cast
  rw [add_comm (j:ℝ)]

#print axioms cols
"""
for j in range(16):
 args=[f"ok {j} {t} {'true' if k[0]=='F' else 'false'} (Quad.grid{k}[{j}]?.getD [])" for k,t in names]
 s+=f"\ntheorem line{j} :\n    "+" ∧\n    ".join(a+' = true' for a in args)+" := by\n  have h : ("+" &&\n    (".join(args)+")"*len(args)+" = true := by decide +kernel\n  simp only [Bool.and_eq_true] at h\n  exact h\n"
 s+=f"#print axioms line{j}\n"
s+='\ntheorem certified : Cells where\n'
for idx,(key,t) in enumerate(names):
 args=''.join([f" line{j}"+".2"*idx+(".1" if idx<7 else '') for j in range(16)])
 s+='  '+key.lower()+f" := cols Quad.grid{key} rfl {'true' if key[0]=='F' else 'false'} {t} (by decide)"+args+'\n'
s+="""
theorem nodes : Nodes := certified.nodes
#print axioms certified
#print axioms nodes
end OrbThetaEval
"""
Path('GridProof.txt').write_text(s,encoding='utf8')
