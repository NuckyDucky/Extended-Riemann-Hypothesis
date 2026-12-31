from pathlib import Path
import re,csv,hashlib
work=Path('../..')
pub=work/'orb-integrated30/complete/research'
srcs=list((pub/'33109f93cfcc/verification/prime-orb-phase2').rglob('*.lean'))+list((pub/'bf12ff6c0129/verification/liu-cylinder/research/prime-orb').rglob('*.lean'))
other=list((work/'orb-phase2-29').rglob('*.lean'))
files={p.stem:p for p in other+srcs}
def names(p):
 return re.findall(r'^(?:noncomputable )?(?:theorem|lemma|def|structure|abbrev) ([^ :(\n]+)',p.read_text('utf8'),re.M)
if __name__=='__main__':
 for k,p in sorted(files.items()):
  if re.search(r'Box|Unequal|Strip|Pivot|OrbMatching|OrbDense|Grid|DirectPair|OrbFour|Energy|Opposite|Equal|Rectangle|Linear|Cycle|Rank|Contraction|Web|Equivalent|Budget|Descent|Simultaneous|Select|Mask|Square|Height|Patch',k):
   print(k,*names(p))
