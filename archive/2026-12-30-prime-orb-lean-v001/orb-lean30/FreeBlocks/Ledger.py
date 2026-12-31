from pathlib import Path
import csv,json,re,hashlib
src=list(csv.DictReader(Path("../Automorphic/Results.tsv").read_text('utf8').splitlines(),delimiter="\t"))
results=json.load(open("Results.json"))
headers=['Number','Label','Source','First','Last','Page','Scope','Evidence','StatementSHA','Module','SourceSHA256','Check','Exit','Prior changes and open inputs']
records=[]
def add(num,mod,names,note):
 row=next(s for s in src if s["Number"]==num)
 d=next((s for s in results if s["module"]==mod),None)
 if not d:return
 text=Path(d['file']).read_text('utf8')
 assert d["sha256"]==hashlib.sha256(Path(d['file']).read_bytes()).hexdigest()
 names=names.split()
 assert all(n in d["reports"] for n in names),set(names)-set(d["reports"])
 space=[]
 lines=[]
 for i,l in enumerate(text.splitlines(),1):
  if l.startswith("namespace "):space.append(l.split()[1])
  if l.startswith("end ") and space and l.split()[1]==space[-1]:space.pop()
  m=re.match(r"^theorem (\w+)",l)
  if m:
   n='.'.join(space+[m.group(1)])
   if n in names:lines.append(n+":"+str(i))
 assert len(lines)==len(names),(names,lines)
 records.append(dict(row,Scope="Conditional",Evidence=", ".join(lines),Module=mod,SourceSHA256=d["sha256"],Check=d["log"],Exit=d["exit"],**{'Prior changes and open inputs':note}))
add("50.1","FreeBudget","OrbFree.probe_cost OrbFree.Window.lower OrbFree.flat_ok OrbFree.upper OrbFree.lower OrbFree.block","Uniform for every K. Requires two moment inequalities and a bounded-frequency subset with appreciable total amplitude.")
add("50.1","Applications","OrbFree.invert OrbFree.logistic_count OrbFree.logistic_block","Exact logit frequencies. Derives hit subset from a fixed nonzero signal in radius 1/sqrt M and a sufficiently large block. Retains the two moments.")
add("50.1","Moments","OrbMoment.logistic_kernel OrbMoment.upper_moments OrbMoment.moments OrbMoment.signal OrbMoment.uniform_free","Derives the moments and nonzero signal, and bounds the actual complex infimum for every K from the shifted spectral model. Needs the analytic corrected expansion with uniform error 1/M, one positive multiplicity and the spectral gap and local count in Spectrum.")
add("50.2","Applications","OrbProfile.gap OrbProfile.plateau OrbProfile.major OrbProfile.profile OrbProfile.profile_upper OrbProfile.isolated OrbProfile.near OrbProfile.rational_decay","Uniform rapid remainder, pointwise logarithmic upper bound and near-zero lower bound. Needs the contour, square and high-power inputs and a spectral gap and count. Does not formalize the cubic Mellin and prime estimates.")
add("50.3","Applications","GrandRH.JointPrice.finite_dual GrandRH.BoxRounding.roundDown OrbTwo.fractional OrbTwo.select OrbTwo.dual_price OrbTwo.bound_edge OrbTwo.local_dual OrbTwo.lower_window OrbTwo.disk OrbTwo.upper_window OrbTwo.best","Finite local dual with terminal term. Whole-subset construction using separation and original-coordinate rounding. Requires discarded-tail and spline estimates, prime library with transformed support and cost bounds on unions. Empty case treated by universal lower bound.")
add("50.3","Moments","OrbMoment.support_from_moment","Paired orientations give the directional support bound from a quadratic moment and perturbation bounds. The mesh, trigonometric estimates and actual prime supply remain.")
add("50.4","Applications","OrbJoint.hit_count OrbJoint.Data.sample OrbJoint.Data.central OrbJoint.Data.necessity OrbJoint.Data.sufficiency OrbJoint.Data.joint_series OrbJoint.Data.quantile_bound OrbJoint.Data.aggregate OrbJoint.Data.library_build OrbJoint.Data.from_bins OrbJoint.quantile_spacing","Both directions for all original finite index sets with mixture midpoint frequencies. Needs the matching transfer, central signal, off-line peak, triple libraries and bin inequalities. CL is a proposition with these implications.")
add("50.4","Moments","OrbMoment.one_mode OrbMoment.bin_sum OrbMoment.bin_readings","Bound for a single frequency bin from actual sinc terms, spacing and absolute approximation error. No formal global assembly to the precise weighted bin hypothesis of from_bins.")
with open('Coverage.tsv','w',newline='',encoding='utf8') as f:
 w=csv.DictWriter(f,headers,delimiter='\t');w.writeheader();w.writerows(records)
print(len(records),'rows')
