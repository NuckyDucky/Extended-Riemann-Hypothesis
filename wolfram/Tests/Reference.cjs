// Optional fixture refresh. Only run the math from the inspected December 2 Git blob.
const fs = require("node:fs"), crypto = require("node:crypto"), vm = require("node:vm");
const raw = fs.readFileSync(process.argv[2] || require("node:path").join(__dirname,"../../docs/figures/sextic-cylinder-2026-12-02.html"));
const hash = crypto.createHash("sha1").update("blob " + raw.length + "\0").update(raw).digest("hex");
if(hash !== "8c6962509e831cfc800f04e6fdc0d03571894d7c") throw Error("Reference changed. Inspect before refreshing.");
const html = raw.toString();
const body = html.slice(html.indexOf("const clamp = (x, a, b)"), html.indexOf("const motion = matchMedia",html.indexOf("function volumeAt")));
const rows = vm.runInNewContext(body + `
models.flatMap((m,i) => {
 const {a,b,events,borders}=m;
 const xs = [...new Set([a,b,...events,...borders,...events.map(z=>z+.001),...m.steps.map(s=>s.from+.38*(s.to-s.from)),...(i===2?[829,830]:[])])];
 return xs.flatMap(x=>["weighted","gap"].map(mode=>{
  const t=stateAt(m,x,mode),ph=phaseReadings(t.points),v=boxVolumesAt(m,x);
  const g=greenBlocksAt(m,x,v.above,v.below);
  const box=m.classShell.filter(r=>r.p<x && x<=2*r.p);
  return [i+1,x,mode==="gap"?"Gap":"Weighted",t.step.p,t.step.slots.map(j=>j+1),scoreAt(m.shell,x),t.pose,t.points,t.speeds,
     ph.across,ph.along,[v.above,v.below],[g.inside,g.join],[0,1,2].map(k=>volumeAt(m,x,k,mode)),
     ["baseline","tensor"].map(key=>box.reduce((u,r)=>u+r[key],0))];
 }));
})`, {}, {timeout:5000});
fs.writeFileSync(process.argv[3] || require("node:path").join(__dirname,"../results/Reference.json"),JSON.stringify(rows));
console.log(hash, rows.length, "reference rows");
