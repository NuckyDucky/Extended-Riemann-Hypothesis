(* Independent experiment. New process; do not alter LeanLink or Lean. *)
plan=Import[Last[$ScriptCommandLine],"RawJSON"];
out=plan["output"];
name="FieldTarget.FiniteGrid.supplied_erh";
result=<|"status"->"STARTED","target"->name,"LeanLinkVersion"->"1.2.15","IndependentTypeTheoryVerified"->False|>;
write[]:=Export[FileNameJoin[{out,"typetheory-result.json"}],result,"RawJSON"];
stop[tag_,msg_]:=(AssociateTo[result,{"status"->tag,"detail"->msg}];write[];Print[tag,": ",msg];Exit[1]);
write[];
If[Quiet[Check[PacletObject["Wolfram/LeanLink"]["Version"],$Failed]]=!="1.2.15",stop["WRONG_LEANLINK","Keep the working 1.2.15 paclet; do not upgrade."]];
Needs["Wolfram`LeanLink`"];
ver=Quiet[Check[PacletObject["WolframInstitute/TypeTheory"]["Version"],$Failed]];
If[!StringQ[ver],stop["TYPE_THEORY_NOT_INSTALLED","Install the WolframInstitute/TypeTheory paclet separately. No changes to Lean are needed."]];
parts=StringSplit[ver,"."];
If[Length[parts]<2||!AllTrue[parts,StringMatchQ[#,DigitCharacter..]&],stop["VERSION_UNKNOWN",ver]];
v=FromDigits/@parts;
If[!TrueQ[v[[1]]>0||v[[2]]>=24],stop["TYPE_THEORY_TOO_OLD","Need TypeTheory >=0.24 to avoid opaque-definition fallback to axioms."]];
AssociateTo[result,"TypeTheoryVersion"->ver];write[];
Needs["WolframInstitute`TypeTheory`"];
Print["TypeTheory version: ",ver];
(* Small independent smoke test before attempting the large closure. *)
smoke=Wolfram`LeanLink`LeanImportString["theorem erhWolframSmoke (n : Nat) : n = n := rfl"];
If[Head[smoke]=!=Wolfram`LeanLink`LeanEnvironment,stop["SMOKE_IMPORT_FAILED","Small Lean source did not import."]];
smokeTT=Wolfram`LeanLink`LeanToTypeTheory[smoke,"erhWolframSmoke"];
If[Head[smokeTT]=!=WolframInstitute`TypeTheory`TypeTheoryEnvironment,
 Export[FileNameJoin[{out,"typetheory-smoke.txt"}],ToString[smokeTT,InputForm],"Text"];
 stop["SMOKE_TYPE_THEORY_FAILED","See typetheory-smoke.txt"]];
Wolfram`LeanLink`LeanFreeEnvironment[smoke];Clear[smokeTT,smoke];
AssociateTo[result,"SmokePassed"->True];write[];Print["TYPE_THEORY_SMOKE_PASS"];
Print["Importing authenticated root from short-path project..."];
env=Wolfram`LeanLink`LeanImport["FiniteGridERH","ProjectDir"->plan["project"],"Filter"->name];
If[Head[env]=!=Wolfram`LeanLink`LeanEnvironment||!MemberQ[Keys[env],name],stop["ROOT_IMPORT_FAILED","Cannot find the authenticated theorem."]];
term=env[name];allow={"Classical.choice","Quot.sound","propext"};
If[term["Module"]=!="FiniteGridERH"||term["TypeForm"]=!="ExtendedRiemannHypothesis.Statement"||Sort[term["Axioms"]]=!=Sort[allow],stop["ROOT_IDENTITY_FAILED","Unexpected module, type or axiom list."]];
archive=Import[plan["archive"],"WXF"];
If[!AssociationQ[archive]||archive["Type"]=!=term["Type"]||archive["Term"]=!=term["Term"],stop["ROOT_TERM_MISMATCH","The current imported root expression differs from the saved WXF."]];
AssociateTo[result,"status"->"ATTEMPTING_FULL_CLOSURE"];write[];
Print["TYPE_THEORY_FULL_CLOSURE_START (no Lean upgrade, no axiomatized shortcuts)"];
{elapsed,tt}=AbsoluteTiming[CheckAbort[MemoryConstrained[Wolfram`LeanLink`LeanToTypeTheory[env,name],16*1024^3,$Aborted],$Aborted]];
AssociateTo[result,"seconds"->elapsed];write[];
If[Head[tt]=!=WolframInstitute`TypeTheory`TypeTheoryEnvironment,
 Export[FileNameJoin[{out,"typetheory-failure.txt"}],ToString[Short[tt,25],InputForm],"Text"];
 stop["NOT_ACCEPTED","Independent import returned a failure/abort or unexpected result. See typetheory-failure.txt."]];
(* The documented result is a checked TypeTheoryEnvironment. Additionally inspect the actual target and axioms. *)
entry=tt[name];
ax=Information[tt,"Axioms"];
kinds=Information[tt,"Kinds"];
Export[FileNameJoin[{out,"typetheory-inspection.txt"}],ToString[<|"Target"->entry,"Axioms"->ax,"Kinds"->kinds|>,InputForm],"Text"];
If[Head[entry]=!=WolframInstitute`TypeTheory`TypeTheoryTheorem,
 stop["TARGET_NOT_CONFIRMED","TypeTheory returned an environment but the root theorem entry could not be confirmed."]];
(* Require the same three named axioms. Unknown representations are inconclusive, not a pass. *)
axNames=If[ListQ[ax],(If[StringQ[#],#,ToString[#,InputForm]]& /@ax),$Failed];
If[!ListQ[axNames]||Sort[axNames]=!=Sort[allow],
 stop["AXIOMS_NOT_CONFIRMED","Check typetheory-inspection.txt. No independent success claimed."]];
AssociateTo[result,{"status"->"TYPE_THEORY_ACCEPTED","IndependentTypeTheoryVerified"->True,"axioms"->axNames,"RootTheoremPresent"->True}];write[];
Print["TYPE_THEORY_ACCEPTED: ",name];
Wolfram`LeanLink`LeanFreeEnvironment[env];Exit[0];
