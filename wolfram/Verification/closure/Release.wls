(* Independent forward pass. No WXF environment loads or environment exports.
   The reference save key binds the order and inputs, never the verdict. *)
plan = Import[Last[$ScriptCommandLine], "RawJSON"];
If[!AssociationQ[plan] || !BooleanQ[plan["demo"]] || !DirectoryQ[plan["session"]],Exit[2]];
out = plan["output"]; file[s_] := FileNameJoin[{out,s}];
demo = TrueQ[plan["demo"]];
root = If[demo, "checkpointDemo", "FieldTarget.FiniteGrid.supplied_erh"];
label = "OAI.NumberTheory.Transcendence.Tensor.Diagonal.Grammar.Params.label_slack";
began = AbsoluteTime[]; age[] := N[AbsoluteTime[]-began];
sha[path_] := FileHash[path, "SHA256", "HexString"];
publish[path_,data_] := Module[{temp=path<>".tmp"},
 If[!StringQ[Export[temp,data,"RawJSON"]] ||
    !StringQ[RenameFile[temp,path,OverwriteTarget->True]], Print["Write failed ",path];Exit[2]]];
result = <|"target"->root,"pid"->$ProcessID,"IndependentTypeTheoryVerified"->False,
 "demo"->demo,"direct"->True,"startedUTC"->N[UnixTime[]],"batches"->{}|>;
record[state_] := (AssociateTo[result,{"status"->state,"elapsed"->age[],"memory"->MemoryInUse[]}];
 publish[FileNameJoin[{plan["session"],"result.json"}],result];Print[{state,age[],Lookup[result,"done",0]}]);
stop[tag_] := (record[tag];Exit[1]);
record["START"];
Needs["Wolfram`LeanLink`"];
(* The bridge loads TypeTheory in its own context. *)
If[!TrueQ[Wolfram`LeanLink`Private`loadTypeTheoryBridge[]],stop["BRIDGE_LOAD_FAILED"]];
If[PacletObject["Wolfram/LeanLink"]["Version"]=!="1.2.15" ||
 PacletObject["WolframInstitute/TypeTheory"]["Version"]=!="0.92.1",stop["VERSION_MISMATCH"]];
WolframInstitute`TypeTheory`Checking`CompiledKernel`Private`$libraryDirectory = ExpandFileName[plan["library"]];
available = WolframInstitute`TypeTheory`PackageScope`compiledKernelAvailableQ[];
Needs["WolframInstitute`TypeTheory`"];
program = WolframInstitute`TypeTheory`Checking`CompiledKernel`Private`compiledKernelHash[];
If[program=!="0996b7844bc8e6f3fba42532c518e36d5b2133e863a8713d442e1afa08f7f40a" ||
 !TrueQ[available],Print[{program,available}];stop["COMPILED_KERNEL_UNAVAILABLE"]];
smoke = Wolfram`LeanLink`LeanImportString["theorem smokeResume (n : Nat) : n = n := rfl"];
probe = Wolfram`LeanLink`LeanToTypeTheory[smoke,"smokeResume"];
If[Head[probe]=!=TypeTheoryEnvironment || Head[probe["smokeResume"]]=!=TypeTheoryTheorem,stop["SMOKE_FAILED"]];
negative = Quiet[TypeTheoryEnvironment[probe,{TypeTheoryTheorem["invalid","Nat","Nat.zero"]},Method->"Compiled"]];
If[!FailureQ[negative] || First[negative]=!="PropositionExpected",stop["NEGATIVE_CONTROL_FAILED"]];
Wolfram`LeanLink`LeanFreeEnvironment[smoke]; Clear[smoke,probe];
record["IMPORTING"];
env = If[demo,
 Wolfram`LeanLink`LeanImportString["theorem checkpointStep (n : Nat) : n + 0 = n := Nat.add_zero n\ntheorem checkpointDemo (n : Nat) : (n + 0) + 0 = n := Eq.trans (checkpointStep (n+0)) (checkpointStep n)"],
 Wolfram`LeanLink`LeanImport["FiniteGridERH","ProjectDir"->plan["project"],"Filter"->root]];
If[Head[env]=!=Wolfram`LeanLink`LeanEnvironment || !MemberQ[Keys[env],root],stop["IMPORT_FAILED"]];
term = env[root]; allow = If[demo,{},{"Classical.choice","Quot.sound","propext"}];
If[Sort[term["Axioms"]]=!=Sort[allow],stop["AXIOM_MISMATCH"]];
If[!demo,
 prior = Import[plan["archive"],"WXF"];
 If[term["Module"]=!="FiniteGridERH" || term["TypeForm"]=!="ExtendedRiemannHypothesis.Statement" ||
    !AssociationQ[prior] || prior["Type"]=!=term["Type"] || prior["Term"]=!=term["Term"],stop["ROOT_TERM_MISMATCH"]]];
AssociateTo[result,{"programHash"->program,"negativeControl"->First[negative],"leanAxioms"->term["Axioms"],
 "archiveMatch"->!demo,"checkStart"->age[]}];
record["CHECKING"];

(* Preserve the live environment across a requested pause within this session. *)
holdAtBoundary[] := If[FileExistsQ[file["PAUSE"]],
 AssociateTo[result,"holding"->True];record["CHECKING"];
 While[FileExistsQ[file["PAUSE"]],Pause[1]];
 AssociateTo[result,"holding"->False]];
(* Capture the very inputs of the LeanLink 1.2.15 checkRecursorType
   definitional-equality branch before freeing the native handle. *)
released=False; pending=<||>; checkedAfterRelease=0;
captureType[rec_String] := Module[{levels,raw,c},
 levels=Wolfram`LeanLink`Private`placeholderLevels[Length[Wolfram`LeanLink`Private`universeParameters[rec]]];
 c=Wolfram`LeanLink`LeanConst[rec,levels];
 raw=Wolfram`LeanLink`Private`typeCheck[c,Wolfram`LeanLink`Private`$handle];
 If[!AssociationQ[raw] || !KeyExistsQ[raw,"Type"],stop["RECURSOR_FETCH_FAILED"]];
 {rec,Wolfram`LeanLink`Private`leanCore[c],Wolfram`LeanLink`Private`leanCore[raw["Type"]]}];
prepareBatch[base_,chunk_List] := Block[{Wolfram`LeanLink`Private`$fieldTerms=<||>,Wolfram`LeanLink`Private`$fieldSeed=None,decls,inds,probes},
 If[!demo && MemberQ[chunk,"Quot"],stop["UNEXPECTED_LATE_QUOTIENT"]];
 Wolfram`LeanLink`Private`$fieldTerms=Wolfram`LeanLink`Private`fieldTable[Catenate[Wolfram`LeanLink`Private`fieldNames /@ chunk]];
 decls=Catenate[Function[nm,Wolfram`LeanLink`Private`importedDeclarations[base,nm]] /@ chunk];
 inds=Select[chunk,Function[nm,Wolfram`LeanLink`Private`constantKind[nm]==="inductive"]];
 probes=Map[Function[nm,captureType /@ Wolfram`LeanLink`Private`blockRecursors[nm]],inds];
 If[!AllTrue[probes,Function[group,ListQ[group] && Length[group]>0 &&
    AllTrue[group,MatchQ[#,{_String,_,_}]&]]],stop["RECURSOR_INPUTS_FAILED"]];
 {decls,Wolfram`LeanLink`Private`$fieldSeed,inds,probes}];
checkCone[] := Block[{Wolfram`LeanLink`Private`$environmentTerms=First[env],
 names,cur,width=plan["width"],batches,signature,saves,last,slot="B",done=0,k=0,initial=0,
 count=0,recursors=0,dt,batch,ds,tmp,recNames,history={},meta,t0,hasLabel=False,
 replay=TrueQ[plan["replay"]],trusted=False,elapsed,units},
 Wolfram`LeanLink`Private`catchBridgeFailure[
 Wolfram`LeanLink`Private`withImportState[Wolfram`LeanLink`Private`extractHandle[env],
 names=Wolfram`LeanLink`Private`bridgeCone[{root}];
 cur=TypeTheoryEnvironment[];
 If[!TrueQ[Wolfram`LeanLink`Private`nativeQuotientsQ[] && Length[cur]===0 &&
   DuplicateFreeQ[names] && Last[names]===root && (demo || MemberQ[names,label])],stop["ORDER_FAILED"]];
 batches=Partition[names,UpTo[width]];
 signature=Hash[{plan["identity"],program,$Version,root,term["Type"],term["Term"],names,width},"SHA256","HexString"];
 If[!demo && (signature=!=plan["orderKey"] || Length[names]=!=161882),stop["ORDER_MISMATCH"]];
 AssociateTo[result,{"restoredBatches"->0,"usedCachedPrefix"->False,"orderKey"->signature,
   "total"->Length[names],"done"->0,"groups"->Length[batches]}];
 While[k<Length[batches],
   holdAtBoundary[];
   batch=batches[[k+1]];t0=SessionTime[];
   AssociateTo[result,{"group"->k+1,"current"->First[batch],"lastInBatch"->Last[batch]}];record["TRANSLATING_BATCH"];
   Block[{Wolfram`LeanLink`Private`$fieldTerms=<||>,Wolfram`LeanLink`Private`$fieldSeed=None},
    If[!released && k+1==If[demo,1,Length[batches]-1],
      Do[AssociateTo[pending,idx->prepareBatch[cur,batches[[idx]]]],{idx,k+1,Length[batches]}];
      Wolfram`LeanLink`LeanFreeEnvironment[env]; released=True;
      Clear[env,term,prior]; Wolfram`LeanLink`Private`$environmentTerms=<||>; Wolfram`LeanLink`Private`$handle=None;
      AssociateTo[result,{"releasedBeforeBatch"->k+1,"prefetched"->Length[pending]}];
      Print[{"LEAN_RELEASED",age[],k+1,Length[pending]}]];
    If[released,
      {ds,Wolfram`LeanLink`Private`$fieldSeed,recNames,expectedRec}=pending[k+1];KeyDropFrom[pending,k+1],
    Wolfram`LeanLink`Private`$fieldTerms=Wolfram`LeanLink`Private`fieldTable[Catenate[Wolfram`LeanLink`Private`fieldNames /@ batch]];
    ds=Catenate[Function[nm,Wolfram`LeanLink`Private`importedDeclarations[cur,nm]] /@ batch]];
    If[!ListQ[ds] || Length[ds]<Length[batch],stop["MISSING_DECLARATIONS"]];
    record["CHECKING_BATCH"];
    tmp=Wolfram`LeanLink`Private`withKernelSeed[Wolfram`LeanLink`Private`$fieldSeed,
      TypeTheoryEnvironment[cur,ds,Method->"Compiled"]];
    If[FailureQ[tmp],Throw[tmp,Wolfram`LeanLink`Private`$bridgeTag]];
    If[Head[tmp]=!=TypeTheoryEnvironment || Length[tmp]<=Length[cur],stop["EXTENSION_FAILED"]];
    cur=tmp;Clear[tmp,ds];
    If[released,
      If[Length[expectedRec]=!=Length[recNames],stop["RECURSOR_COVERAGE_FAILED"]];
      Scan[Function[probeRow,If[!TrueQ[Wolfram`LeanLink`Private`recursorTypeQ[cur,probeRow[[2]],probeRow[[3]]]],
          Print[{"Recursor mismatch",probeRow[[1]]}];stop["RECURSOR_MISMATCH"]];checkedAfterRelease++],
          Flatten[expectedRec,1]];
      Clear[expectedRec],
      recNames=Select[batch,Function[nm,Wolfram`LeanLink`Private`constantKind[nm]==="inductive"]];
      Scan[Function[nm,Wolfram`LeanLink`Private`checkRecursor[cur,nm]],recNames]];
    recursors+=Length[recNames];
    AssociateTo[result,"recursorsAfterRelease"->checkedAfterRelease];
    If[MemberQ[batch,label],If[Head[cur[label]]=!=TypeTheoryTheorem,stop["LABEL_MISSING"]];hasLabel=True]];
   k++;units=Length[batch];done+=units;
   AppendTo[history,<|"done"->done,"total"->Length[names],"seconds"->SessionTime[]-t0,"units"->units|>];
   AssociateTo[result,{"done"->done,"batches"->history,"entries"->Length[cur],
    "recursorGroupsChecked"->recursors,"checkedLabel"->hasLabel}];
   record["CHECKING_BATCH"]];
 If[!released || Length[pending]=!=0 || done=!=Length[names] || (!demo && !hasLabel),stop["COVERAGE_FAILED"]];
 cur]]];
tt=CheckAbort[MemoryConstrained[checkCone[],16*1024^3,stop["WL_MEMORY_LIMIT"]],stop["WL_ABORTED"]];
If[Head[tt]=!=TypeTheoryEnvironment,Print[Short[tt,8]];stop["NOT_ACCEPTED"]];
record["CHECKED_ENVIRONMENT"];
ax=Information[tt,"Axioms"];holes=Information[tt,"Holes"];
If[Head[tt[root]]=!=TypeTheoryTheorem || !ListQ[ax] || Sort[ax]=!=Sort[allow] ||
   !TrueQ[holes==={} || holes===<||>],stop["INSPECTION_FAILED"]];
AssociateTo[result,{"RootTheoremPresent"->True,"axioms"->ax,"holes"->0,"declarations"->Length[tt]}];
If[TrueQ[result["usedCachedPrefix"]],record["COMPLETE_WITH_LOCAL_CACHE"],
 AssociateTo[result,"IndependentTypeTheoryVerified"->True];record["TYPE_THEORY_ACCEPTED"]];
Exit[0];
