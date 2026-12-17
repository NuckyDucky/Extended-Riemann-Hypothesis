import LiuJointAllocation

/-!
Liu pp. 135–138. Extend the exact integer tests to all 30 slots.
The five-column centers and radii are calculated by liu_table_audit.py
from the supplied interval data. They are inputs to this finite proof.
-/

namespace LiuFullCounts
open LiuJointAllocation

set_option maxRecDepth 32768
set_option maxHeartbeats 10000000

abbrev Cell := ℤ × ℤ
abbrev Row := ℤ × List Cell
abbrev State := List ℤ × List Cell

/-- Scale 10^21. Each cell is (q_i, B_i). Order of the columns on p. 138:
(4,0), (9/2,0), (3,9/2), (3,0), (13/4,9/4). -/
def rows : List Row := [
  (2, [(794968440890117995063,15231989523442), (772491348308980184406,16651481964444), (398462102379593072002,39099847026471), (841903695996708200416,12098469184633), (712300041275654862315,20671738645174)]),
  (2, [(572539254570703102506,20522804627527), (533987298257382347165,21533513290805), (-71894971543898877396,33396991056071), (658194048744706163033,17694840617106), (424213428814065074602,25136243299659)]),
  (1, [(426681797247819169247,39377826526484), (383589870513593186603,39826054236022), (-255738518347613530219,34257415179366), (527932121239174995356,36541550487150), (254152572474144285944,43314919875739)]),
  (2, [(372586058447689964791,1480840742315), (329328962002272236492,1472530172087), (-294216489247995116965,811903623998), (476891904613003710981,1421552710462), (196217027168821337091,1540700674437)]),
  (1, [(355070583008118177509,36130745204400), (311963676513343639562,35712378919103), (-302860590164591707436,15833944642481), (459976897805943215064,35104234225111), (178179736606786662605,36815831399977)]),
  (2, [(287890806120531922094,15419989363840), (246394648040343558759,14847046630314), (-317372327955931610266,230630638618), (393025606747925758768,15788409632290), (112800504050935572745,14241770378621)]),
  (2, [(47746547807261945395,16654854818246), (32644477633810387578,12810353972886), (-72426827032692735241,35153226063857), (102142499788436158301,26721854909410), (-32211793062406154096,345980406365)]),
  (1, [(37847079768680854090,54786735490075), (25135435974561886610,40933797060968), (-51317291869080247531,117608372783796), (85807308873235546288,93159792890847), (-31348796359672471323,8742914959306)]),
  (1, [(20209306940907411235,63869603248802), (12409244670992494516,44120533386093), (-14197388527785992100,126686234028389), (53599848855174012141,127047889550268), (-25463929232710107633,35325572691269)]),
  (2, [(17394150396116795157,14004829698689), (10482228520675794958,9494689766754), (-8737152456376984793,26467753218368), (47896349656326161024,28922660952408), (-23772688579205548655,9119139189981)]),
  (2, [(16899448821490123488,136548789820), (10147442703226467866,92241094119), (-7807193701515196894,255285078347), (46871020055754264613,284040967578), (-23445884915308774835,91511519578)]),
  (2, [(2814100662470035037,13639703443289), (1350538850676514006,7364190855930), (8241917638146664233,9666903512440), (12218129426861057928,44415138538188), (-7745053174462239481,26659840208672)]),
  (1, [(1717644779276611261,34672784030709), (774997002770904222,17599829236857), (6935473229109366842,61759044754167), (8437232468916454991,127736656275574), (-5409330301264777277,81112304332167)]),
  (2, [(1115435258128311336,11633522951), (476842453767586778,5594925652), (5581657544384093363,32547902055), (6103560813733099404,47743188717), (-3904454168973322744,31229876591)]),
  (2, [(1046820585205338953,6581278138953), (443972720409066856,3140125244101), (5384468802535369479,19426238016348), (5819748146573149334,27441200306434), (-3718517829440112537,18005209532800)]),
  (1, [(512427070565290013,28210116544215), (198763242401295562,12310137539811), (3392047684534678736,133168113005566), (3405838484264410617,140622604987298), (-2119024482605841316,93710354858126)]),
  (2, [(231680117972822125,1340561645102), (81376660101862802,529725116096), (1829978642133206319,8889753165580), (1877874541631086414,8149398358096), (-1105821684358144705,5340236602669)]),
  (1, [(20059912093669930,21123576569888), (5189435921641784,6148083005121), (131451074634077052,200939372708101), (299741426028391079,236695085403088), (-129297328081820050,125188212103098)]),
  (2, [(8377274447801853,114569701), (1943079574560560,29895799), (24975763334593317,947820909), (155713783668368068,1597185457), (-57122731584107897,744071734)]),
  (1, [(6340411719334892,17573409824954), (1420306722204459,4429438935483), (8833495197849327,132352014669341), (126353738168183372,262565160386942), (-43740045557072049,116936863919946)]),
  (2, [(826373818702363,309329395747), (143490654990381,60426988260), (-14712260640851163,1530143483801), (27408319737896705,7694280094009), (-5496474407344367,2235261256119)]),
  (1, [(698205460738969,12738092408427), (118708316597273,2439272424107), (-13977737360046859,87586299695200), (24153909283953385,329734125309479), (-4571091219104364,92585452674616)]),
  (1, [(482246932138313,8913277366692), (78284928220592,1629711925972), (-12162660333332161,96629544752306), (18300042786589443,253082450343077), (-3019305029924169,64262045284722)]),
  (2, [(404304294465129,310370795478), (64201754807302,55448879153), (-11262843372303237,3919653273192), (16033608158822971,9230459515077), (-2464415375633956,2201471558962)]),
  (2, [(101897263869179,81804238946), (13620179710048,12301850862), (-5259910363058937,2671679813808), (5703243207503430,3433624734056), (-411074994304187,498626104895)]),
  (2, [(8710920170795,7508616702), (856193719873,830316911), (-869441304057500,615936187272), (901670841016487,582852093963), (37791144961266,5156663014)]),
  (1, [(1437521155131,31488322262), (112801798809,2783638729), (-174314294230499,3726835906800), (233459033631124,3824690903137), (23275514808309,258620257001)]),
  (2, [(1346507073238,1217667991), (104799622676,106624516), (-163538449836554,144832292395), (222283117622915,150743592781), (22542288717109,10078994037)]),
  (1, [(263204265349,12673447519), (16704348357,907733340), (-27134809323536,1699063154149), (65346102885304,2345136759652), (8901414526169,278553067581)]),
  (2, [(27452746952,544), (1313436354,32), (1197826145080,35982), (11993318170099,177433), (1945393804964,27222)])]

/-- Each initial accumulator is (-10^9 Z, 10^9 E). -/
def start : List Cell :=
  [(90440702316000000000, 14943000000000), (84924890530000000000, 15432000000000), (13421016861000000000, 1975229000000000), (105026714102000000000, 410542000000000), (66881684175000000000, 175886000000000)]

theorem table_shape :
    rows.map Prod.fst = LiuThirty.inputs.map Prod.fst ∧ start.length = 5 ∧
    rows.all (fun r => decide (r.2.length = 5 ∧ ∀ z ∈ r.2, 0 ≤ z.2)) = true := by
  decide +kernel

def tailBudget (rs : List Row) : List ℤ :=
  rs.foldr (fun r t => List.zipWith
    (fun cell b => r.1 * (|cell.1| + cell.2) + b) r.2 t) (List.replicate 5 0)

def extend (r : Row) (v : State) (j : ℤ) : State :=
  (v.1 ++ [j], List.zipWith (fun s c => (s.1 + j*c.1, s.2 + |j| * c.2)) v.2 r.2)

def keep (t : List ℤ) (v : State) : Bool :=
  (List.zipWith (fun s b => decide (|s.1| ≤ s.2+b)) v.2 t).all id

def scan : List Row → List State → List ℕ × List State
  | [], vs => ([],vs)
  | r :: rs, vs =>
    let t := tailBudget rs
    let ws := (vs.flatMap fun v => (LiuAllocation.digits r.1).map (extend r v)).filter (keep t)
    let next := scan rs ws
    (ws.length :: next.1, next.2)

def result := scan rows [([],start)]
def two := (LiuThirty.run 30).2.map Prod.fst
def five := result.2.map Prod.fst

theorem count_two :
    (LiuThirty.run 30).1 = [3,7,12,22,30,18,21,22,30,29,14,19,27,38,22,13,1,1,1,1,
      3,4,6,6,7,18,35,101,200,600] ∧ two.length = 600 := by decide +kernel

theorem count_five :
    result.1 = [3,5,9,11,12,5,6,8,13,21,10,11,14,16,8,5,1,1,1,1,3,4,5,2,1,3,6,14,28,84] ∧
    five.length = 84 := by decide +kernel

theorem compatible :
    five.all (fun d => decide (Completion LiuThirty.inputs initial d ∧ d.length = 30)) = true := by
  decide +kernel

theorem subset {d : List ℤ} (h : d ∈ five) : d ∈ two := by
  have hc := of_decide_eq_true (List.all_eq_true.mp compatible d h)
  obtain ⟨v,hv,hd,_⟩ := reaches_prefix 30 (vs := [initial]) (by simp) data_good hc.1
  exact List.mem_map.mpr ⟨v,hv,by simpa [initial,← hc.2] using hd⟩

/-- Check distinctness using adjacent comparisons instead of testing all pairs.
No injectivity claim for this encoding is needed. -/
def suffixCode (d : List ℤ) : ℕ :=
  (d.drop 20).foldl (fun a b => 5*a + (b+2).toNat) 0

theorem strictCodes :
    (two.map suffixCode).IsChain (· < ·) ∧ (five.map suffixCode).IsChain (· < ·) := by
  decide +kernel

theorem distinct : two.Nodup ∧ five.Nodup :=
  ⟨List.Nodup.of_map suffixCode strictCodes.1.pairwise.nodup,
   List.Nodup.of_map suffixCode strictCodes.2.pairwise.nodup⟩

theorem totals :
    two.toFinset.card = 600 ∧ five.toFinset.card = 84 ∧
    (two.toFinset \ five.toFinset).card = 516 := by
  have h : five.toFinset ⊆ two.toFinset := fun d hd =>
    List.mem_toFinset.mpr (subset (List.mem_toFinset.mp hd))
  rw [Finset.card_sdiff_of_subset h,List.toFinset_card_of_nodup distinct.1,
    List.toFinset_card_of_nodup distinct.2,count_two.2,count_five.2]
  decide

/-- The converse direction of the prefix argument at full depth. Each final
state was reached by legal digits and passes the last two inequalities. -/
private theorem generated (rs : List LiuThirty.Data)
    {vs : List LiuThirty.Candidate} {out : LiuThirty.Candidate}
    (hvs : ∀ v ∈ vs, LiuThirty.feasible (LiuThirty.remaining rs) v = true)
    (h : out ∈ (LiuThirty.visit rs.length rs vs).2) :
    ∃ v ∈ vs, ∃ ds, out.1 = v.1 ++ ds ∧ Completion rs v ds := by
  induction rs generalizing vs with
  | nil => exact ⟨out,h,[],by simp,hvs out h⟩
  | cons r rs ih =>
    let ws := (vs.flatMap fun v => (LiuAllocation.digits r.1).map (LiuThirty.step r v)).filter
      (LiuThirty.feasible (LiuThirty.remaining rs))
    obtain ⟨w,hw,ds,he,hc⟩ :=
      ih (vs := ws) (fun _ hv => (List.mem_filter.mp hv).2) h
    obtain ⟨v,hv,hmap⟩ := List.mem_flatMap.mp (List.mem_filter.mp hw).1
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hmap
    refine ⟨v,hv,j::ds,?_,hj,hc⟩
    rw [he]
    rcases r with ⟨e,x,y,z,t⟩
    rcases v with ⟨l,a,b,u,s⟩
    simp [LiuThirty.step]

theorem every_two {d : List ℤ} (hd : d ∈ two) : Completion LiuThirty.inputs initial d := by
  obtain ⟨out,hout,rfl⟩ := List.mem_map.mp hd
  have hs : LiuThirty.feasible (LiuThirty.remaining LiuThirty.inputs) initial = true := by
    decide +kernel
  obtain ⟨v,hv,ds,he,hc⟩ := generated LiuThirty.inputs (vs := [initial]) (out := out)
    (by simpa) hout
  obtain rfl := List.mem_singleton.mp hv
  rw [he]
  exact hc

/-- A signed combination can reject prefixes early, yet it cannot remove one
of the 600 final vectors. The independent five-column test does remove 516. -/
theorem signed_preserves (n : ℕ) (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    {d : List ℤ} (hd : d ∈ two) :
    d.take n ∈ (signed n p q).map Prod.fst :=
  retained n p q hp hq (every_two hd)

end LiuFullCounts

#print axioms LiuFullCounts.table_shape
#print axioms LiuFullCounts.count_two
#print axioms LiuFullCounts.count_five
#print axioms LiuFullCounts.subset
#print axioms LiuFullCounts.totals
#print axioms LiuFullCounts.signed_preserves
