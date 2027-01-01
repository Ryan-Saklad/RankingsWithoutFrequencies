module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

@[expose] public section

/-! # Integer certificate for a mixture of rounded flows

The weights and upper bounds for powers of the 128 cutoffs and 128 scales
use a common denominator of ten million.
The two tables of rounded powers are verified by raising to the thirteenth
power. At cutoff k take the permitted weights in increasing scale order,
using a final partial weight where the mass budget runs out. Two prefix
sums suffice to compute every row of the weighted gain. Each packed
integer stores up to eight entries with the first entry least significant. -/

namespace RankingsWithoutFrequencies.Foundations.Choice.WeightedGrid
open Finset

def P : ℕ := 10000000
def D (k : ℕ) : ℕ := 1024 - 7 * (k + 1)
def πnum (k : ℕ) : ℕ := if k = 127 then 135 else 7

/-- Upper numerators for the cutoff powers, in units of 1/P. -/
def U (k : ℕ) : ℕ :=
  let row :=
    if k < 8 then 626947406259058062487330623849906228354062182950620832306198436 else
    if k < 16 then 635628706345082063339810632298206312085063012870629058706279983 else
    if k < 24 then 644992306437812064258220641394906402193063905500637902006367599 else
    if k < 32 then 655142006538262065252430651236206499615064870000647451506462157 else
    if k < 40 then 666206106647679066334610661940506605505065917600657816606564720 else
    if k < 48 then 678345806767630067519970673655406721298067062250669133006676610 else
    if k < 56 then 691767106900109068827830686568606848812068321580681571806799486 else
    if k < 64 then 706738407047710070283260700922206990392069718280695352506935474 else
    if k < 72 then 723617807213883071919500717036807149126071282160710762807087354 else
    if k < 80 then 742897607403350073781880735347607329199073053440728189707258846 else
    if k < 88 then 765278007622796075934290756465507536453075088030748168507455082 else
    if k < 96 then 791800107882102078470550781282307779373077466720771469207683403 else
    if k < 104 then 824102408196693081536040811169708070914080312010799250807954789 else
    if k < 112 then 864967408592478085372430848385008432191083821670833368608286664 else
    if k < 120 then 919663609117734090423140897010608900871088343940877048208708961 else
    1000000009877880097633150965549909553743094574580936613209279321
  row / (100000000 ^ (k % 8)) % 100000000

/-- Upper numerators for the scale powers, in units of 1/P. -/
def V (j : ℕ) : ℕ :=
  let row :=
    if j < 8 then 1027553510242423102089511017510810140887101062761007126510035843 else
    if j < 16 then 1052843610497919104671021043598110404547103727931034071210308295 else
    if j < 24 then 1076257110734223107056241067676710647649106182621058860210558662 else
    if j < 32 then 1098086310954360109276421090070410873543108461531081853110790672 else
    if j < 40 then 1118557911160667111355681111027911084796110591171103323711007154 else
    if j < 48 then 1137851911354993113313041130744811283424112592271123485711210308 else
    if j < 56 then 1156113111538826115163771149378111471036114481391142508911401883 else
    if j < 64 then 1173460511713385116920361167055711648944116271981160531411583293 else
    if j < 72 then 1189992911879680118593151183883211818231117975091177666511755698 else
    if j < 80 then 1205793412038559120190791199949311979800119599991194008711920065 else
    if j < 88 then 1220932412190741121720621215328812134416121154461209637712077206 else
    if j < 96 then 1235470412336841123188921230085612282731122645161224621112227814 else
    if j < 104 then 1249459412477392124601101244274812425305124077801239017212372480 else
    if j < 112 then 1262945112612855125961861257944412562626125457331252876412511718 else
    if j < 120 then 1275967212743636127275321271136012695118126788081266242712645975 else
    1288560812870090128545081283886412823156128073831279154512775642
  row / (100000000 ^ (j % 8)) % 100000000

/-- Index of the last scale considered in each row. Its weight can be zero. -/
def stop (k : ℕ) : ℕ :=
  let row :=
    if k < 8 then 119119119120120120121121 else
    if k < 16 then 116116116117117118118118 else
    if k < 24 then 112113113114114114115115 else
    if k < 32 then 109109110110111111112112 else
    if k < 40 then 105105106106107107108108 else
    if k < 48 then 100101101102102103103104 else
    if k < 56 then 95095096097097098099099 else
    if k < 64 then 88089090091092092093094 else
    if k < 72 then 81082083084085086087088 else
    if k < 80 then 73074075076077078079080 else
    if k < 88 then 63064065067068069070072 else
    if k < 96 then 57058059059060061062062 else
    if k < 104 then 49050051052053054055056 else
    if k < 112 then 38039041042044045046048 else
    if k < 120 then 22025027029031033035036 else
    3006009012015018020
  row / (1000 ^ (k % 8)) % 1000

/-- Total weight of the first n full scales, in units of 1/P. -/
def sumCap (n : ℕ) : ℕ :=
  let row :=
    if n < 8 then 103030100889456007465990060167200454614003053610015384600000000 else
    if n < 16 then 209087801964296018360910170622101574643014413100130617501169189 else
    if n < 24 then 304968102934739028184600270081302581766024612850233933402215878 else
    if n < 32 then 392454303819280037128980360537203496677033867870327567603163317 else
    if n < 40 then 472898604631899045338600443485104334851042338410413180104028709 else
    if n < 48 then 547350705383417052925080520076505108173050147160492037704825139 else
    if n < 56 then 616641606082383059976380591216805825962057390060565128705562792 else
    if n < 64 then 681441006735670066563050657630506495660064143600633239306249749 else
    if n < 72 then 715774307120706070833930704580007007922069697550693129406892535 else
    if n < 80 then 744455507409590073743790733891907303205072672340723100307194507 else
    if n < 88 then 771580307682691076493580761580107582018075480050751375907479277 else
    if n < 96 then 797309007941644079099990787815207846101078138430778137607748697 else
    if n < 104 then 821778308187843081577230812742008096933080662590803539508004340 else
    if n < 112 then 845105508422484083937490836484808335779083065400827712908247544 else
    if n < 120 then 867392808646606086191340859151008563733085358010850771208479464 else
    if n < 128 then 888728908861111088347960880834108781746087550090872812808701101 else
    8913330
  row / (100000000 ^ (n % 8)) % 100000000

/-- Sum of products of full weights and scale power bounds, in units of 1/P². -/
def sumDot (n : ℕ) : ℕ :=
  let row :=
    if n < 8 then 10445274648485009002680581050007544260468043006069612590927004578314030481003069922018653001543974302178000000000000000 else
    if n < 16 then 21460055710028020131208127170018789273315260017433952462790016064942977624014681907368555013284515252435011872423153565 else
    if n < 24 then 31652542403338030418729343272029173890090176027917800482927026650229812424025370930988402024079640385900022776110210028 else
    if n < 32 then 41151530650466039998441853786038835937442542037663828344238036481928587853035290044834683034087987036742032875557921494 else
    if n < 40 then 50056798499234048973242822205047881522871053046781505257542045673025657542044555944249372043430112745892042295363225724 else
    if n < 48 then 58447334373965057424363054595056394245539259055356866337395054312111542387053259857964648052199972790125051132325476821 else
    if n < 56 then 66386799961449065417157796191064441202427326063458828965256062469956835840061474472460956060472275078965059463265442880 else
    if n < 64 then 73927381348722073005069413822072077130976682071143486416682070204057327802069258766130402068307513357764067350223691072 else
    if n < 72 then 77978206795646077538219087486077095712466891076650655255515076203004301697075752728775694075299786463129074844147364347 else
    if n < 80 then 81411025498852080990097283417080566893492748080141391470968079713544893768079283331769739078850730477642078415695785402 else
    if n < 88 then 84699638511814084295978695822083890247353176083482419467760083072482492032082660399827234082246147300492081829701083200 else
    if n < 96 then 87857266050580087469321748494087079490411154086687745050122086294071238841085898442481713085500844749176085101252015470 else
    if n < 104 then 90895318925167090521745808687090146447295487089769394702843089390584429308089009988185588088627577916980088243350550580 else
    if n < 112 then 93823692650575093463330770370093101379365660092737820854616092372637879422092005813192235091637329714231091267170537201 else
    if n < 120 then 96651128886115096302947263323095953296504219095602157895579095249525602893094895381137837094539706225834094182482724034 else
    if n < 128 then 99385278825101099048365609081098710099231061098370447083941098029415250121097686984250850097343134729705096997847453371 else
    99720832943029
  row / (1000000000000000 ^ (n % 8)) % 1000000000000000

def cap (j : ℕ) : ℕ := P / (if j < 64 then 65 + j else 2 * (65 + j))

/-- Prefix sum with a recursive definition for integer certificates. -/
noncomputable def accum (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k s => s + f k) n

/-- Recursion computes the finite sum on the given range. -/
theorem sum_prefix (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ range n, f i = accum f n := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [sum_range_succ, ih]; rfl

def last (k : ℕ) : ℕ :=
  min (cap (stop k)) ((D k - 128) * P / D k - sumCap (stop k))

/-- Numerator of the mixture weight on scale j at cutoff k. -/
def W (k j : ℕ) : ℕ :=
  if j < stop k then cap j else if j = stop k then last k else 0

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem u_bound (k : ℕ) (hk : k < 128) :
    128^3 * P^13 ≤ U k ^ 13 * D k ^ 3 := by
  have cert : ∀ i : Fin 128, 128^3 * P^13 ≤ U i.val ^ 13 * D i.val ^ 3 := by
    decide +kernel
  exact cert ⟨k, hk⟩

theorem v_bound (j : ℕ) (hj : j < 128) :
    (65 + j)^3 * P^13 ≤ V j ^ 13 * 64^3 := by
  have cert : ∀ i : Fin 128, (65 + i.val)^3 * P^13 ≤ V i.val ^ 13 * 64^3 := by
    decide +kernel
  exact cert ⟨j, hj⟩

theorem w_bound (k j : ℕ) (_hk : k < 128) (_hj : j < 128) :
    W k j * (if j < 64 then 65 + j else 2 * (65 + j)) ≤ P := by
  have h : W k j ≤ cap j := by
    unfold W
    split
    · exact le_rfl
    · split
      · subst j; exact min_le_left _ _
      · exact Nat.zero_le _
  exact (Nat.mul_le_mul_right _ h).trans (Nat.div_mul_le_self _ _)

private theorem stop_lt (k : ℕ) (hk : k < 128) : stop k < 128 := by
  have cert : ∀ i : Fin 128, stop i.val < 128 := by decide +kernel
  exact cert ⟨k, hk⟩

private theorem weighted_prefix (f : ℕ → ℕ) (k : ℕ) (hk : k < 128) :
    ∑ j ∈ range 128, W k j * f j =
      accum (fun j => cap j * f j) (stop k) + last k * f (stop k) := by
  have he : ∑ j ∈ range (stop k + 1), W k j * f j = ∑ j ∈ range 128, W k j * f j := by
    refine sum_subset (range_mono (stop_lt k hk)) fun j _ hj => ?_
    simp only [mem_range] at hj
    simp [W, show ¬ j < stop k by omega, show j ≠ stop k by omega]
  rw [← he, sum_range_succ, ← sum_prefix]
  congr 1
  · exact sum_congr rfl fun j hj => by simp [W, mem_range.mp hj]
  · simp [W]

private def mass (k : ℕ) := sumCap (stop k) + last k
private def dot (k : ℕ) :=
  sumDot (stop k) + last k * V (stop k)

/-- The cap table agrees with the prefix sum of the individual caps. -/
theorem cap_eq (n : ℕ) (hn : n < 128) : accum cap n = sumCap n := by
  have cert : ∀ i : Fin 128, sumCap (i.val+1) = sumCap i.val + cap i.val := by
    decide +kernel
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change accum cap n + cap n = _
    rw [ih (by omega), (show sumCap (n+1) = sumCap n + cap n from cert ⟨n, by omega⟩)]

/-- The dot product table agrees with its prefix sum. -/
theorem dot_eq (n : ℕ) (hn : n < 128) :
    accum (fun j => cap j * V j) n = sumDot n := by
  have cert : ∀ i : Fin 128, sumDot (i.val+1) = sumDot i.val + cap i.val * V i.val := by
    decide +kernel
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    change accum (fun j => cap j * V j) n + cap n * V n = _
    rw [ih (by omega), (show sumDot (n+1) = sumDot n + cap n * V n from cert ⟨n, by omega⟩)]

private theorem mass_eq (k : ℕ) (hk : k < 128) :
    ∑ j ∈ range 128, W k j = mass k := by
  simpa only [mul_one, mass, cap_eq _ (stop_lt k hk)] using weighted_prefix (fun _ => 1) k hk

theorem mass_bound (k : ℕ) (hk : k < 128) :
    (∑ j ∈ range 128, W k j) * D k + 128 * P ≤ P * D k := by
  have cert : ∀ i : Fin 128, mass i.val * D i.val + 128 * P ≤ P * D i.val := by
    decide +kernel
  rw [mass_eq k hk]
  exact cert ⟨k, hk⟩

private theorem gain_cert :
    13722 * 1024 * P^3 + 100000 * accum (fun k => πnum k * (U k * dot k)) 128 ≤
    100000 * accum (fun k => πnum k * (mass k * P^2)) 128 := by
  decide +kernel

theorem gain_bound :
    13722 * 1024 * P^3 + 100000 * (∑ k ∈ range 128, πnum k * ∑ j ∈ range 128, W k j * (U k * V j)) ≤
      100000 * (∑ k ∈ range 128, πnum k * ∑ j ∈ range 128, W k j * P^2) := by
  have ht (k : ℕ) (hk : k < 128) :
      ∑ j ∈ range 128, W k j * (U k * V j) = U k * dot k := by
    unfold dot
    rw [← dot_eq _ (stop_lt k hk), ← weighted_prefix V k hk, mul_sum]
    exact sum_congr rfl fun j _ => mul_left_comm _ _ _
  have hp : (∑ k ∈ range 128, πnum k * ∑ j ∈ range 128, W k j * (U k * V j)) =
      accum (fun k => πnum k * (U k * dot k)) 128 := by
    rw [← sum_prefix]
    exact sum_congr rfl fun k hk => by rw [ht k (mem_range.mp hk)]
  have hm : (∑ k ∈ range 128, πnum k * ∑ j ∈ range 128, W k j * P^2) =
      accum (fun k => πnum k * (mass k * P^2)) 128 := by
    rw [← sum_prefix]
    exact sum_congr rfl fun k hk => by rw [← sum_mul, mass_eq k (mem_range.mp hk)]
  rw [hp, hm]
  exact gain_cert

end RankingsWithoutFrequencies.Foundations.Choice.WeightedGrid
