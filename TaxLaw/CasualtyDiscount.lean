import TaxLaw.CarrierStatus
namespace TaxLaw.Insurers
open Lean SourceReading

-- Rev. Proc. 2026-13 §4 tables 3 and 4. Columns are lines of business.
-- Values in millionths, most recent accident first. The last value in
-- each ordinary series precedes the common older-years catch-all.
inductive Line where
  | autoDamage
  | fidelitySurety
  | financialGuaranty
  | international
  | otherShort
  | reinFinancial
  | reinLiability
  | reinProperty
  | specialProperty
  | warranty
  | shortComposite
  | commercialAuto
  | medicalMade
  | medicalOccurrence
  | multiplePeril
  | otherMade
  | otherOccurrence
  | personalAuto
  | productMade
  | productOccurrence
  | compensation
  | longComposite
  | accidentHealthExceptDisability
  deriving Repr, DecidableEq, ToJson, FromJson

private def shortTail (current : Nat) : List Nat × Nat × Nat :=
  ([current,969063,985707,986826,985999,984834,984785],2024,985707)

private def printedFactors : Line → List Nat × Nat × Nat
  | .autoDamage => shortTail 980171
  | .fidelitySurety => shortTail 948069
  | .financialGuaranty => shortTail 942020
  | .international => shortTail 949732
  | .otherShort => shortTail 963288
  | .reinFinancial => shortTail 949406
  | .reinLiability => shortTail 938058
  | .reinProperty => shortTail 953714
  | .specialProperty => shortTail 970553
  | .warranty => shortTail 980069
  | .shortComposite => shortTail 966054
  | .commercialAuto =>
    ([927912,941807,952185,958620,953575,948262,950988,949804,964102,983585,985513,985513],2016,985513)
  | .medicalMade =>
    ([899549,921360,931025,944096,934953,930034,939636,951291,960160,977503,985513,985513],2016,985513)
  | .medicalOccurrence =>
    ([842073,878094,901803,921748,929976,932158,940439,949993,961220,977902,985513,985513],2016,985513)
  | .multiplePeril =>
    ([944611,933234,939066,943016,916759,912360,909051,910177,935200,948530,961895,975045],2016,969185)
  | .otherMade =>
    ([896344,916872,924061,931601,923482,922753,927450,938378,949264,966876,980033,985513],2016,980920)
  | .otherOccurrence =>
    ([879606,900762,915784,925186,909746,903502,903437,919830,926228,944974,958511,972176],2016,967300)
  | .personalAuto =>
    ([949556,951115,956012,958576,944178,940255,942553,950550,956473,977282,985513,985513,985513,985513,985513,985513,985513,985513,985513],2016,985513)
  | .productMade =>
    ([869550,896632,907369,905530,855424,858393,872412,890388,902969,915785,928838,942124,955629,969299,982868,985513,985513,985513,985513],2016,947288)
  | .productOccurrence =>
    ([861793,890194,910112,922079,901962,894917,904215,918072,921992,944133,957739,971571,985513,985513,985513,985513,985513,985513,985513],2016,966903)
  | .compensation =>
    ([867823,864322,868945,873806,839002,821898,825155,841036,847150,865946,878065,890414,902995,915813,928867,942154,955661,969334,982913],2016,912579)
  | .longComposite =>
    ([920262,920595,924617,924240,890997,881551,880992,891661,903858,921457,934541,947812,961195,974421,985513,985513,985513,985513,985513],2016,950968)
  | .accidentHealthExceptDisability => ([],0,982463)

def factor (line : Line) (accident : Nat) (usingCompositeMethod : Bool) :=
  let (series,cut,composite) := printedFactors line
  if line == Line.accidentHealthExceptDisability || (usingCompositeMethod && accident < cut) then
    composite
  else series.getD (2025-accident) 985513

structure Accident where
  lineOfBusiness : Line
  accidentYear : Nat
  compositeMethod : Bool
  annualStatementLosses : Nat
  undiscountedIfDeterminedFromStatement : Option Nat
  salvageEstimate : Nat
  deriving Repr, ToJson, FromJson

def recognizedLosses (x : Accident) :=
  x.accidentYear > 0 && x.accidentYear ≤ 2025 &&
    x.annualStatementLosses ≤ x.undiscountedIfDeterminedFromStatement.getD x.annualStatementLosses
structure Reserves where
  factorMillionths : Nat
  discountedLossCents : Nat
  discountedSalvageCents : Nat
  cappedAtStatement : Bool
  deriving Repr, ToJson, DecidableEq
def officialReserves (x : Accident) : Reserves :=
  let f := factor x.lineOfBusiness x.accidentYear x.compositeMethod
  let cap := 100*x.annualStatementLosses
  let gross := x.undiscountedIfDeterminedFromStatement.getD x.annualStatementLosses
  let discounted := (f*gross+5000)/10000
  ⟨f, min discounted cap, (f*x.salvageEstimate+5000)/10000, decide (cap < discounted)⟩

def discountLosses : Article "US:846" := ⟨direct recognizedLosses officialReserves⟩

theorem discounted_cap (x : Accident) :
    (officialReserves x).discountedLossCents ≤ 100*x.annualStatementLosses ∧
    ((officialReserves x).cappedAtStatement → (officialReserves x).discountedLossCents =
      100*x.annualStatementLosses) := by
  simp only [officialReserves,decide_eq_true_eq]
  omega

def accidental (method : Bool) (ceiling := 100000) : Accident :=
  ⟨.compensation,2015,method,ceiling,some 100000,2000⟩

def lossTables (xs : List Accident) : Except String (List Reserves) :=
  let index := xs.map (fun x => (x.lineOfBusiness,x.accidentYear))
  if xs.all recognizedLosses && index.eraseDups.length == index.length
    then .ok (xs.map officialReserves)
    else .error "Provide one row per accident year and line for the 2025 valuation; check annual-statement reserves and any supported undiscounted restoration."

end TaxLaw.Insurers
