import TaxLaw.ExciseSanctions
namespace TaxLaw.TobaccoLaw
open SourceReading Procedure Merchants Lean
/-- A uniform lot of otherwise taxable rolls for smoking. US classification
    of a tobacco wrapper depends on presentation. California additionally
    tests the proportion of the wrapper and weight. -/
inductive Cover where
 | noTobacco | someTobacco | majorityTobacco
 deriving DecidableEq, Repr, ToJson, FromJson
structure Roll where
  wrapper : Cover
  likelyAsCigarette : Bool
  thousandWeightMilliPounds : Nat
  lengthHundredthInches : Nat
  saleOrComparableCentsEach : Nat
 deriving DecidableEq, Repr, ToJson, FromJson
def small (r : Roll) := decide (r.thousandWeightMilliPounds ≤ 3000)
def usCigarette (r : Roll) := r.wrapper == .noTobacco || r.likelyAsCigarette
def caCigarette (r : Roll) := r.wrapper != .majorityTobacco || small r
theorem classifications_differ (r : Roll) (h : r.wrapper = .majorityTobacco)
 (l : r.likelyAsCigarette = false) (w : r.thousandWeightMilliPounds ≤ 3000) :
 usCigarette r = false ∧ caCigarette r := by simp [usCigarette,caCigarette,small,h,l,w]

/-- All amounts in this module in 1/100000 cent. Weight measured in
    thousandths of a pound. No dollar rounding of intermediate tax. -/
def lengths (hundredths : Nat) := if hundredths ≤ 650 then 1 else (hundredths+274)/275
def usEach (r : Roll) :=
 if small r then 503300
 else if usCigarette r then
   if r.lengthHundredthInches ≤ 650 then 1056900 else lengths r.lengthHundredthInches*503300
 else min 4026000 (52750*r.saleOrComparableCentsEach)
theorem cigar_ceiling (r : Roll) (w : small r = false) (t : usCigarette r = false) :
 usEach r ≤ 4026000 := by simp [usEach,w,t,Nat.min_le_left]
inductive Item where
 | roll (r : Roll) (count : Nat)
 | sheets (tube : Bool) (lengthHundredths count : Nat)
 | snuff | chew | pipe | rollOwn
 deriving DecidableEq, Repr, ToJson, FromJson
/-- For sheets use one taxable package. TTB publishes pipe at $2.8311/lb. -/
def federalUnits (a : Item) (milliPounds : Nat) :=
 match a with
 | .roll r count => usEach r * count
 | .sheets tube len count => ((lengths len * count + 49)/50) * (if tube then 630000 else 315000)
 | .snuff => 15100*milliPounds
 | .chew => 5033*milliPounds
 | .pipe => 28311*milliPounds
 | .rollOwn => 247800*milliPounds
def caPerStick := 60000 + 125000 + 1000000 + 250000
def caOtherBP (d : Date) := if d.month < 7 then 5292 else 5427
def wholesaleBase (cost returnedCost : Nat) (samePeriod entireLessPermittedRestockingReturned : Bool) :=
 if samePeriod && entireLessPermittedRestockingReturned then cost - returnedCost else cost
theorem no_late_netting (a b : Nat) (refund : Bool) : wholesaleBase a b false refund = a := rfl
structure Lot where
  item : Item
  bulkMilliPounds : Nat
  distributionDay : Date
  federalTaxableEvent : Bool
  caTaxableDistribution : Bool
  netWholesaleCents : Nat
 deriving DecidableEq, Repr, ToJson, FromJson
def stateStickCount (a : Item) := match a with
 | .roll r count => if caCigarette r then count else 0
 | _ => 0
def other (a : Item) := match a with
 | .roll r _ => !caCigarette r
 | .sheets .. => false
 | _ => true
structure Charges where
  federalUnits : Nat
  caSticks : Nat
  caWholesaleBP : Nat
  caUnits : Nat
 deriving DecidableEq, Repr, ToJson, FromJson
/-- Ordinary papers/tubes with no tobacco/nicotine. No crossed assumption
    that a federal removal is a taxable state distribution. -/
def assess (x : Lot) : Option Charges :=
 if !x.distributionDay.valid2025 then none else
 let f := if x.federalTaxableEvent then federalUnits x.item x.bulkMilliPounds else 0
 let s := if x.caTaxableDistribution then stateStickCount x.item else 0
 let bp := if x.caTaxableDistribution && other x.item then caOtherBP x.distributionDay else 0
 some ⟨f,s,bp,s*caPerStick+bp*x.netWholesaleCents*10⟩
theorem bases_disjoint (a : Item) (h : other a) : stateStickCount a = 0 := by
 cases a <;> simp_all [other,stateStickCount]
def JulyLot (weight : Nat) (july : Bool) : Lot :=
 ⟨.roll ⟨.majorityTobacco,false,weight,400,100⟩ 100,0,if july then ⟨2025,7,1⟩ else ⟨2025,6,30⟩,true,true,10000⟩
def perDistribution (each : Nat) :=
 direct (fun x : Lot => x.distributionDay.valid2025 && x.caTaxableDistribution)
   (fun x => stateStickCount x.item * each)
def impositions : Article "US:5701" :=
  ⟨direct (fun x : Lot => x.federalTaxableEvent) (fun x => federalUnits x.item x.bulkMilliPounds)⟩
def rollDefined : Article "US:5702" :=
  ⟨onFacts usCigarette⟩
def caDefined : Article "CA:30003" :=
  ⟨onFacts caCigarette⟩
def otp : Article "CA:30121" :=
  ⟨onFacts other⟩
def caFrozen : Article "CA:30130.50" :=
  ⟨onFacts caCigarette⟩
def baseTax : Article "CA:30101" :=
  ⟨perDistribution 60000⟩
def extra : Article "CA:30123" :=
  ⟨perDistribution 125000⟩
def publicHealth : Article "CA:30130.51" :=
  ⟨perDistribution 1000000⟩
def families : Article "CA:30131.2" :=
  ⟨perDistribution 250000⟩
end TaxLaw.TobaccoLaw
