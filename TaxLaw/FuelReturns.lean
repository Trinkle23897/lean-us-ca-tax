import TaxLaw.SupplierWeek
namespace TaxLaw.ExciseAssessment
open SourceReading Procedure Merchants Lean
def substitute (covered approvedWritten providedConsent filedIRS rescinded : Bool) :=
 covered && approvedWritten && providedConsent && filedIRS && !rescinded
theorem rescission_restores_duty (s a c f : Bool) :
 substitute s a c f true = false := by simp [substitute]
def ordinaryReport (period : Date) (boardAlternative : Option Date) :=
 boardAlternative.getD (monthEndAfter period 1)
def fiveWorking (period : Date) (holidays : List Date) : Option Date :=
 let d := monthEndAfter period 1
 ((List.range (d.day-1)).map (fun i => {d with day := d.day-1-i}) |>.filter
   (Secured.openDay holidays))[4]?
def interstate (qualifies allPaid : Bool) (claim gross : Nat) :=
 let credit := if qualifies && allPaid then claim else 0
 (min credit gross,gross-credit,credit-gross)
theorem cannot_credit_unpaid (q : Bool) (paid owed : Nat) :
 interstate q false paid owed = (0,owed,0) := by simp [interstate]
def monthlySupplier_60201 : Article "CA:60201" :=
  ⟨onFacts (fun q : Date × Option Date × Nat × Nat =>
    let (period,authorized,amount,priorForPeriod) := q
    (ordinaryReport period authorized,amount-priorForPeriod))⟩
def monthlySupplier_7651 : Article "CA:7651" :=
  ⟨monthlySupplier_60201.rule⟩
def operator_60204 : Article "CA:60204" :=
  ⟨onFacts (fun q : Date × Option Date × Bool × Bool × Bool × Bool =>
    let (period,alternative,written,consent,filed484101,rescinded) := q
    (ordinaryReport period alternative,substitute true written consent filed484101 rescinded))⟩
def operator_7652_5 : Article "CA:7652.5" :=
  ⟨operator_60204.rule⟩
def operator_60204_5 : Article "CA:60204.5" :=
  ⟨operator_60204.rule⟩
def operator_7652_7 : Article "CA:7652.7" :=
  ⟨operator_60204.rule⟩
def trainOrHighway_60204_6 : Article "CA:60204.6" :=
  ⟨onFacts (fun q : Date × Option Date × Nat =>
    let (period,alternative,gallons) := q
    (ordinaryReport period alternative,gallons))⟩
def trainOrHighway_7652_8 : Article "CA:7652.8" :=
  ⟨trainOrHighway_60204_6.rule⟩
def trainOrHighway_60206 : Article "CA:60206" :=
  ⟨trainOrHighway_60204_6.rule⟩
def credit_60202 : Article "CA:60202" :=
  ⟨onFacts (fun q : Date × Option Date × Bool × Bool × Nat × Nat =>
    let (quarterEnd,alternative,hereForQualifiedVehicle,allLeviesPaid,taxOnPurchased,owed) := q
    (ordinaryReport quarterEnd alternative,interstate hereForQualifiedVehicle allLeviesPaid taxOnPurchased owed))⟩
def bus_60205 : Article "CA:60205" :=
  ⟨onFacts (fun q : Date × Option Date × Nat =>
    let (period,alternative,exemptGallons) := q
    (ordinaryReport period alternative,10*exemptGallons))⟩
def government_60205_5 : Article "CA:60205.5" :=
  ⟨onFacts (fun q : Date × Option Date × Nat =>
    let (period,alternative,paidRetail) := q
    (ordinaryReport period alternative,paidRetail))⟩
def elect_60201_2 : Article "CA:60201.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Date × Option Date × List Date =>
    let (cashRequired,elected,eft,defaulted,period,agreedDate,holidays) := q
    let eligible := !cashRequired && elected && eft; (eligible, if eligible then (agreedDate <|> fiveWorking period holidays) else none,eligible && defaulted))⟩
def badDebt_60201_3 : Article "CA:60201.3" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Bool × Bool × Nat × Bool =>
    let (worthless,writtenOff,amount,alreadyPaid,creditAllowed,recoveredGallons,ninetyDays) := q
    let eligible := worthless && writtenOff; (eligible, if eligible && alreadyPaid then amount else 0,if eligible then recoveredGallons else 0,creditAllowed,ninetyDays))⟩
def monthlyDefault_60207 : Article "CA:60207" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (latePay,lateReturn,onReturn,net) := q
    failureCombined latePay lateReturn onReturn net)⟩
def monthlyDefault_7655 : Article "CA:7655" :=
  ⟨monthlyDefault_60207.rule⟩
def floorReturn_60201_1 : Article "CA:60201.1" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (taxApplies,amount) := q
    if taxApplies then some (California.Date.mk 1995 9 30,amount) else none)⟩
def floorReturn_7653_1 : Article "CA:7653.1" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (taxApplies,amount) := q
    if taxApplies then some (California.Date.mk 2010 8 31,amount) else none)⟩
def floorReturn_60201_4 : Article "CA:60201.4" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (taxApplies,amount) := q
    if taxApplies then some (California.Date.mk 2018 1 1,amount) else none)⟩
def floorReturn_7653_2 : Article "CA:7653.2" :=
  ⟨floorReturn_60201_4.rule⟩
def storage2002_7653 : Article "CA:7653" :=
  ⟨onFacts (fun q : Bool × Nat × Nat =>
    let (qualifyingStock,due,paidQualifiedPre2002) := q
    (California.Date.mk 2002 2 28,interstate qualifyingStock true paidQualifiedPre2002 due))⟩
end TaxLaw.ExciseAssessment
