import TaxLaw.TitleReport

namespace TaxLaw.Title
open California Lean

structure ParcelResult where
  reset : Bool
  base : Nat
  assessedCents : Nat
  basicCents : Nat
  deriving ToJson, Repr, DecidableEq

def reassess (p : Takeover) (a : Asset) : ParcelResult :=
  let reset := resets p a
  let base := if reset then a.market else a.oldValueFactored
  let b := Property.bill ⟨.newlyEstablished base,a.market,.none,0,0⟩
  ⟨reset,base,b.assessedCents,b.basicCents⟩

theorem unchanged_basis (t : Takeover) (a : Asset) (no : resets t a = false) :
    (reassess t a).base = a.oldValueFactored ∧
    (reassess t a).assessedCents = min (100*a.oldValueFactored) (100*a.market) := by
  simp [reassess,no,Property.bill,Property.assessedCents,Property.factoredCents]

-- The taxable parcels make up one complete California portfolio
-- with at most one original-coowner cohort. Values as of transfer.
-- Calendar days only. The payer must confirm no weekend, holiday
-- or emergency adjustment affects the conclusion.
structure EntityCase where
  transfer : Takeover
  parcels : List Asset
  allAttributionStepTransactionsAndExclusionsResolved : Bool
  basicLevyOnlyAndNoDeadlineAdjustments : Bool
  asOf : Date
  writtenRequest : Option Date
  filerType : Option Entity
  signer : FiledBy
  effectiveFilingDate : Option Date
  filedWithBOE : Bool
  completeSignedUnderPerjury : Bool
  alreadyPenalized : Bool
  deriving Repr, ToJson, FromJson

structure EntityBill where
  changeInControl : Bool
  crossedOriginalThreshold : Bool
  countedOriginal : Interests
  reportingPartyForChange : Report
  reportNecessary : Bool
  daysElapsed : Option Nat
  filedOnTime : Bool
  overdue : Bool
  parcels : List ParcelResult
  annualBasicCents : Nat
  additionalLatePenaltyCentsBeforeRelief : Nat
  deriving Repr, ToJson, DecidableEq

def requiredFiling (x : EntityCase) : Filing :=
  let event := if toReport x.transfer == .none then none else some x.transfer.day
  ⟨event,x.writtenRequest,x.filerType,x.signer,x.effectiveFilingDate,x.filedWithBOE,x.completeSignedUnderPerjury⟩

def charges (x : EntityCase) : EntityBill :=
  let p := x.transfer
  let statement := requiredFiling x
  let start := clock statement
  let timely := within90 statement
  let endDay := if timely then statement.effectivelyFiled.getD x.asOf else x.asOf
  let days := start.map (fun d => Home.ordinal endDay - Home.ordinal d)
  let due := !timely && days.any (· > 90)
  let bills := x.parcels.map (reassess p)
  let tax := (bills.map ParcelResult.basicCents).sum
  let changed := bills.filter ParcelResult.reset
  let affected := if changed.isEmpty then tax else (changed.map ParcelResult.basicCents).sum
  let claim := addOnce ⟨true,due,false,x.alreadyPenalized,affected,false,false,false⟩
  let charge := match claim with | .mustAdd tenths => (tenths+5)/10 | _ => 0
  ⟨control p,originals p,cumulative p,toReport p,start.isSome,days,timely,due,bills,tax,charge⟩

theorem assess_once (x : EntityCase) :
    (charges {x with alreadyPenalized := true}).additionalLatePenaltyCentsBeforeRelief = 0 := rfl

def validShares (p : Interests) := p.voteCapitalOrOtherBps ≤ 10000 && p.profitsBps ≤ 10000

def evaluate (x : EntityCase) : Except String EntityBill := do
  let p := x.transfer
  if !x.allAttributionStepTransactionsAndExclusionsResolved || !x.basicLevyOnlyAndNoDeadlineAdjustments ||
    x.parcels.isEmpty || !p.day.valid2025 || !x.asOf.valid || x.asOf.stamp < p.day.stamp ||
    (x.writtenRequest.toList++x.effectiveFilingDate.toList).any (fun d => !d.valid || d.stamp > x.asOf.stamp) then
    throw "Check indirect interests, transfer and filing dates, complete parcel list, tax rate and any extension"
  if (x.effectiveFilingDate.any (fun d => d.stamp < p.day.stamp)) ||
     (toReport p == .entity480_2 && x.filerType != some p.kind) then
    throw "Confirm the right filer and effective filing date for this event"
  if ![p.buyerBefore,p.buyerAfter,p.previousCountableFromOriginals,p.thisTransferFromOriginals,cumulative p].all validShares ||
    p.buyerBefore.voteCapitalOrOtherBps+p.thisTransferFromOriginals.voteCapitalOrOtherBps > p.buyerAfter.voteCapitalOrOtherBps ||
    p.buyerBefore.profitsBps+p.thisTransferFromOriginals.profitsBps > p.buyerAfter.profitsBps ||
    majority p.kind p.previousCountableFromOriginals then
    throw "Review previously reset interests, acquisition arithmetic, or a multi-tier transfer"
  if p.cohortInitial62a2Transfer.any (fun d => !d.valid || d.stamp < 19750301 || d.stamp > p.day.stamp) ||
    p.cohortInitial62a2Transfer.isSome != x.parcels.any (·.belongsToExcludedCohort) ||
    (p.cohortInitial62a2Transfer.isNone &&
     (p.previousCountableFromOriginals != ⟨0,0⟩ || p.thisTransferFromOriginals != ⟨0,0⟩)) ||
    (x.parcels.any (fun a => a.solar.isSome) && (originals p || (p.kind != .llc && p.kind != .partnership))) then
    throw "Review original-coowner tracing, solar treatment or acquisitions of different cohorts"
  return charges x

def sampleControl (extra alreadyBuyer spouse late : Bool) : EntityCase :=
  let acquired := if extra then 2501 else 2500
  let before := if alreadyBuyer then 2500 else 0
  let new := before+acquired
  let p : Takeover := ⟨⟨2025,7,1⟩,.llc,⟨before,before⟩,⟨new,new⟩,some ⟨2012,1,1⟩,
     ⟨2500,2500⟩,⟨acquired,acquired⟩,if spouse then .spouse63 else .none⟩
  let event := toReport p
  let entity := event == .entity480_2
  let date : Date := ⟨2025,9,if late then 30 else 29⟩
  ⟨p,[⟨true,none,300000,900000⟩,⟨false,none,200000,600000⟩],true,true,date,none,
    if entity then some .llc else none,if entity then .managerOrPartner else .transferee,
    if event == .none then none else some date,true,true,false⟩

theorem coverage_differs :
    (charges (sampleControl false true false false)).annualBasicCents = 500000 ∧
    (charges (sampleControl true false false false)).annualBasicCents = 1100000 ∧
    (charges (sampleControl true true false false)).annualBasicCents = 1500000 ∧
    (charges (sampleControl true true false true)).additionalLatePenaltyCentsBeforeRelief = 150000 :=
    by decide +kernel

end TaxLaw.Title
