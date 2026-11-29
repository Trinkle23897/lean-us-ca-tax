import TaxLaw.RailRoll
namespace TaxLaw.Railcars
open SourceReading Procedure Merchants Lean
abbrev addDays := California.Statute.plusDays
structure Calendar where
 taxYear : Nat
 assessmentsDelayedUnder11651_5 : Bool
 writtenRequest : Option Date
 boardExtends : Bool
 deriving Repr,FromJson,ToJson
structure Schedule where
 report : Date
 inspectionFrom : Date
 inspectionThrough : Date
 standardPetition : Date
 petition : Date
 amendmentCap : Date
 hearBy : Date
 assessTax : Date
 mailBy : Date
 payBy : Date
 deriving Repr,ToJson,DecidableEq
def schedule (x : Calendar) : Schedule :=
 let y := x.taxYear
 let shift := fun d => if x.assessmentsDelayedUnder11651_5 then months d 1 else d
 let normal := shift ⟨y,9,20⟩
 let extended := x.boardExtends && x.writtenRequest.any (fun (d : Date) => d.valid && d.stamp≤normal.stamp)
 ⟨⟨y,4,30⟩,shift ⟨y,8,1⟩,shift ⟨y,8,21⟩,normal,if extended then shift ⟨y,10,5⟩ else normal,
  ⟨y,12,31⟩,shift ⟨y+1,1,31⟩,shift ⟨y,10,1⟩,shift ⟨y,10,15⟩,shift ⟨y,12,10⟩⟩
def missed (delayed : Bool) : Calendar := ⟨2025,delayed,some ⟨2025,10,9⟩,true⟩
theorem amendment_unshifted (c : Calendar) :
 (schedule c).amendmentCap = (⟨c.taxYear,12,31⟩ : Date) := rfl
def outsidePetition (notice : Date) (writtenRequest : Option Date) (grantDays : Nat) :=
 let normal := addDays 50 notice
 if writtenRequest.any (fun (d : Date) => d.valid && d.stamp≤normal.stamp)
 then addDays (min 15 grantDays) normal else normal
def reportDue (year : Nat) (writtenTimely goodCause : Bool) (granted : Nat) :=
 addDays (if writtenTimely && goodCause then min 30 granted else 0) ⟨year,4,30⟩
def failurePct (fileLate reasonableCause ordinaryCare willfulNeglect writtenTimely : Bool) :=
 if fileLate && !(reasonableCause && ordinaryCare && !willfulNeglect && writtenTimely) then 10 else 0
theorem full_cause_required (a b w : Bool) : failurePct true a b w false=10 := by simp [failurePct]
def increased (additionalCents overdueMonthsOrParts : Nat) (noticeMailed paid : Date) :=
 let due := addDays 15 noticeMailed
 if paid.stamp≤due.stamp then (due,0,0)
 else (due,rounded additionalCents 10,rounded (75*overdueMonthsOrParts*additionalCents) 10000)
def report_11271 : Article "CA:11271" :=
  ⟨onFacts (fun q : Bool × Nat × Bool × Bool × Bool × Bool =>
    let (operateInYear,year,oath,corporate,officer,designatedInWriting) := q
    (if operateInYear then some (⟨year+1,4,30⟩ : Date) else none,oath && (!corporate || officer || designatedInWriting)))⟩
def reportTime_11272 : Article "CA:11272" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Nat =>
    let (year,timelyWriting,cause,grantDays) := q
    reportDue year timelyWriting cause grantDays)⟩
def surchargeValue_11273 : Article "CA:11273" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (late,reasonable,care,willful,writtenAbatementByPetition) := q
    failurePct late reasonable care willful writtenAbatementByPetition)⟩
def inform_11336 : Article "CA:11336" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (y,includesPlaceAndPeriod) := q
    ((⟨y,8,1⟩ : Date),includesPlaceAndPeriod))⟩
def inspection_11337 : Article "CA:11337" :=
  ⟨onFacts (fun x : Calendar => let s := schedule x
    (s.inspectionFrom,s.inspectionThrough))⟩
def ordinaryPetition_11338 : Article "CA:11338" :=
  ⟨onFacts (fun q : Calendar × Option Date =>
    let (x,filed) := q
    let s := schedule x
    (s.petition,s.hearBy,!filed.any (fun (d : Date) => d.valid && d.stamp≤s.petition.stamp)))⟩
def outside_11339 : Article "CA:11339" :=
  ⟨onFacts (fun q : Date × Option Date × Nat × Date =>
    let (notice,requested,grantedDays,filed) := q
    let endDay := outsidePetition notice requested grantedDays
    (endDay, if filed.stamp≤endDay.stamp then some (addDays 90 filed) else none))⟩
def amend_11340 : Article "CA:11340" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Date × Bool × Bool × Calendar =>
    let (written,grounds,opinionOfValue,timely,originalValid,amendedOn,withinBoardPeriod,regular,x) := q
    written && grounds && opinionOfValue && timely && (originalValid || withinBoardPeriod && (!regular || amendedOn.stamp≤(schedule x).amendmentCap.stamp)))⟩
def decision_11341 : Article "CA:11341" :=
  ⟨onFacts (fun q : Date × Date × Date × Nat × Nat × Nat =>
    let (heard,mailDay,paid,increasedCents,monthsOrParts,refundIncludingInterest) := q
    (addDays 45 heard,increased increasedCents monthsOrParts mailDay paid,refundIncludingInterest))⟩
def closedPortion_11342 : Article "CA:11342" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (perjuryDeclaration,harmfulTradeSecrets,boardGrants,evidenceOfSecrets) := q
    perjuryDeclaration && harmfulTradeSecrets && boardGrants && evidenceOfSecrets)⟩
def demand_11404 : Article "CA:11404" :=
  ⟨onFacts (fun q : Calendar × Bool =>
    let (x,amountRateTaxAndDemand) := q
    let s := schedule x
    (s.mailBy,s.payBy,amountRateTaxAndDemand))⟩
def latePayment_11405 : Article "CA:11405" :=
  ⟨onFacts (fun q : Calendar × Date × Nat =>
    let (x,paid,tax) := q
    let due := (schedule x).payBy
    if paid.stamp>due.stamp then some (rounded tax 10,due,paid) else none)⟩
def noticeMissing_11406 : Article "CA:11406" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (otherwiseValidAndDue,_noticeFailed) := q
    otherwiseValidAndDue)⟩
def delay_11651_5 : Article "CA:11651.5" :=
  ⟨onFacts schedule⟩
end TaxLaw.Railcars
