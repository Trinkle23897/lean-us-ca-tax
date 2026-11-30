import TaxLaw.LocalAppealWindows
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure PowerSite where
  fiscalYear : Nat
  kilowatts : Nat
  electricalCorporationOwnsOrOperates : Bool
  qualifyingSmallOrCogeneration : Bool
  nonconventional : Bool
  exemptWholesaler : Bool
  deriving Repr, ToJson, FromJson
def generatingRows (src : String) (p : PowerSite) : Plan RegionalEffect :=
  let other := p.nonconventional && p.exemptWholesaler
  let state := BoardRoll.electric p.fiscalYear p.kilowatts p.electricalCorporationOwnsOrOperates
    p.qualifyingSmallOrCogeneration other
  ⟨src,[regionalRow state "BOE assesses annually.",regionalRow (p.qualifyingSmallOrCogeneration || other) "Facility excluded."]⟩
def boardEffectiveDay (year : Nat) (entered : Date) (real : Bool) : Option Date :=
  let next := Date.mk (year+1) 1 1
  let lower := year*10000+101
  if entered.valid && (entered.stamp>lower || (real && entered.stamp == lower)) && entered.stamp≤next.stamp
    then some next else none
def shiftAssessorsRows (src : String) (q : Nat × Date × Bool × Bool × Bool) : Plan RegionalEffect :=
  let (year,date,real,localAfterBoardJan1,supplemental) := q
  let effective := boardEffectiveDay year date real
  ⟨src,[regionalRow (real && localAfterBoardJan1 && date.year == year && date.stamp>year*10000+101 && !supplemental)
      "No local assessment for balance of year except Chapter 3.5.",
    startsOn (!localAfterBoardJan1 && effective.isSome) (effective.getD date)]⟩
theorem lien_day_real_personal :
    boardEffectiveDay 2025 ⟨2025,1,1⟩ true = some ⟨2026,1,1⟩ ∧ boardEffectiveDay 2025 ⟨2025,1,1⟩ false = none := by decide

structure CentralPetition where
  kind : BoardRoll.Contest
  mailed : Date
  properAddressAndContents : Bool
  closed : List Date
  writtenRequest : Option Date
  onceAlready : Bool
  daysGranted : Nat
  formalPetition : Option Date
  asOf : Date
  findingsRequestedByHearing : Bool
  boardApprovedSettlement : Bool
  initialDollars : Nat
  afterHearingDollars : Option Nat
  deferredCorrection : Bool
  rollTransmitted : Bool
  deriving Repr, ToJson, FromJson
def petitionNoticeDay (x : CentralPetition) : Option Date := do
  guard (x.mailed.valid && x.properAddressAndContents)
  let y := x.mailed.year
  if let .escaped d := x.kind then
    guard (d.valid && civilDay x.mailed+50≤civilDay d)
    Returns.following d x.closed
  else
    let last := BoardRoll.lastDay x.kind
    let byDate : Date := if x.kind == .unit then ⟨y,6,1⟩ else if x.kind == .other then ⟨y,7,31⟩ else ⟨y,6,15⟩
    guard ((Returns.following byDate x.closed).any (fun d => x.mailed.stamp≤d.stamp))
    Returns.following {last with year := y} x.closed
def petitionDue (x : CentralPetition) : Option Date := do
  let base ← petitionNoticeDay x
  if x.daysGranted == 0 then return base
  guard (x.kind != .allocation && BoardRoll.extensionAllowed x.onceAlready
    (x.writtenRequest.any (fun d => d.valid && d.stamp≤base.stamp)) x.daysGranted)
  Returns.following (California.Statute.plusDays x.daysGranted base) x.closed
def centralPetitionRows (src : String) (x : CentralPetition) : Plan RegionalEffect :=
  let escape := match x.kind with | .escaped _ => true | _ => false
  let eligible := x.kind != .allocation && (escape == (src == "759"))
  let endDay := petitionDue x
  let submitted := endDay.any (fun d => x.formalPetition.any (fun f => f.valid && CountyEqualization.within f x.mailed d))
  let final := endDay.any (fun d => x.asOf.stamp>d.stamp) && !submitted
  if src != "744" then
    ⟨src,[deadlineOptionRow eligible endDay ++ regionalRow (eligible && final) "Assessment or correction final at expiration.",
      regionalRow (eligible && !x.onceAlready) "Board may grant one extension up to 15 days on timely written request."]⟩
  else
    let findings := submitted && x.findingsRequestedByHearing
    let corrected := x.afterHearingDollars.getD x.initialDollars
    let change := submitted && corrected != x.initialDollars && x.kind != .allocation
    let now := change && !x.deferredCorrection
    ⟨src,[regionalRow submitted "Mail decision. Report decisions and written findings periodically to affected counties." ++
      dueOn (submitted && !escape) ⟨x.mailed.year,12,31⟩ ++
      regionalRow findings "Issue written conclusions and disclose material facts." ++
      regionalRow findings (if x.boardApprovedSettlement then "Settlement approval suffices for method disclosure." else "Disclose valuation methods."),
      regionalAmount now (100*corrected) ++
        regionalRow (now && x.rollTransmitted) "Reallocate and transmit corrections to county auditor.",
      regionalRow (change && x.deferredCorrection) "Apply signed change including 9 percent to succeeding roll." ++
        measured (change && x.deferredCorrection) (BoardRoll.differenceCents true x.initialDollars corrected)]⟩
def contestedUtility : CentralPetition :=
  ⟨.unit,⟨2025,5,30⟩,true,[],some ⟨2025,7,18⟩,false,15,some ⟨2025,8,5⟩,⟨2025,12,18⟩,true,false,
    880000,some 800000,true,true⟩

structure CentralRoll where
  year : Nat
  taxedLastYear : Bool
  proposedLevyWritten : Option Date
  omittedDistrict : Bool
  special100or100_1or100_9 : Bool
  railwayNonUnitary : Bool
  unitValues : List Nat
  operatingValues : List Nat
  nonOperatingDistrictValues : List Nat
  specialDistrictValues : List Nat
  deriving Repr, ToJson, FromJson
def centralRollRows (src : String) (p : CentralRoll) : Plan RegionalEffect :=
  let estimate := src == "755"
  let special := p.special100or100_1or100_9 || p.railwayNonUnitary
  let change := p.year≥2007 && special
  let timely := p.proposedLevyWritten.any (fun d => d.valid && d.stamp≤p.year*10000+101)
  let includeArea := p.taxedLastYear || (estimate && timely) || !p.omittedDistrict
  let action := if estimate then
    regionalRow true "County estimate fixes rate base subject to changes transmitted by July 31. Open in office hours to all interested." ++
      regionalRow (p.taxedLastYear || timely) "Revenue district estimate required."
    else regionalRow true "Roll to county auditors. Office-hours access for representatives of taxing, revenue or 2131 agencies." ++
      regionalRow (timely && p.omittedDistrict) "Furnish omitted district estimate and send nonoperating roll change."
  ⟨src,[action ++ dueOn true (BoardRoll.transmit p.year estimate special).1 ++
      regionalAmount true p.unitValues.sum ++ regionalAmount true p.operatingValues.sum ++
      regionalAmount (includeArea || timely) p.nonOperatingDistrictValues.sum,
    regionalRow change "Allocate or enroll these assets by revenue district." ++ regionalAmount change p.specialDistrictValues.sum,
    startsOn true ⟨2007,7,1⟩]⟩
structure StateSecuredCollection where
  boardAmountDelinquent : Bool
  intentNoticeSent : Date
  commence : Date
  nameIncluded : Bool
  descriptionIncluded : Bool
  assessedValueIncluded : Bool
  unsecuredEnforcementAndAmounts : Bool
  tax : Nat
  penalty : Nat
  interest : Nat
  actualCosts : Nat
  deriving Repr, ToJson, FromJson
def stateEnforcementRows (src : String) (x : StateSecuredCollection) : Plan RegionalEffect :=
  let d := California.Statute.plusDays 60 x.intentNoticeSent
  let content := x.nameIncluded && x.descriptionIncluded && x.assessedValueIncluded && x.unsecuredEnforcementAndAmounts
  let may := x.boardAmountDelinquent && x.intentNoticeSent.valid && content && x.commence.stamp≥d.stamp
  ⟨src,[regionalRow may "Unsecured collection procedure permitted.",startsOn (content && x.boardAmountDelinquent) d,
    parcelTest content,parcelTest x.nameIncluded,parcelTest x.descriptionIncluded,parcelTest x.assessedValueIncluded,
    parcelTest x.unsecuredEnforcementAndAmounts ++ regionalAmount may (x.tax+x.penalty+x.interest+x.actualCosts)]⟩
end TaxLaw.StateProcedureLaw
