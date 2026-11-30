import TaxLaw.ExemptionComponents
import TaxLaw.CumulativeTransfers
import TaxLaw.SurvivingInterests
import TaxLaw.DomesticEstateTrust

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open Succession (SpouseTransfer EstateTitle)
open California (Date)

structure TrustTransferDate where
  trust : Succession.DomesticTrust
  filed : Date
  extendedDue : Date
  direct : Bool
  delivered : Option Date
  assigned : Option Date
  bindingAndIrrevocable : Bool
  courtBegan : Option Date := none
  courtChanged : Option Date := none
  notified : Option Date := none
  deriving Repr, ToJson, FromJson

namespace TrustTransferDate
def delivery (x : TrustTransferDate) := x.delivered.any (fun d=>d.valid && d.stamp<x.filed.stamp)
def assignment (x : TrustTransferDate) :=
  x.bindingAndIrrevocable && x.assigned.any (fun d=>d.valid && d.stamp≤x.filed.stamp)
def judicial (x : TrustTransferDate) :=
  x.courtBegan.any (fun d=>d.valid && d.stamp≤x.extendedDue.stamp)
def testDate (x : TrustTransferDate) :=
  if x.judicial then x.courtChanged.filter (·.valid) else some x.filed
def result (x : TrustTransferDate) : Succession.DomesticTrust :=
  { x.trust with
    timelyIrrevocablyElected:=x.trust.timelyIrrevocablyElected && x.filed.valid && x.extendedDue.valid &&
      x.filed.stamp≤(ISO.afterMonths x.extendedDue 12).stamp && x.testDate.isSome
    properPassingOrTimelyReassignment:=x.direct || x.delivery || x.assignment }
end TrustTransferDate

structure SpousalProperty where
  year : Nat
  transferredToSpouse : Bool
  atDeath : JointCondition.Passes
  title : EstateTitle
  included : Nat
  ineligibleAssets : Nat := 0
  taxes : Nat := 0
  burdens : Nat := 0
  previouslyDeducted : Nat := 0
  fractionalOrWhole : Bool := true
  citizen : Bool := true
  returnFiled : Option Date := none
  naturalized : Option Date := none
  residentUntilNaturalization : Bool := false
  qdot : Option TrustTransferDate := none
  otherParty : Option Bool := some false
  noFullConsideration : Bool := false
  enjoysLater : Bool := false
  acquiredAtDirection : Bool := false
  ordinaryDebtNotAnnuity : Bool := false
  donorRetainsOrCanAppoint : Bool := false
  bareSurvivorship : Bool := false
  insuranceContract : Bool := false
  annualInsuranceStartingWithin13MonthsForSurvivorOnly : Bool := false
  appointmentOnlyAfterDeath : Bool := false
  soleSurvivor2039Or2033 : Bool := false
  twoSpouseAnnuityOnly : Bool := false
  optedOut : Bool := false
  esopRemainder : Bool := false
  laterSpouseEstateIncludesInterest : Bool := false
  spouseDisposed2519OrIncluded2044 : Bool := false
  doneeDiesFirst : Bool := false
  presentGift : Bool := false
  deriving Repr, ToJson, FromJson

namespace SpousalProperty
def takes (x : SpousalProperty) (gift : Bool) := x.transferredToSpouse && (gift || JointCondition.passes x.atDeath)
def afterCitizenship (x : SpousalProperty) :=
  x.naturalized.any (fun d=>d.valid && x.returnFiled.any (fun f=>f.valid && d.stamp<f.stamp))
def deemedAnnuity (x : SpousalProperty) (gift : Bool) :=
  !x.optedOut && (if gift then x.twoSpouseAnnuityOnly else x.soleSurvivor2039Or2033)
def effective (x : SpousalProperty) (gift : Bool) : EstateTitle :=
  if x.deemedAnnuity gift then .qtip true true true else
  match x.title with
  | .terminableButNoOtherDisqualifyingInterest =>
      let competitor := JointCondition.competing false x.otherParty
      let retained := gift && x.donorRetainsOrCanAppoint && !x.bareSurvivorship
      if retained || JointCondition.barredB1 (!x.ordinaryDebtNotAnnuity) (!gift && x.acquiredAtDirection)
          competitor x.noFullConsideration x.enjoysLater then .unqualified else x.title
  | .aloneUnconditionalLifetimePower annual exclusive =>
      .aloneUnconditionalLifetimePower (annual && x.fractionalOrWhole &&
        (!x.insuranceContract || gift || x.annualInsuranceStartingWithin13MonthsForSurvivorOnly)) exclusive
  | .qtip life limited election => .qtip (life && x.fractionalOrWhole) (limited || x.appointmentOnlyAfterDeath) election
  | .charitableRemainderSpouseOnly => if gift && x.esopRemainder then .unqualified else x.title
  | _ => x.title

def beforeDeductions (x : SpousalProperty) := x.included-x.taxes-x.burdens-x.ineligibleAssets-x.previouslyDeducted
def facts (x : SpousalProperty) (gift : Bool) : SpouseTransfer :=
  ⟨x.takes gift,x.beforeDeductions,x.citizen || (gift && x.twoSpouseAnnuityOnly),
    x.afterCitizenship && x.residentUntilNaturalization,x.qdot.map TrustTransferDate.result,x.effective gift⟩
def marital (x : SpousalProperty) (gift : Bool) := Succession.spouseValue gift (x.facts gift)
def noncitizenCeiling (x : SpousalProperty) : Option Nat :=
  if !x.presentGift then some 0
  else if x.year != 2025 && x.year != 2026 then none
  else if x.takes true && !x.citizen && !x.twoSpouseAnnuityOnly && Succession.qualifiedSpouseTitle true (x.effective true)
  then some (if x.year==2026 then 194000 else 190000) else some 19000

def indicators (x : SpousalProperty) (gift : Bool) : Nat × Bool × Bool × Bool :=
  match x.effective gift with
  | .onlyDeath a b => (8,a,b,false)
  | .aloneUnconditionalLifetimePower a b => (if x.insuranceContract then 18 else 14,a,b,true)
  | .qtip a b c => (22,a,b,c)
  | .charitableRemainderSpouseOnly => (41,true,true,true)
  | .outright => (0,false,false,false)
  | _ => (1,false,false,false)

def survivorRows (x : SpousalProperty) : List EstimateLine :=
  let (kind,income,power,election) := x.indicators false
  let q := kind==22
  let qtip := q && x.takes false && income && power && election
  let general := kind==14 && income && power
  let contract := kind==18 && income && power
  let a := x.atDeath
  let p := x.facts false
  let t := metTest
  let trust := x.qdot
  let secured := p.trust.any Succession.secured
  let barrier := !x.citizen && !secured && !p.naturalizedBeforeEstateReturnContinuouslyResident
  let second := !x.citizen && x.takes false && Succession.qualifiedSpouseTitle false p.title && x.laterSpouseEstateIncludesInterest
  let day := fun (v : Option Date) => quarterDate v.isSome (v.getD ⟨2025,1,1⟩)
  [baseLine true (x.marital false),t (kind==1),t (x.otherParty.getD true && x.noFullConsideration),t x.enjoysLater,
   t (kind==1 && x.acquiredAtDirection),t x.acquiredAtDirection,t x.ordinaryDebtNotAnnuity,baseLine true x.ineligibleAssets,
   t (kind==8 && income && power),t (kind==8 && income),t (kind==8 && power),baseLine true x.beforeDeductions,
   baseLine true x.taxes,baseLine true x.burdens,t general,t general,t general,t (kind==14 && power),
   t contract,t contract,t contract,t (kind==18 && power),t qtip,t qtip,t qtip,t q,t qtip,t (x.takes false),
   t (q && income && power),t (q && election),t (q && income && power),t (q && income),t (q && power),
   t (q && x.appointmentOnlyAfterDeath),t q,t x.fractionalOrWhole,taxLine (q && election) "Irrevocable election on the estate return.",
   t x.soleSurvivor2039Or2033,t x.soleSurvivor2039Or2033,t (x.deemedAnnuity false),t (x.soleSurvivor2039Or2033 && x.optedOut),
   t (kind==41),t (kind==41),t (kind==41 && !x.esopRemainder),t (kind==41 && x.esopRemainder),numbers (kind==41) 664,
   baseLine true x.previouslyDeducted,t x.fractionalOrWhole,t (JointCondition.passes a),
   t a.will,t a.inherits,t a.dowerCurtesyOrSubstitute,t a.priorTransfer,t a.jointWithSurvivorship,
   t a.appointedOrDefaultOfDecedentsPower,t a.entitledToLifeProceeds,t (JointCondition.competing (general || contract) x.otherParty),
   t barrier,taxLine barrier "Marital deduction denied.",taxLine barrier "No §2040(b) half inclusion.",
   t secured,t (trust.any (fun z=>z.delivery || z.assignment)),t (trust.any TrustTransferDate.delivery),
   t (trust.any TrustTransferDate.assignment),t second,t (x.takes false),t (Succession.qualifiedSpouseTitle false p.title),
   t x.laterSpouseEstateIncludesInterest,taxLine second "Apply §2013 credit with special timing and amount rules.",
   t p.naturalizedBeforeEstateReturnContinuouslyResident,t x.afterCitizenship,t x.residentUntilNaturalization,
   day (trust.bind TrustTransferDate.testDate),day (trust.map (·.filed)),t (trust.any TrustTransferDate.judicial),
   day (trust.bind fun s=>if s.judicial then s.notified.map (fun d=>ISO.afterMonths d 12) else none)]

def giftRows (x : SpousalProperty) : List EstimateLine :=
  let (kind,income,power,election) := x.indicators true
  let q := kind==22
  let qtip := x.takes true && q && income && power && election
  let general := (kind==14 || kind==18) && income && power
  let ignore := qtip && !x.spouseDisposed2519OrIncluded2044 && !x.twoSpouseAnnuityOnly
  let special := !x.citizen && !x.twoSpouseAnnuityOnly
  let t := metTest
  [baseLine true (x.marital true),t (kind==1),t (x.enjoysLater && !x.bareSurvivorship),
   t x.donorRetainsOrCanAppoint,t (JointCondition.competing general x.otherParty),baseLine true x.ineligibleAssets,
   t x.bareSurvivorship,t general,t general,t general,t (general && x.fractionalOrWhole),
   t qtip,t qtip,t qtip,t qtip,t (x.takes true),t (q && income && power),t (q && election),numbers q 2056,
   taxLine (q && election) "File election by the required gift return date.",t (q && election),
   t ignore,taxLine ignore "Exclude from donor estate.",taxLine ignore "Disregard later transfer by donor.",
   t (qtip && x.spouseDisposed2519OrIncluded2044),t x.twoSpouseAnnuityOnly,t x.twoSpouseAnnuityOnly,t (x.deemedAnnuity true),
   taxLine x.twoSpouseAnnuityOnly "Disapply (f)(5) and §2519 to donor's annuity interest.",
   taxLine (x.twoSpouseAnnuityOnly && x.doneeDiesFirst) "No §2044 inclusion.",t (x.twoSpouseAnnuityOnly && x.optedOut),
   t (kind==41),numbers (kind==41) 2056,baseLine true x.previouslyDeducted,t special,t special,
   knownDollars x.noncitizenCeiling,numbers special 2515,t x.twoSpouseAnnuityOnly]
end SpousalProperty

def transferInTime (assigned : Bool) : SpousalProperty :=
  let d : Date := ⟨2025,11,5⟩
  let t : TrustTransferDate :=
    {trust:=Succession.usTrust,filed:=d,extendedDue:=d,direct:=false,
     delivered:=if assigned then none else some d,assigned:=if assigned then some d else none,bindingAndIrrevocable:=true}
  {year:=2025,transferredToSpouse:=true,atDeath:=⟨true,false,false,false,false,false,false⟩,
   title:= .qtip true true true,included:=500000,citizen:=false,qdot:=some t,returnFiled:=some d,presentGift:=true}

def firstMaritalBill (assigned : Bool) :=
  transferBill {domesticTransfer 2025 14490000 with allowableDeductions:=[(transferInTime assigned).marital false]}

set_option maxRecDepth 4000 in
theorem assignment_on_return_date :
    (firstMaritalBill true).map (·.afterUnifiedCents)=some 0 ∧
    (firstMaritalBill false).map (·.afterUnifiedCents)=some 20000000 ∧
    (transferInTime true).marital true=0 ∧
    (transferInTime true).noncitizenCeiling=some 190000 := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
