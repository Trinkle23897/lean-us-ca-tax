import TaxLaw.FlightAndStorage
namespace TaxLaw.FuelSale
open SourceReading Procedure Merchants Lean
structure Rig where
 designedMaintainedOrUsedForTransport : Bool
 axles : Nat
 kilograms : Bool
 grossOrRegisteredWeight : Nat
 combinedGrossIfUsedTogether : Nat
 personalPleasureOnly : Bool
 usedInBusiness : Bool
 deriving Repr,FromJson,ToJson
def rv (r : Rig) := r.personalPleasureOnly && !r.usedInBusiness
def qualified (r : Rig) :=
 let cut := if r.kilograms then 11797 else 26000
 r.designedMaintainedOrUsedForTransport && !rv r &&
  ((r.axles == 2 && r.grossOrRegisteredWeight>cut) || r.axles≥3 || r.combinedGrossIfUsedTogether>cut)
theorem pleasure_gate (r : Rig) (h : rv r) : qualified r = false := by simp [qualified,h]
def secondComponent (day : Date) := if day.month < 7 then 569 else 505
def rateInterstate (day : Date) := published true (day.month≥7)+secondComponent day
structure Interstate where
 rig : Rig
 useDay : Date
 regularInterstateDiesel : Bool
 standardSameQuarterCAOnlyNoConflictingIFTA : Bool
 consumedInCalifornia : Nat
 purchasedAndDeliveredInCalifornia : Nat
 qualifyingAllTaxesPaidToDieselVendor : Bool
 deriving Repr,FromJson,ToJson
structure Due where
 subjectHere : Bool
 iftaRateMills : Nat
 grossMills : Nat
 usedCreditMills : Nat
 dueMills : Nat
 excessCarryOrRefundMills : Nat
 deriving Repr,ToJson,DecidableEq
def highway (s : Interstate) : Due :=
 let active := s.regularInterstateDiesel && qualified s.rig
 let each := rateInterstate s.useDay
 let charge := if active then each*s.consumedInCalifornia else 0
 let tax := each*s.purchasedAndDeliveredInCalifornia
 let (used,left,credit) := ExciseAssessment.interstate active s.qualifyingAllTaxesPaidToDieselVendor tax charge
 ⟨active,each,charge,used,left,credit⟩
theorem never_due_and_excess (s : Interstate) :
 (highway s).dueMills = 0 ∨ (highway s).excessCarryOrRefundMills = 0 := by
 simp only [highway,ExciseAssessment.interstate]; omega
theorem gross_accounted (s : Interstate) :
 (highway s).usedCreditMills+(highway s).dueMills=(highway s).grossMills := by
 simp only [highway,ExciseAssessment.interstate]; omega
def truck (s : Interstate) : Except String Due :=
 if !s.useDay.valid2025 || !s.standardSameQuarterCAOnlyNoConflictingIFTA ||
   (s.rig.personalPleasureOnly && s.rig.usedInBusiness) || s.rig.axles==0 then
   .error "Confirm the vehicle, quarter, licenses, taxable gallons, IFTA agreement and credited purchases."
 else .ok (highway s)
def travel (heavy : Bool) (paid : Nat) : Interstate :=
 ⟨⟨true,2,false,if heavy then 26001 else 26000,0,false,true⟩,
   ⟨2025,8,5⟩,true,true,500,paid,true⟩
def trip (first day : Date) (onlyTankAndHerePaidToTank : Bool) :=
 let used := first.stamp ≤ day.stamp && day.stamp ≤ (California.Statute.plusDays 3 first).stamp
 (used,used && onlyTankAndHerePaidToTank,used,3000)
def iftaWins (inconsistent constitutionBars : Bool) := inconsistent && !constitutionBars
theorem preserve_constitution (conflict : Bool) : iftaWins conflict true = false := by simp [iftaWins]
def user_60111 : Article "CA:60111" :=
  ⟨onFacts (fun q : Bool × Bool × Rig =>
    let (usesHere,operatesBeyond,r) := q
    usesHere && operatesBeyond && qualified r)⟩
def rig_60112 : Article "CA:60112" :=
  ⟨onFacts qualified⟩
def pleasure_60113 : Article "CA:60113" :=
  ⟨onFacts rv⟩
def vendor_60114 : Article "CA:60114" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (here,qualifiedTankDelivery,collectsAtSale,interstateBuyer) := q
    here && qualifiedTankDelivery && collectsAtSale && interstateBuyer)⟩
def twoTaxes_60115 : Article "CA:60115" :=
  ⟨onFacts truck⟩
def establish_60116 : Article "CA:60116" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (verifiedMeanPriceMills,stateAndLocalPPM) := q
    (verifiedMeanPriceMills * stateAndLocalPPM + 500000) / 1000000)⟩
def priorLicense_60120 : Article "CA:60120" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (qualifiedHereAndAway,interstateUser,exemptPermit,licensed) := q
    (qualifiedHereAndAway && !exemptPermit,interstateUser && !licensed && !exemptPermit))⟩
def nontransferable_60121 : Article "CA:60121" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (samePerson,canceled,revoked) := q
    samePerson && !(canceled || revoked))⟩
def fourDays_60122 : Article "CA:60122" :=
  ⟨onFacts (fun q : Date × Date × Bool =>
    let (permitFirst,operating,onlyPermittedFuel) := q
    trip permitFirst operating onlyPermittedFuel)⟩
def useIfta_60130 : Article "CA:60130" :=
  ⟨onFacts (fun q : Bool × Date =>
    let (interstateUser,day) := q
    interstateUser && day.stamp ≥ 19960101)⟩
def approve_9401 : Article "CA:9401" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (finance,partyAuthorized,reciprocalFuel) := q
    finance && partyAuthorized && reciprocalFuel)⟩
def supersede_9405 : Article "CA:9405" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (conflict,constitutionBars) := q
    iftaWins conflict constitutionBars)⟩
def powers_9407 : Article "CA:9407" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (enumeratedPurpose,carrierViolation) := q
    decide (1 ≤ enumeratedPurpose ∧ enumeratedPurpose ≤ 10) || (enumeratedPurpose==11 && carrierViolation))⟩
def contractor_9410 : Article "CA:9410" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (directlyEngaged,subcontractor) := q
    directlyEngaged || subcontractor)⟩
def agreement_9411 : Article "CA:9411" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (amendedArticles,proceduresManual,auditManual) := q
    amendedArticles || proceduresManual || auditManual)⟩
def decals_9420 : Article "CA:9420" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (caLicense,tripOnly,bothSidesDisplayed,boardFee) := q
    (caLicense && !tripOnly, caLicense && !tripOnly && !bothSidesDisplayed,boardFee,30))⟩
def refundLater_9425 : Article "CA:9425" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (exemption8651,iftaReturn) := q
    (exemption8651 && !iftaReturn,exemption8651 && iftaReturn))⟩
def nonpublic_9430 : Article "CA:9430" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (member,designee,contractor,authorizedPublic) := q
    (member || designee || contractor,authorizedPublic))⟩
def reserve_9432 : Article "CA:9432" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (amount,distribution,refunds,specialLicenseFees) := q
    amount-distribution-refunds-specialLicenseFees)⟩
def administration_9433 : Article "CA:9433" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (fee,appropriated) := q
    min fee appropriated)⟩
end TaxLaw.FuelSale
