import TaxLaw.PaidAssets
namespace TaxLaw.LicenseFees
open SourceReading Procedure Merchants Lean
def midpointDollars (priceCents : Nat) :=
 if priceCents < 5000 then 25 else if priceCents<20000 then 125 else priceCents/20000*200+100
def valuePercent (specialCoach : Bool) (yearIndex : Nat) :=
 let scales := if specialCoach then [85,70,55,45,40,35,30,25,24,23,22,21,20,19,18,17,16]
   else [100,90,80,70,60,50,40,30,25,20]
 scales[yearIndex-1]?.getD 15
def feeRound (numerator denominator : Nat) :=
 max 1 ((2*numerator+denominator)/(2*denominator))
def ordinary (costCents age : Nat) :=
 feeRound (midpointDollars costCents * valuePercent false age * 65) 1000000
def feeProrated (annual monthsCount : Nat) := feeRound (annual*monthsCount) 12
theorem bracket_midpoint (c : Nat) (h : c≥20000) :
 midpointDollars c * 100 ≤ c+10000 ∧ c < midpointDollars c*100+10000 := by
 unfold midpointDollars
 split <;> try omega
 split <;> omega
theorem fee_positive (c y : Nat) : ordinary c y ≥ 1 := by
 unfold ordinary feeRound; exact Nat.le_max_left ..
theorem monthly_no_loss (a : Nat) (h : 0<a) : feeProrated a 12=a := by
 unfold feeProrated feeRound; omega
theorem dollar_half_up (n : Nat) : feeRound (100*n+50) 100 = n+1 := by unfold feeRound; omega
def historicalExtra (commercial : Bool) (day : Date) :=
 !commercial && day.valid && 20090519≤day.stamp && day.stamp < 20110701
def primaryBP (commercial : Bool) (day : Date) : Option Nat :=
 if !day.valid || day.stamp < 20050101 then none
 else some (if historicalExtra commercial day then 100 else 65)
def changesMarket (used familyTransfer sellerInBusiness lessorEndTermToLessee : Bool) :=
 !(used && (familyTransfer && !sellerInBusiness || lessorEndTermToLessee))
structure Modification where
 trailerOrSemi : Bool
 regulatedCommercial : Bool
 chassisOrBody : Bool
 exemptEmissionsOrDisability : Bool
 temporaryCamperOrCarphoneNotOwned : Bool
 costExRepairsAndLikeEngine : Nat
 determinedDeclineDollars : Nat
def modifications (x : Modification) :=
 let applies := !x.trailerOrSemi && !x.exemptEmissionsOrDisability && !x.temporaryCamperOrCarphoneNotOwned
 (applies && x.regulatedCommercial && x.chassisOrBody && x.costExRepairsAndLikeEngine ≥ 2000,
  applies && x.determinedDeclineDollars≥200)
def paidYearUnchanged (usedCurrentlyRegistered paid : Bool) := usedCurrentlyRegistered && paid
def title_10701 : Article "CA:10701" :=
  ⟨CivicProperty.institution "Vehicle License Fee Law"⟩
def vehicleClass_10702 : Article "CA:10702" :=
  ⟨onFacts (fun registrationUnderVC : Bool => registrationUnderVC)⟩
def department_10703 : Article "CA:10703" :=
  ⟨CivicProperty.institution "Department of Motor Vehicles"⟩
def historical_10704 : Article "CA:10704" :=
  ⟨onFacts (fun withinVC5004 : Bool => withinVC5004)⟩
def registrationPeriod_10705 : Article "CA:10705" :=
  ⟨onFacts (fun q : Date × Date × Date =>
    let (day,firstOrRenewal,designatedEnd) := q
    firstOrRenewal.stamp≤day.stamp && day.stamp≤designatedEnd.stamp)⟩
def distribution_10706 : Article "CA:10706" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (expiryDesignated,smoothsVolume) := q
    expiryDesignated && smoothsVolume)⟩
def subject_10751 : Article "CA:10751" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (registrable,permitCoach,localPropertyTax,_bank) := q
    registrable || permitCoach && !localPropertyTax)⟩
def rate_10752 : Article "CA:10752" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Date =>
    let (applicable,nonPermanentTrailer,commercial,day) := q
    if applicable && nonPermanentTrailer then primaryBP commercial day else none)⟩
def coach_10752_1 : Article "CA:10752.1" :=
  ⟨onFacts (fun q : Bool × Date =>
    let (permitCoach,day) := q
    if permitCoach then primaryBP false day else none)⟩
def safety_10752_2 : Article "CA:10752.2" :=
  ⟨onFacts (fun q : Date × Bool =>
    let (day,commercial) := q
    if historicalExtra commercial day then 15 else 0)⟩
def price_10753 : Article "CA:10753" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Bool × Bool × Bool × Modification =>
    let (priceWithSellerChanges,excludedTaxes,used,closeFamily,sellerInBusiness,lessee,m) := q
    (!m.trailerOrSemi && changesMarket used closeFamily sellerInBusiness lessee,priceWithSellerChanges-excludedTaxes,modifications m))⟩
def calculatedValueCents_10753_2 : Article "CA:10753.2" :=
  ⟨onFacts (fun q : Nat × Bool × Nat =>
    let (costCents,coachSince1966,yearIndex) := q
    midpointDollars costCents * valuePercent coachSince1966 yearIndex)⟩
def coachValue_10753_3 : Article "CA:10753.3" :=
  ⟨onFacts (fun q : Nat × Nat × Bool × Nat =>
    let (costCents,yearIndex,repeat1976,priorValueCents) := q
    if repeat1976 then priorValueCents else midpointDollars costCents * valuePercent true yearIndex)⟩
def statement_10753_4 : Article "CA:10753.4" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (dealerPermitCoach,contractCertificateAttached,dmvComputedCostSeparated) := q
    dealerPermitCoach && !(contractCertificateAttached && dmvComputedCostSeparated))⟩
def special_10753_5 : Article "CA:10753.5" :=
  ⟨onFacts (fun assigned5004 : Bool => if assigned5004 then some 2 else none)⟩
def adaptation_10753_6 : Article "CA:10753.6" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (feePredatesAct,priorRegistration,qualifiedOwnerRequested,includedNecessaryCost,cost) := q
    if feePredatesAct || priorRegistration && !qualifiedOwnerRequested then cost else cost-includedNecessaryCost)⟩
def defer_10753_7 : Article "CA:10753.7" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (paid,currentRegisteredUsed,redetermine) := q
    (paidYearUnchanged currentRegisteredUsed paid, currentRegisteredUsed && redetermine))⟩
def proration_10755 : Article "CA:10755" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (annual,assignedMonths) := q
    feeProrated annual assignedMonths)⟩
def restart_10756 : Article "CA:10756" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (prior10781Or10782,ownershipEndsExemption) := q
    prior10781Or10782 && ownershipEndsExemption)⟩
def transfer_10757 : Article "CA:10757" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (paid,exception9563,departmentalError,additionalPaid) := q
    (paid && !exception9563,departmentalError && additionalPaid))⟩
def inLieu_10758 : Article "CA:10758" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (registrable,motorSaleStock,vacantCoachStock,nonbusiness5004,_registered) := q
    registrable || motorSaleStock || vacantCoachStock || nonbusiness5004)⟩
def rounding_10759 : Article "CA:10759" :=
  ⟨onFacts (fun q : Nat × Bool × Nat =>
    let (feeCents,penaltyDue,penaltyBP) := q
    let fee := feeRound feeCents 100
    (fee,if penaltyDue then feeRound (fee*penaltyBP) 10000 else 0))⟩
end TaxLaw.LicenseFees
