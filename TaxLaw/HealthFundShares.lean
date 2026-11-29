import TaxLaw.TradeViolations
namespace TaxLaw.Stamped
open SourceReading Procedure Merchants Lean
def surtaxShares (balance : Nat) :=
 [20*balance,35*balance,10*balance,5*balance,5*balance,25*balance]
def healthcareShares (balance : Nat) :=
 [8200*balance,1105*balance,195*balance,500*balance]
theorem public_accounts (n : Nat) :
 (surtaxShares n).sum = 100*n ∧ (healthcareShares n).sum = 10000*n := by
 simp [surtaxShares,healthcareShares]; omega
def openingQuarter (start : Date) (days : Nat) := SalesAct.nextQuarter (plus days start)
def preexisting (year : Nat) (time : Date) (seconds : Nat) :=
 time.stamp>10000*year+101 || (time.stamp==10000*year+101 && seconds≥60)
def exemptDisclosure (consent compelled : Bool) := consent || compelled
def preparerOffense (preparer knowingOrReckless legalException disclosed consent compelled misused : Bool) :=
 preparer && knowingOrReckless && !legalException && ((disclosed && !exemptDisclosure consent compelled) || misused)
theorem consent_does_not_cure_misuse (disclosed consent compelled : Bool) :
 preparerOffense true true false disclosed consent compelled true=true := by simp [preparerOffense]
def allowed_30122 : Article "CA:30122" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (education,research,medicalUnfunded,publicResources,accountPermits) := q
    accountPermits && (education || research || medicalUnfunded || publicResources))⟩
def sixAccounts_30124 : Article "CA:30124" :=
  ⟨onFacts (fun netAfterRefundsAndSpecifiedExpenses : Nat => surtaxShares netAfterRefundsAndSpecifiedExpenses)⟩
def supplement_30125 : Article "CA:30125" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (articlePurpose,supplements,qualifiedGovernmentLoan,pmiaRate) := q
    (articlePurpose && supplements,if qualifiedGovernmentLoan then some pmiaRate else none))⟩
def annual_30126 : Article "CA:30126" :=
  ⟨onFacts (fun year : Nat => (California.Date.mk year 3 1,California.Date.mk year 7 1,California.Date.mk (year+1) 6 30))⟩
def annual_30131_5 : Article "CA:30131.5" :=
  ⟨annual_30126.rule⟩
def effective_30128 : Article "CA:30128" :=
  ⟨onFacts (fun d : Date => d.stamp≥19890101)⟩
def inventory_30129 : Article "CA:30129" :=
  ⟨onFacts (fun q : Bool × Date × Nat =>
    let (dealerOrDistributorPossessesOrControls,d,seconds) := q
    dealerOrDistributorPossessesOrControls && preexisting 1989 d seconds)⟩
def inventory_30131_6 : Article "CA:30131.6" :=
  ⟨onFacts (fun q : Bool × Date × Nat =>
    let (dealerOrDistributorPossessesOrControls,d,seconds) := q
    dealerOrDistributorPossessesOrControls && preexisting 1999 d seconds)⟩
def amend_30130 : Article "CA:30130" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat × Nat =>
    let (purposeAligned,yesHouse,membersHouse,yesSenate,membersSenate) := q
    purposeAligned && 5*yesHouse≥4*membersHouse && 5*yesSenate≥4*membersSenate)⟩
def floorStock_30130_52 : Article "CA:30130.52" :=
  ⟨onFacts (fun q : Date × Nat × Nat × Nat × Nat =>
    let (effective,retailerWholesalerSticksHeld,distributorStamps10,stamps20,stamps25) := q
    (openingQuarter effective 90,openingQuarter effective 180,10*retailerWholesalerSticksHeld,100*distributorStamps10+200*stamps20+250*stamps25))⟩
def healthFund_30130_53 : Article "CA:30130.53" :=
  ⟨onFacts (fun q : Int × Int =>
    let (articleRevenue,statutoryRefunds) := q
    articleRevenue-statutoryRefunds)⟩
def backfill_30130_54 : Article "CA:30130.54" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (affectedFundDirectLoss,affectedStateLocalSalesDirectLoss) := q
    affectedFundDirectLoss+affectedStateLocalSalesDirectLoss)⟩
def allocate_30130_55 : Article "CA:30130.55" :=
  ⟨onFacts healthcareShares⟩
def audit_30130_56 : Article "CA:30130.56" :=
  ⟨onFacts (fun independentAudit : Date => months independentAudit 24)⟩
def limits_30130_57 : Article "CA:30130.57" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (annualAfter54b,boardActual,annualAuditorCost,agencyReceipts) := q
    (min boardActual (annualAfter54b/20),min annualAuditorCost 400000,agencyReceipts/20))⟩
def reference_30130_58 : Article "CA:30130.58" :=
  ⟨onFacts (fun expressDate : Option Date => expressDate.getD (California.Date.mk 2016 1 1))⟩
def children_30131 : Article "CA:30131" :=
  ⟨CivicProperty.institution "Establish California Children and Families Trust Fund exclusively to implement the Act."⟩
def definitions_30131_1 : Article "CA:30131.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (cigarette30003At19970101,product30121AsAmended2016) := q
    (cigarette30003At19970101,product30121AsAmended2016))⟩
def trust_30131_3 : Article "CA:30131.3" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Nat =>
    let (revenues,refunds,actualAdministrativeCosts,transfer130105) := q
    revenues-refunds-actualAdministrativeCosts-transfer130105)⟩
def loan_30131_4 : Article "CA:30131.4" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat =>
    let (purpose,additional,authorizedLoan,interference,ratePPM) := q
    (purpose && additional,if authorizedLoan && !interference then some (11*ratePPM,10) else none))⟩
def staff_30452 : Article "CA:30452" :=
  ⟨CivicProperty.institution "Board may employ necessary staff and designate representatives for hearings and duties."⟩
def records_30453 : Article "CA:30453" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (distributor,caDealerCarrierOrStorage,prescribedFormAndPeriodMet) := q
    (distributor || caDealerCarrierOrStorage) && !prescribedFormAndPeriodMet)⟩
def additional_30454 : Article "CA:30454" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (requiredUnderSectionOrFederal376,electronic,authenticated) := q
    requiredUnderSectionOrFederal376 && !(electronic && authenticated))⟩
def secret_30455 : Article "CA:30455" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (coveredProtectedData,authorizedSpecialInterestScope,interstateShipmentExchange,otherPermitted) := q
    if coveredProtectedData && !(authorizedSpecialInterestScope || interstateShipmentExchange || otherPermitted) then some (1000,12) else none)⟩
def preparer_30455_5 : Article "CA:30455.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Bool =>
    let (preparer,knowing,exception,disclosed,consent,compelled,otherUse) := q
    if preparerOffense preparer knowing exception disclosed consent compelled otherUse then some (1000,12,true) else none)⟩
def transmit_30461 : Article "CA:30461" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (netOrdinary,amount30474) := q
    (netOrdinary,amount30474))⟩
def breast_30461_6 : Article "CA:30461.6" :=
  ⟨onFacts (fun qualifyingPost1993Sticks : Nat => (qualifyingPost1993Sticks,9*qualifyingPost1993Sticks,10*qualifyingPost1993Sticks,20))⟩
def monthly_30462 : Article "CA:30462" :=
  ⟨onFacts (fun q : Nat × Nat × Date =>
    let (deposit,refunds,date) := q
    (deposit-refunds,monthEndAfter date 0))⟩
def estimate_30462_1 : Article "CA:30462.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat × Nat =>
    let (cityApplied,adequateInformation,exercisedDiscretion,reasonableCharge,actualCost) := q
    if cityApplied && adequateInformation && exercisedDiscretion then min reasonableCharge actualCost else 0)⟩
end TaxLaw.Stamped
