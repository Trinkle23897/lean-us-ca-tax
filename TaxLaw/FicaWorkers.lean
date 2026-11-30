import TaxLaw.FicaGovernment

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw

inductive StatutoryWork where
  | qualifyingDriver | fullTimeLifeSales | homePiecework | qualifyingSales
  deriving Repr, BEq, ToJson, FromJson

inductive EmployeeKind3121 where
  | officer | commonLaw
  | statutory (kind : StatutoryWork) (personal : Bool) (substantialFacilities : Bool) (oneTime : Bool)
  | independent
  deriving Repr, BEq, ToJson, FromJson

def statutoryWork : EmployeeKind3121 → Option StatutoryWork
  | .statutory work true false false => some work
  | _ => none

inductive Employer3121 where
  | government | resident | partnership (residents total : Nat)
  | trust (allResident : Bool) | domesticCorporation | foreignPerson
  deriving Repr, BEq, ToJson, FromJson

def americanEmployer : Employer3121 → Bool
  | .partnership res n => n > 0 && res ≤ n && 3*res ≥ 2*n
  | .trust allRes => allRes
  | .foreignPerson => false
  | _ => true

structure Affiliate3121 where
  signedByAmericanEmployer : Bool
  corporation : Bool
  votesOrProfitsBPWhenAdded : Nat
  effectiveInServiceQuarter : Bool
  lostStatusInEarlierQuarter : Bool
  reported : Bool
  additionalMedicalTax3101b2Cents : Nat := 0
  additionsCents : Nat := 0
  actualCentsPaid : Nat := 0
  adjustmentUnavailable : Bool := false
  refundClaimWithinTwoYears : Bool := false
  deriving Repr, ToJson, FromJson

def effectiveAffiliate (a : Affiliate3121) :=
  a.signedByAmericanEmployer && 1000 ≤ a.votesOrProfitsBPWhenAdded &&
    a.votesOrProfitsBPWhenAdded ≤ 10000 && a.effectiveInServiceQuarter && !a.lostStatusInEarlierQuarter

inductive Citizenship3121 where
  | us | puertoRico | resident | other
  deriving Repr, BEq, ToJson, FromJson

inductive Voyage3121 where
  | none | usAircraft | usVessel | undocumentedExclusivelyQualifiedCrew | foreignShipOrAircraft
  deriving Repr, BEq, ToJson, FromJson

structure FicaLocation where
  worker : Citizenship3121 := .us
  employer : Employer3121 := .resident
  withinStatesOrTerritories : Bool := true
  americanContractOrPortCall : Bool := false
  voyageEmployedAboardAbroad : Voyage3121 := .none
  designatedByAgreement : Bool := false
  affiliate : Option Affiliate3121 := none
  contractWithUSGovernment : Bool := false
  qualifyingUSCorporationParent : Bool := false
  commonControlBP : Nat := 0
  certifiedEquivalentForeignTax : Bool := false
  deriving Repr, ToJson, FromJson

def coveredAffiliate (l : FicaLocation) :=
  !l.withinStatesOrTerritories && l.worker != .other && l.affiliate.any effectiveAffiliate

def federalContractPayroll (l : FicaLocation) :=
  !americanEmployer l.employer && l.contractWithUSGovernment && l.qualifyingUSCorporationParent &&
    l.commonControlBP > 5000 && !coveredAffiliate l && !l.certifiedEquivalentForeignTax

def deemedAmerican (l : FicaLocation) := americanEmployer l.employer || federalContractPayroll l

def foreignVoyageException (l : FicaLocation) :=
  l.voyageEmployedAboardAbroad == .foreignShipOrAircraft &&
    (!(l.worker == .us || l.worker == .puertoRico) || !deemedAmerican l)

def americanVoyage (l : FicaLocation) :=
  l.voyageEmployedAboardAbroad != .none && l.voyageEmployedAboardAbroad != .foreignShipOrAircraft

def placeCovered3121 (l : FicaLocation) :=
  !foreignVoyageException l && (l.withinStatesOrTerritories || l.designatedByAgreement ||
    (l.worker != .other && deemedAmerican l) || coveredAffiliate l ||
    (americanVoyage l && l.americanContractOrPortCall))

inductive FamilyWork where
  | unrelated | child | parent | spouse
  deriving Repr, BEq, ToJson, FromJson

structure FamilyJob where
  relationship : FamilyWork := .unrelated
  ageNow : Nat := 40
  minorDuringYear : Bool := false
  principalOccupation : Bool := true
  survivingOrDivorcedUnremarried : Bool := false
  weeksSpouseAtHomeIncapable : Nat := 0
  childInHomeAge : Option Nat := none
  weeksChildNeedsCare : Nat := 0
  deriving Repr, ToJson, FromJson

def parentCare (x : FamilyJob) :=
  (x.survivingOrDivorcedUnremarried || x.weeksSpouseAtHomeIncapable ≥ 4) &&
    x.childInHomeAge.any (fun age => age < 18 || x.weeksChildNeedsCare ≥ 4)

def minorHome (x : FamilyJob) (w : WorkSite) :=
  w == .privateHome && (x.minorDuringYear || x.ageNow < 18) && !x.principalOccupation

def relatedNonBusiness (x : FamilyJob) (w : WorkSite) :=
  let within := w == .privateHome || w == .otherNonbusiness || w == .farmNonbusiness
  within && ((x.relationship == .child && x.ageNow < 21) || x.relationship == .spouse ||
    (x.relationship == .parent && !(w == .privateHome && parentCare x)))

def exemptFamily (x : FamilyJob) (w : WorkSite) :=
  (x.relationship == .child && x.ageNow < 18) || minorHome x w || relatedNonBusiness x w

structure ChurchCoverage where
  churchOrSchool : Bool
  churchControlledExempt : Bool
  substantialSalesToPublic : Bool
  governmentAndSpecifiedSalesSupportBP : Nat
  timelyReligiousElectionUnrevoked : Bool
  missing6051Years : Nat
  failedToSupplyWhenRequested : Bool
  unrelatedBusiness : Bool
  deriving Repr, ToJson, FromJson

def qualifiedChurch (x : ChurchCoverage) :=
  x.churchOrSchool || (x.churchControlledExempt &&
    !(x.substantialSalesToPublic && x.governmentAndSpecifiedSalesSupportBP > 2500))

def churchExempt (x : ChurchCoverage) :=
  qualifiedChurch x && x.timelyReligiousElectionUnrevoked &&
    !(x.missing6051Years ≥ 2 && x.failedToSupplyWhenRequested) && !x.unrelatedBusiness

structure OrderCoverage where
  vowActiveNonretired : Bool
  -- Calendar quarters measured from the filing quarter.
  start : Int
  service : Int
  aliveAtFilingQuarterStart : Bool
  filingYear : Nat
  filingQuarter : Nat
  perquisitesCentsForMonth : Nat
  deriving Repr, ToJson, FromJson

def orderCovered (x : OrderCoverage) :=
  x.filingQuarter ≥ 1 && x.filingQuarter ≤ 4 && x.vowActiveNonretired && -20 ≤ x.start && x.start ≤ 1 && x.start ≤ x.service &&
    (x.service ≥ 0 || x.aliveAtFilingQuarterStart) &&
    (4*(x.filingYear : Int) + x.filingQuarter - 1 + x.service)/4 == 2025

def orderDue (x : OrderCoverage) : California.Date :=
  let first : California.Date := ⟨x.filingYear,3*x.filingQuarter,1⟩
  ISO.afterMonths {first with day := if x.filingQuarter == 1 then 30 else 31} 1

structure CatchShare where
  dependsOnCatch : Bool
  extraCashCentsPerTrip : Nat
  conditionalOnMinimumCatch : Bool
  traditionalAdditionalDutiesOnly : Bool
  -- Total crew counts and number of voyages per boat over the preceding four quarters.
  crewTotals : List (Nat × Nat)
  deriving Repr, ToJson, FromJson

def catchShareEligible (c : CatchShare) :=
  c.dependsOnCatch && (c.extraCashCentsPerTrip == 0 || (c.extraCashCentsPerTrip ≤ 10000 &&
    c.conditionalOnMinimumCatch && c.traditionalAdditionalDutiesOnly)) &&
    !c.crewTotals.isEmpty && c.crewTotals.all (fun p => p.2 > 0 && p.1 < 10*p.2)

inductive Military3121 where
  | regular | retired | fleetReserve | cadet | rotc (trainingDays : Nat)
  | orderedTravel (provisional : Bool) | temporaryCoastReserve
  deriving Repr, BEq, ToJson, FromJson

def uniformed3121 : Military3121 → Bool
  | .rotc days => days ≥ 14
  | .temporaryCoastReserve => false
  | _ => true

inductive PayrollJob where
  | ordinary | temporaryForeignFarm | studentClubDomestic
  | ministry | orderDuties (order : Option OrderCoverage) | church (body : ChurchCoverage)
  | railroad | enrolledAttending (supportOrg : Bool) (stateCoverage : Bool)
  | foreignGovernment | foreignInstrumentality (similarCertified : Bool)
  | approvedStudentNurse | minorPaperDelivery | fixedPricePaperSales
  | international (transfer3582 : Bool) (coveredBefore : Bool) (reemploymentRights : Bool)
  | sharecropBasedOnOutput | temporaryPhilippineGuam | visaFJMQExempt | catchShare (facts : CatchShare)
  | tribalCouncil (agreement218A : Bool)
  | uniformed (status : Military3121) (inactiveTraining : Bool) (unpaidLeave : Bool) (basicOr206Pay : Nat)
  | peaceCorps (allowances5or6 : Nat)
  | crewLeader | furnishedByLeader
  deriving Repr, ToJson, FromJson

def specialEmployment : PayrollJob → Bool
  | .uniformed s inactive unpaid _ => uniformed3121 s && (inactive || !unpaid)
  | .peaceCorps _ | .international true true true => true
  | .orderDuties o => o.any orderCovered
  | _ => false

def excludedOccupation (job : PayrollJob) (age : Nat) : List Nat × Bool :=
  match job with
  | .temporaryForeignFarm => ([53],true)
  | .studentClubDomestic => ([54],true)
  | .ministry => ([110],true)
  | .orderDuties o => ([110],!o.any orderCovered)
  | .church c => ([111],churchExempt c)
  | .railroad => ([112],true)
  | .enrolledAttending org state => ([113,if org then 115 else 114,116],!state)
  | .foreignGovernment => ([117],true)
  | .foreignInstrumentality ok => ([118,119,120],ok)
  | .approvedStudentNurse => ([121],true)
  | .minorPaperDelivery => ([122],age < 18)
  | .fixedPricePaperSales => ([123],true)
  | .international .. => ([124],!specialEmployment job)
  | .sharecropBasedOnOutput => ([125,126,127,128],true)
  | .temporaryPhilippineGuam => ([130],true)
  | .visaFJMQExempt => ([131],true)
  | .catchShare c =>
    let extra := if c.extraCashCentsPerTrip == 0 then [] else [134,135,136]
    ([132,133,137,138,139,144] ++ extra,catchShareEligible c)
  | .tribalCouncil agreement => ([143],!agreement)
  | .uniformed .. => ([],!specialEmployment job)
  | _ => ([],false)

structure FicaWorker where
  kind : EmployeeKind3121 := .commonLaw
  location : FicaLocation := {}
  civil : CivilFica := {}
  family : FamilyJob := {}
  job : PayrollJob := .ordinary
  deriving Repr, ToJson, FromJson

def covered218 (x : FicaWorker) :=
  x.civil.agreement218 || match x.job with | .tribalCouncil b => b | _ => false

def employee3121 (x : FicaWorker) : Bool :=
  match x.job with
  | .crewLeader => false
  | .furnishedByLeader => true
  | _ => x.kind == EmployeeKind3121.officer || x.kind == EmployeeKind3121.commonLaw || (statutoryWork x.kind).isSome ||
      covered218 x || specialEmployment x.job

def ordinaryFicaCoverage (x : FicaWorker) (w : WorkSite) :=
  employee3121 x && placeCovered3121 x.location && !exemptFamily x.family w &&
    !(excludedOccupation x.job x.family.ageNow).2

theorem public_and_private_home_tests :
    exemptFamily {relationship := .child,ageNow := 18} .ordinary = false ∧
    exemptFamily {relationship := .child,ageNow := 18} .privateHome = true ∧
    exemptFamily {relationship := .parent,childInHomeAge := some 12, weeksSpouseAtHomeIncapable := 4} .privateHome = false := by decide +kernel

theorem catch_share_at_ten_crew :
    catchShareEligible ⟨true,10000,true,true,[(29,3)]⟩ = true ∧
    catchShareEligible ⟨true,10000,true,true,[(30,3)]⟩ = false := by decide +kernel

end TaxLaw.BusinessCreditsLaw
