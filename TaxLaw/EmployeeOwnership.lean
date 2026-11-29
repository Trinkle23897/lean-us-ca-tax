import TaxLaw.SpecialSales

namespace TaxLaw.Disposition
open SourceReading

structure WorkerCooperative where
  partIofT : Bool
  employeesAreMemberMajority : Bool
  membersOwnVoteMajority : Bool
  boardMajorityByMemberOneVote : Bool
  majorityAllocatedByPatronageOrCapital : Bool

def workerOwned (w : WorkerCooperative) := w.partIofT && w.employeesAreMemberMajority &&
  w.membersOwnVoteMajority && w.boardMajorityByMemberOneVote && w.majorityAllocatedByPatronageOrCapital

structure Reinvestment where
  bought : Date
  cost : Nat
  domesticNongovernmentSecurity165g2 : Bool
  replacementIssuerC : Bool
  bank581OrInsuranceL : Bool
  activeFractionPPM : Nat
  adjustedPassiveLastYear : Nat
  receiptsLastYear : Nat
  sameIssuerOrParentSubsidiaryGroup : Bool

-- Fractions are exact when stated in ppm. Compute on the §304(c) group,
-- disregarding replacement shares, and remove old §954(c)(3) income.
def operatingSecurity (p : Reinvestment) := p.domesticNongovernmentSecurity165g2 &&
  (p.bank581OrInsuranceL || p.activeFractionPPM > 500000) &&
  4*p.adjustedPassiveLastYear ≤ p.receiptsLastYear && !p.sameIssuerOrParentSubsidiaryGroup

structure EmployeeSale where
  transferred : Date
  timelyElectionWithExtensionAndConsent4978and4979A : Bool
  ordinarySaleByUnderwriter : Bool
  issuerDomestic : Bool
  employer409lPrivateC : Bool
  planDistributionOrEmployeeOptionShares : Bool
  heldAtLeastThreeYears : Bool
  inCGross : Bool
  plan4975 : Bool
  worker : Option WorkerCooperative
  domesticRefinerOrProcessorFarmerMarketingCoop : Bool
  productsFromCoopOrFarmersPriorYearPPM : Nat
  minClassPPM : Nat
  valuePPM : Nat
  proceeds : Nat
  longGain : Nat
  purchases : List Reinvestment

inductive Jurisdiction where | federal | individualCA | companyCA
  deriving DecidableEq

def owns (s : EmployeeSale) (threshold : Nat) := s.minClassPPM ≥ threshold || s.valuePPM ≥ threshold
-- RTC §§18042(d), 24954.1 each override general state adoption.
def farmSale (j : Jurisdiction) (s : EmployeeSale) := j == .federal &&
  s.domesticRefinerOrProcessorFarmerMarketingCoop && s.productsFromCoopOrFarmersPriorYearPPM > 500000
def farmPath (j : Jurisdiction) (s : EmployeeSale) := farmSale j s && owns s 1000000
def hasBuyer (j : Jurisdiction) (s : EmployeeSale) :=
  (!farmSale j s && s.employer409lPrivateC && !s.inCGross && (s.plan4975 || s.worker.any workerOwned) && owns s 300000) ||
    farmPath j s
def esop (j : Jurisdiction) (s : EmployeeSale) :=
  s.transferred.valid2025 && !s.ordinarySaleByUnderwriter && s.issuerDomestic && !s.planDistributionOrEmployeeOptionShares &&
  s.heldAtLeastThreeYears && s.timelyElectionWithExtensionAndConsent4978and4979A && hasBuyer j s

def minus3 (s : Date) := ISO.afterMonths {s with year := s.year-1} 9

-- Restrict the RTC §18042(b) question to a confirmed replacement
-- C issuer. An uncertain reading is not a zero-dollar adjustment.
def withinReplacementScope (j : Jurisdiction) (s : EmployeeSale) :=
  j != .individualCA || !esop j s || s.purchases.all fun p =>
    !operatingSecurity p || p.cost == 0 || p.bought.stamp < (minus3 s.transferred).stamp ||
       (ISO.afterMonths s.transferred 12).stamp < p.bought.stamp || p.replacementIssuerC

def esopTerms (s : EmployeeSale) : Option (Nat × Nat × List Nat) :=
  let lo := minus3 s.transferred
  let hi := ISO.afterMonths s.transferred 12
  if !(lo.valid && hi.valid && s.transferred.valid && s.purchases.all (·.bought.valid)) ||
      s.longGain > s.proceeds then none
  else
    let costs := s.purchases.map fun p =>
      if operatingSecurity p && lo.stamp ≤ p.bought.stamp && p.bought.stamp ≤ hi.stamp then p.cost else 0
    let total := costs.sum
    let delay := Roll.postpone s.longGain s.proceeds total
    -- Pro rata reduction, exact numerators with common denominator,
    -- instead of sequential consumption. Ignore for market discount.
    some (s.longGain-delay,max 1 total,costs.map (· * delay))

theorem blocks_farm_extension (s : EmployeeSale) (corp : s.inCGross = true) :
    hasBuyer .individualCA s = false := by simp [hasBuyer,farmPath,farmSale,corp]

inductive ESOPExit where
  | sale | deemedSale (substantialAssetsOutsideOrdinaryAndControl304 : Bool)
  | death | gift | section1042
  | reorganization368 (controlsParty substitutedBasis : Bool)

def recaptureESOP (e : ESOPExit) (prior current : Nat) :=
  let taxable := match e with
    | .sale => true
    | .deemedSale control => control
    | .reorganization368 control sub => control && sub
    | _ => false
  if taxable then min prior current else 0

theorem controlled_reorganization (c sub : Bool) (a b : Nat) :
    recaptureESOP (.reorganization368 c sub) a b > 0 ↔
      c = true ∧ sub = true ∧ a > 0 ∧ b > 0 := by
  cases c <;> cases sub <;> simp [recaptureESOP]; omega

inductive PlanQuestion where
  | now (s : EmployeeSale)
  | later (e : ESOPExit) (prior current : Nat)
  | assessment (gainAndElection : Bool) (notifiedCostIntentOrFailure : Date)
  | caAdoption (beginYear : Nat)

inductive PlanAnswer where
  | purchases (recognizedAndBasisReductions : Option (Nat × Nat × List Nat))
  | minimumRecognized (amount : Nat)
  | doesNotExpireBefore (whenDue : Date)
  | adoption (active cSubstitution newerH farmersG : Bool)

-- IRC §1042(f). RTC §§17024.5(g) and 23051.5(g) adapt the
-- limitations period. A later ordinary expiry is not shortened.
def planMonths (j : Jurisdiction) : Nat := if j == .federal then 36 else 48

def esopReading (j : Jurisdiction) := direct
  (fun q : PlanQuestion => match q with
    | .now x => esop j x
    | .later .. => true
    | .assessment applicable d => applicable && d.valid && (ISO.afterMonths d (planMonths j)).valid
    | .caAdoption _ => j != .federal)
  (fun q => match q with
    | .now x => PlanAnswer.purchases (if withinReplacementScope j x then esopTerms x else none)
    | .later e x y => .minimumRecognized (recaptureESOP e x y)
    | .assessment _ d => .doesNotExpireBefore (ISO.afterMonths d (planMonths j))
    | .caAdoption year =>
      .adoption (year ≥ 1995) ((j == Jurisdiction.individualCA) && year ≥ 1998 && year < 2028)
        ((j == Jurisdiction.individualCA) && year ≥ 2028) false)

def planUS : Article "US:1042" := ⟨esopReading .federal⟩
def planCA : Article "CA:18042" := ⟨esopReading .individualCA⟩
def planCompany : Article "CA:24954" := ⟨esopReading .companyCA⟩

end TaxLaw.Disposition
