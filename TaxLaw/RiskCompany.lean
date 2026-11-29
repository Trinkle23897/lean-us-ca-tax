import TaxLaw.AtRisk

namespace TaxLaw.Passive

def closeCorporation (maxByAtMostFiveInLastHalfBps : Nat) :=
  decide (5000 < maxByAtMostFiveInLastHalfBps)

def ordinaryLeasing (eligibleSection1245Leasing : Bool) (groupGross leasingGross : Nat) :=
  eligibleSection1245Leasing && 0 < groupGross && 2*leasingGross ≥ groupGross

def largeLessor (gross leasingGross : Nat) := 0 < gross && 5*leasingGross ≥ 4*gross

structure GroupPeriod where
  fullTimeDuringEntireYear : Nat
  transactionsByQualifiedMembers : Nat
  qualifiedReceipts : Nat

def enoughLessors (g : GroupPeriod) :=
  3 ≤ g.fullTimeDuringEntireYear && 5 ≤ g.transactionsByQualifiedMembers &&
    g.qualifiedReceipts ≥ 1000000

def qualifiedMember (priorTwoAndCurrent : List (Bool × Nat × Nat)) :=
  priorTwoAndCurrent.length == 3 &&
    priorTwoAndCurrent.all (fun y => y.1 && largeLessor y.2.1 y.2.2)

def specialGroup (controlled ordinaryRuleApplies : Bool) (priorTwoAndCurrent : List GroupPeriod) :=
  controlled && !ordinaryRuleApplies && priorTwoAndCurrent.length == 3 && priorTwoAndCurrent.all enoughLessors

def leasingException (separateLeasing qualifiedGroup ordinary : Bool) (gross leasingGross : Nat) :=
  separateLeasing && (ordinary || (qualifiedGroup && largeLessor gross leasingGross))

def corporatePartner (generalPartner : Bool) (profits losses capitalFMV netWorth : Nat) :=
  generalPartner && 1000 ≤ profits && 1000 ≤ losses &&
    (500000 ≤ capitalFMV || netWorth ≤ 10*capitalFMV)

def excluded (equipmentLeasing mediaAsset fullyAtRisk licensedBroadcast : Bool) :=
  equipmentLeasing || (mediaAsset && !fullyAtRisk && !licensedBroadcast)

structure Staff where
  active : Bool
  throughoutAtLeastOneManagingFullTime : Bool
  qualifiedCorporatePartnerThroughoutOneManager : Bool
  nonownersFullTimeThroughout : Nat
  grossIncluding103IfBank : Nat
  expenses162404ExOwnerFamilyPlusBankDepositor163591 : Nat
  qualifiedLifeInsurerInsuranceBusiness : Bool
  excludedBusiness : Bool

def nonowner (largestIncludingModified318 : Nat) := largestIncludingModified318 ≤ 500

def qualified (s : Staff) (ignoreExcluded : Bool) :=
  s.active && (s.throughoutAtLeastOneManagingFullTime || s.qualifiedCorporatePartnerThroughoutOneManager) &&
    3 ≤ s.nonownersFullTimeThroughout &&
    (s.qualifiedLifeInsurerInsuranceBusiness ||
      100*s.expenses162404ExOwnerFamilyPlusBankDepositor163591 > 15*s.grossIncluding103IfBank) &&
    (ignoreExcluded || !s.excludedBusiness)

def corporateRestriction (close personalHolding service equipmentException : Bool) (x : Staff) :=
  close && !equipmentException && (personalHolding || service || !qualified x false)

def groupLossShared (holding service : Bool) := !holding && !service

def corporateParticipation (close service : Bool) (shareBps : Nat) (s : Staff) :=
  5000 < shareBps || (close && !service && qualified s true)

def corporateRealty (ca close : Bool) (materialRealtyGross total : Nat) :=
  !ca && close && 2*materialRealtyGross > total

theorem services_require_owners (s : Staff) (owners : Nat) (close : Bool) :
    (corporateParticipation close true owners s = true ↔ owners > 5000) ∧
    groupLossShared false true = false := by simp [corporateParticipation,groupLossShared]

theorem two_employee_tests (s : Staff) (forbidden : s.excludedBusiness = true)
    (staffed : qualified s true = true) :
    corporateRestriction true false false false s = true ∧
    corporateParticipation true false 0 s = true := by
  simp [corporateRestriction,corporateParticipation,qualified,forbidden] at *; grind

theorem lessor_boundaries (n : Nat) (pos : n > 0) :
    ordinaryLeasing true (2*n) n = true ∧
    largeLessor (5*n) (4*n) = true ∧ largeLessor (5*n) (4*n-1) = false := by
  simp [largeLessor,ordinaryLeasing]; omega

end TaxLaw.Passive
