import TaxLaw.UnemploymentPrograms

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open California (Date)

namespace UIInstances
deriving instance Repr, ToJson, FromJson for Payroll.Account, Payroll.Experience, Payroll.Program, Payroll.No3309, Payroll.Reimburse
end UIInstances

structure StateExperience where
  facts : Payroll.Experience
  fundPartiallyPooled : Bool := false
  security : Bool := false
  guaranteedWeeks : Nat := 0
  guaranteedHours : Nat := 0
  guaranteedTermsComply : Bool := false
  multipleAccountTypes : Bool := false
  generalApproval3304 : Bool
  lawSubmitted : Option Date := none
  certifiedHighestRateBP : Nat
  voluntaryPayment : Option Date := none
  charityReimburses : Bool := false
  prohibitsRequiredRelief : Bool
  lateResponseCausedOverpayment : Bool := false
  patternOfLateResponses : Bool := false
  deriving Repr, ToJson, FromJson

def protectedHours (x : StateExperience) :=
  x.guaranteedTermsComply && 40≤x.guaranteedWeeks && x.guaranteedWeeks≤52 &&
    70≤x.guaranteedHours+x.guaranteedWeeks

def reducedUIRate (x : StateExperience) :=
  x.generalApproval3304 && Payroll.qualifies x.facts && x.facts.rateBP<x.certifiedHighestRateBP &&
    (match x.facts.account with
     | .guaranty _ => protectedHours x && x.security
     | .pool _ => x.prohibitsRequiredRelief
     | .reserve .. => true)

def experienceRows (x : StateExperience) : TradeRows :=
  let q := x.facts
  let on := reducedUIRate x
  let pool := match q.account with | .pool _ => true | _ => false
  let guaranteed := match q.account with | .guaranty _ => true | _ => false
  let reserve := match q.account with | .reserve .. => true | _ => false
  let date := Date.mk 2025 10 31
  let send := x.lawSubmitted.filter Date.valid
  let needed := x.lateResponseCausedOverpayment && x.patternOfLateResponses
  let paid := x.voluntaryPayment.filter (fun d =>
    d.valid && d.stamp≤(California.Statute.plusDays 120 ⟨2025,1,1⟩).stamp)
  let balance := ratioIf (on && q.measuredPayroll>0) q.balance q.measuredPayroll
  [[ratioIf on q.rateBP 10000],[traceIf (on && pool) "Experience pool"],[traceIf (on && guaranteed) "Guarantee account"],
   [traceIf (on && guaranteed) "Guaranty fulfilled"],[balance],[countIf guaranteed q.precedingYears],
   [traceIf (on && reserve) "Reserve account"],[traceIf (on && reserve) "Compensation payable"],
   [valueIf reserve (match q.account with | .reserve _ high => 5*high | _ => 0)],[balance],
   [countIf reserve q.precedingYears],[traceIf (on && q.cpeoForWorksite) "Collection and remittance permitted"],
   [ratioIf (on && q.precedingYears<3) q.rateBP 10000],[dateIf on date],
   [traceIf (x.multipleAccountTypes && on) "Certify only qualifying provisions"],
   [dateIf send.isSome (California.Statute.plusDays 30 (send.getD date))],
   [traceIf true "Definitions"],[traceIf reserve "Employer reserve"],[traceIf (pool && !x.fundPartiallyPooled) "Pool"],
   [traceIf (pool && x.fundPartiallyPooled) "Partial pool"],[traceIf guaranteed "Guaranteed employment account"],
   [countIf (guaranteed && protectedHours x) x.guaranteedHours],[traceIf (guaranteed && x.security) "Secured"],
   [countIf true 12],[valueIf (reserve || guaranteed) q.balance],[traceIf on "Annual computation"],
   [ratioIf on q.rateBP 10000],[dateIf paid.isSome (paid.getD date)],[traceIf x.charityReimburses "Reimbursement permitted"],
   [traceIf needed "No relief from charges"],[traceIf x.lateResponseCausedOverpayment "Fault"],
   [traceIf x.patternOfLateResponses "Pattern"],[traceIf true "Stricter state rules permitted"]]

structure StateUIAccount where
  state : CreditState
  wageBaseSubjectToUI : Nat
  experience : StateExperience
  timelyCents : Nat
  correctedTimelyWrongFundCents : Nat := 0
  lateCents : Nat := 0
  eligibleAcquisitionFromNonemployer : Bool := false
  predecessorContributionsAndCreditCents : Nat := 0
  deriving Repr, ToJson, FromJson

def stateUITimely (a : StateUIAccount) :=
  if a.experience.generalApproval3304 then a.timelyCents+a.correctedTimelyWrongFundCents else 0
def stateUILate (a : StateUIAccount) := if a.experience.generalApproval3304 then a.lateCents else 0

def stateUIExtra (a : StateUIAccount) :=
  let x := a.experience
  let hypothetical := Payroll.tax a.wageBaseSubjectToUI (min 540 x.certifiedHighestRateBP)
  let required := Payroll.tax a.wageBaseSubjectToUI x.facts.rateBP
  if reducedUIRate x then hypothetical-required else 0

def eligiblePredecessor (a : StateUIAccount) :=
  if a.eligibleAcquisitionFromNonemployer then a.predecessorContributionsAndCreditCents else 0

/-- Form 940 Schedule A for 2025. Only wages also subject to UI in that
    state enter its reduction column. -/
def stateReductionBP : CreditState → Nat
  | .california => 120 | .virginIslands => 450 | _ => 0

structure FUTAReturn where
  workers : List UIFirstWages
  accounts : List StateUIAccount
  noTrusteeFaultTitle11 : Bool := false
  depositsCents : Nat := 0
  deriving Repr, ToJson, FromJson

structure FUTABalance where
  federalWages : Nat
  caWagesForReduction : Nat
  virginIslandsWagesForReduction : Nat
  liability : Payroll.FUTA
  depositsCents : Nat
  dueCents : Nat
  overpaymentCents : Nat
  deriving Repr, DecidableEq, ToJson

def employer940 (x : FUTAReturn) : Option FUTABalance := do
  guard (decide (x.workers.map (·.employeeID)).Nodup)
  let wages := x.workers.flatMap firstWages
  let n := (wages.map (·.2)).sum
  let byState := fun k => ((wages.filter (fun p => p.1==k)).map (·.2)).sum
  let ca := byState .california
  let vi := byState .virginIslands
  guard (x.accounts.all (fun a =>
    a.state != .noStateCoverage && a.experience.facts.rateBP≤10000 &&
    stateUITimely a+stateUILate a≤Payroll.tax a.wageBaseSubjectToUI a.experience.facts.rateBP))
  let timely := (x.accounts.map stateUITimely).sum + (x.accounts.map eligiblePredecessor).sum
  let experience := (x.accounts.map stateUIExtra).sum
  let late := (x.accounts.map stateUILate).sum
  let gross := 6*n
  let limit := Payroll.tax n 540
  let available := limit-timely-experience
  let possible := min available late
  let allowed := if x.noTrusteeFaultTitle11 then possible else (9*possible+5)/10
  let reduction := Payroll.tax ca (stateReductionBP .california)+Payroll.tax vi (stateReductionBP .virginIslands)
  let credit := limit-(available-allowed)-reduction
  let net := gross-credit
  let result : Payroll.FUTA := ⟨gross,limit,experience,allowed,available-allowed,reduction,credit,net⟩
  return ⟨n,ca,vi,result,x.depositsCents,net-x.depositsCents,x.depositsCents-net⟩

def employerFUTARows (x : FUTAReturn) : TradeRows :=
  let a := employer940 x
  [[ratioIf a.isSome ((a.map (·.liability.grossCents)).getD 0) 100,
    valueIf a.isSome ((a.map (·.federalWages)).getD 0),checkIf a.isNone "Verify employee identity and contribution totals"]]

end TaxLaw.BusinessCreditsLaw
