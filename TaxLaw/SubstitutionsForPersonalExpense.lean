import TaxLaw.FederalRateYears
import TaxLaw.SpouseMaintenance
import TaxLaw.PrincipalHomeAndUtility
import TaxLaw.ClosingAssetsAndCompensation
import TaxLaw.RetirementContributionLimit
import TaxLaw.KindsOfLoss
import TaxLaw.DisasterOrSuspension
import TaxLaw.HealthDeductionsByMonth
import TaxLaw.ElectionForMineralCosts
import TaxLaw.DeductionUnder193
import TaxLaw.ResearchPaymentsAndOffsets

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

def statePayer (x : ReceiptsLaw.Agreement) : List EstimateLine :=
  let n := ReceiptsLaw.regularPayment true true x
  let pre := Alimony.old x.instrument true x.paid.day
  [baseLine (n.isSome && pre) (n.getD 0) ++
     missingEstimate n.isNone "Check payment and instrument dates under former section 215",
   baseLine (n.isSome && !pre) 0]

theorem maintenance_on_both_returns (x : ReceiptsLaw.Agreement) (outside682 : ¬x.excludedTrust682) :
    ReceiptsLaw.regularPayment true true x = ReceiptsLaw.regularPayment false true x := by
  simp [ReceiptsLaw.regularPayment, outside682]

structure SameYearLimit where
  provision : RetirementLaw.LimitClause
  employee401c1 : Bool
  year : Nat
  federalYear : Nat
  federalCompensation : Nat
  deriving Repr, ToJson, FromJson

def compensationRows (q : SameYearLimit) : List EstimateLine :=
  let v := RetirementLaw.stateCompensation (q.provision,q.employee401c1,q.federalCompensation)
  let amount := fun (yes : Bool) => baseLine (yes && v.isSome && q.year==q.federalYear) (v.getD 0)
  [amount true ++ missingEstimate (v.isSome && q.year != q.federalYear) "Use the same year's federal amount",
   amount (q.provision==.ira219),amount (q.provision==.coverage162l || q.provision==.retirement404)]

def expenseLossChanges (x : Disaster.StateAdjustment × Casualty.Facts × Nat) : List EstimateLine :=
  let r := (Casualty.check x.2.1 x.2.2).toOption
  let absent := fun (a : Disaster.StateAdjustment) =>
    taxLine (x.1==a && DamageLaw.excepted a) "Disregard this federal provision"
  let item := (r.map (fun c => c.california.additionalIfItemizing+c.california.usableEitherElection)).getD 0
  [absent .oldDisaster165h3,absent .limitation165h5 ++ baseLine r.isSome item ++
     missingEstimate r.isNone "Review losses, dates and disaster attribution before aggregating",
   absent .tcja11028c,absent .CAA304EE,absent .disasterAct2]

def caEmergencyDeduction (q : DamageLaw.StateLoss × DamageLaw.Disclosures) : List EstimateLine :=
  let v := DamageLaw.electedLocally false q.1
  let a := v.governorPathApplies
  let claim := v.priorYearAndCeiling
  let earlier := claim.getD (0,0)
  let filing := DamageLaw.legislativeCount q.2
  let n := filing.isSome
  let count := numbers n (filing.getD (0,0)).2
  [baseLine a q.1.claim.resultingLoss,
   numbers claim.isSome earlier.1 ++ baseLine claim.isSome earlier.2,
   taxLine a "Apply election deadline notwithstanding section 18572",
   taxLine v.preventDiminutionOfAttributableNOL "Preserve the attributable NOL deduction",
   taxLine n "Report individual and corporate relief under section 41",
   taxLine a "Support owners facing business or personal destruction",count,
   quarterDate n ⟨q.2.year,5,1⟩ ++ count,
   taxLine n "Section 19542 permits this disclosure to the Legislature",
   quarterDate true ⟨2029,12,1⟩]

structure ContributionInJanuary where
  paid : California.Date
  cash : Bool
  indianOceanVictimRelief : Bool
  deductible17201 : Bool
  elect2004 : Bool
  deriving Repr, ToJson, FromJson

def tsunamiDeduction (q : ContributionInJanuary) : List EstimateLine :=
  let qualifying := q.cash && q.indianOceanVictimRelief && q.deductible17201
  let back := qualifying && q.elect2004 && q.paid.year==2005 && q.paid.month==1
  [quarterDate (q.paid.valid && q.deductible17201) (if back then ⟨2004,12,31⟩ else q.paid),
   taxLine qualifying "Cash contribution for relief from the December 2004 tsunami"]

def publicUtilityDebt (h : AnnualTaxLaw.HomeEnergy) : List EstimateLine :=
  let r := AnnualTaxLaw.utilityAmount h
  let f := AnnualTaxLaw.financed h
  let loan := f.publicCompany9604dFinancesAcquisitionInstallation
  let house := f.onQualifiedResidence163h4AInCalifornia
  let certified := f.certifiedImprovement399_4a2
  let zone := match h.category with | .otherEfficiencyImprovement => false | _ => true
  let ok := r.requires1098OrSimilarNotice
  [baseLine true r.amountOnScheduleCA27,taxLine true "Apply the equipment, lender and residence definitions",
   taxLine certified "Utility certified efficiency improvement installed or applied",
   taxLine (certified && AnnualTaxLaw.heaterEligible h.category) "Nonexclusive equipment list",
   taxLine (zone && AnnualTaxLaw.heaterEligible h.category) "Gas CEC or wood EPA certification",
   taxLine loan "Publicly owned utility within PUC 9604(d)",taxLine house "California qualified residence",
   taxLine ok "Acquisition and installation financed by authorized utility",
   taxLine r.precludesOtherDeductionOrInterestCredit "No second deduction",
   taxLine ok "Utility must issue 1098 or similar eligibility notice",
   taxLine r.precludesOtherDeductionOrInterestCredit "Replaces purchase-interest credit",
   taxLine true "Encourage written information, including possible homeowner loan treatment",
   taxLine true "Legislature to inquire about federal treatment of Sacramento district financing"]

structure LicensedExpense where
  periodStart : California.Date
  division10Activity : Bool
  licensee : Bool
  otherwiseBlocked280E : Nat
  deriving Repr, ToJson, FromJson

def licenseExpenseLines (q : LicensedExpense) : List EstimateLine :=
  let covered := q.licensee && q.division10Activity
  let pre := q.periodStart
  let lifted := covered && 2020 ≤ pre.year && pre.year < 2030
  [baseLine pre.valid (if lifted then q.otherwiseBlocked280E else 0),
   taxLine covered "Within both Division 10 definitions", quarterDate true ⟨2030,12,1⟩]

structure MatchedMSA where
  year : Nat
  sameTaxpayerFiled : Bool
  federalYear : Nat
  federalAllowed : Nat
  taxableDistribution : Nat
  amountExcepted : Nat
  deriving Repr, ToJson, FromJson

def stateArcherRows (q : MatchedMSA) : List EstimateLine :=
  let matched := AnnualTaxLaw.msaTaxYear (q.sameTaxpayerFiled,q.federalYear,q.year)
  let current : Bool := 2016 ≤ q.year
  let extra := current && q.amountExcepted ≤ q.taxableDistribution
  [baseLine matched q.federalAllowed ++ missingEstimate (!matched) "Identify deduction on individual's same-year federal return",
   [clause extra False (.rate 1 8),
    clause extra False (.fractionalDollars (q.taxableDistribution-q.amountExcepted) 8)] ++
      missingEstimate (!extra) "Confirm distribution year, scope and excepted amount",
   taxLine current "Apply amended disbursement rate"]

def mortgageLimits (v : AnnualTaxLaw.Premium × (Interest.Split × Bool × Nat) × Nat) : List EstimateLine :=
  [baseLine true 0,
   baseLine true (AnnualTaxLaw.limitsForHome true v.2.1),
   taxLine true "Do not cap business interest under 163(j)" ++ baseLine true v.2.2]

def mineralOutlays (v : MinimumLaw.LocalCost × MinimumLaw.Well × California.Date) : List EstimateLine :=
  let i := MinimumLaw.depreciationOnly v.1
  let d := MinimumLaw.excludedIDC v.2
  [baseLine i.isSome (i.getD 0) ++ missingEstimate (v.1.qualifiesAsInjectant193 && i.isNone) "Check depreciation against outlay",
   taxLine (d==some true) "Disallow section 263(c) election" ++
     taxLine (d==some false) "Outside California oil and gas restriction" ++ missingEstimate d.isNone "Check cost date"]

def districtAndOffsets (p : Bool × Bool × Research.Offset) : List EstimateLine :=
  let r := ExpenseLaw.coordinated .caPerson (.regular,p.2.2)
  [taxLine p.1 "Apply travel provisions under 162(a)(2)",
   taxLine (p.1 && p.2.1) "District residence is tax home",taxLine p.1 "Disregard 162(h)",
   taxLine true "Disregard employment credit rule of 280C(a)",
   baseLine true r.reducesExpense,baseLine true r.earned]

def employeeExceptions (q : AnnualTaxLaw.Officer × Expense.Contract) : List EstimateLine :=
  let p := AnnualTaxLaw.writtenPay true q.2
  [taxLine p.1 "Apply binding-contract protection" ++ baseLine true p.2,
   taxLine (AnnualTaxLaw.officer true q.1) "Covered under other employee categories" ++
   taxLine (q.1.oneOfFiveAdditional && !AnnualTaxLaw.officer true q.1) "Additional five alone do not establish coverage"]

-- The amounts below are the disallowance, with no offset between categories.
def recoupmentFees (q : Nat × Nat × Nat) : List EstimateLine :=
  [baseLine true (q.1+q.2.1+q.2.2),baseLine true (q.1+q.2.1),baseLine true q.2.2]

theorem heater_and_election :
    (AnnualTaxLaw.utilityAmount (AnnualTaxLaw.energyLoan false)).amountOnScheduleCA27 = 0 ∧
    (AnnualTaxLaw.utilityAmount (AnnualTaxLaw.energyLoan true)).amountOnScheduleCA27 = 2800 ∧
    (DamageLaw.electedLocally false (DamageLaw.currentClaim false 15)).priorYearAndCeiling = some (2024,33000) ∧
    (DamageLaw.electedLocally false (DamageLaw.currentClaim false 16)).priorYearAndCeiling = none := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
