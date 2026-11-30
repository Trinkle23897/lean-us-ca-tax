import TaxLaw.LendersAnnualReturns
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.RealEstateLaw
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)
open ReturnsData

inductive CollateralEvent where
 | acquired (inSatisfaction : Bool)
 | abandoned (saleExpectedWithinThreeMonths beganWithinThreeMonths : Bool)
 | thirdPartyTransfer (treatedAsAbandonment : Bool)
 | seniorForeclosure (securityImpairedAndKnown : Bool)
 deriving Repr, ToJson, FromJson

structure CollateralReport where
  currentLenderOrAgent : Bool
  businessLoan : Bool
  government : Bool
  personalGoodsOfIndividual : Bool
  businessOrInvestmentUse : Bool
  abroad : Bool
  swornForeignExemption : Bool
  knowsFalse : Bool
  acquisitionOrFirstKnowledge : Date
  event : CollateralEvent
  debtCents : Nat
  satisfiedCents : Nat
  deriving Repr, ToJson, FromJson

-- A sale begun on time has its own reporting event upon acquisition or sale.
def effectiveEvent (q : CollateralReport) : Option Date :=
  match q.event with
  | .abandoned true true => none
  | .abandoned true false => some (Procedure.months q.acquisitionOrFirstKnowledge 3)
  | .acquired false | .thirdPartyTransfer false | .seniorForeclosure false => none
  | _ => some q.acquisitionOrFirstKnowledge

def exemptAbroad (q : CollateralReport) :=
  q.abroad && q.swornForeignExemption && !q.knowsFalse

def needsAcquisition (q : CollateralReport) :=
  let acquired := match q.event with | .acquired _ => true | _ => false
  q.currentLenderOrAgent && !exemptAbroad q && (effectiveEvent q).any (·.year == 2025) &&
    reportLoan ⟨q.businessLoan || q.government,acquired,!acquired,
                q.personalGoodsOfIndividual,q.businessOrInvestmentUse⟩

theorem personal_chattel_no_A (q : CollateralReport)
    (h : q.personalGoodsOfIndividual) (i : !q.businessOrInvestmentUse) :
    needsAcquisition q=false := by
  simp [needsAcquisition,reportLoan,h] at *
  grind

theorem known_false_no_exemption (q : CollateralReport) (h : q.knowsFalse) :
    exemptAbroad q=false := by simp [exemptAbroad,h]

structure TestIncome where
  allCents : Nat
  lendingCents : Nat
  deriving Repr, ToJson, FromJson

def lenderBelow (pct limitDollars : Nat) (x : TestIncome) :=
   100*x.lendingCents < pct*x.allCents && x.lendingCents < limitDollars*100

-- Most recent first. Test years end before July 1 of the prior calendar year.
inductive LendingHistory where
 | newEntity (holdsLoansForAnother : Bool)
 | didNotHaveToFileLastYear (latest : TestIncome)
 | priorFiler (latest second third : TestIncome)
 deriving Repr, ToJson, FromJson

def smallLender : LendingHistory → Bool
 | .newEntity holds => !holds
 | .didNotHaveToFileLastYear x => lenderBelow 15 5000000 x
 | .priorFiler x y z => [x,y,z].all (lenderBelow 10 3000000)

theorem threshold_is_strict (x : TestIncome)
    (h : 500000000 ≤ x.lendingCents ∨ 15*x.allCents ≤ 100*x.lendingCents) :
    smallLender (.didNotHaveToFileLastYear x)=false := by
  simp [smallLender,lenderBelow]
  omega

inductive DischargingEntity where
 | federalAgency3701 (submittedSufficientInformation : Bool)
 | financialInstitution581or591 | creditUnion | depositOrFederalExecutiveAgency
 | corporateSubsidiary (supervisedAndExaminedThroughAffiliation : Bool)
 | regularLenderOnly (financesOwnNonfinancialSales : Bool) (years : LendingHistory)
 | other
 deriving Repr, ToJson, FromJson

inductive DebtReporter where
 | creditor | designatedOfficer | secretaryAndCopyToAgency
 deriving Repr, ToJson, DecidableEq

def responsibleCreditor : DischargingEntity → Option DebtReporter
 | .federalAgency3701 true => some .secretaryAndCopyToAgency
 | .federalAgency3701 false | .depositOrFederalExecutiveAgency => some .designatedOfficer
 | .other | .corporateSubsidiary false => none
 | .regularLenderOnly seller years =>
     if seller || smallLender years then none else some .creditor
 | _ => some .creditor

inductive ReleaseKind where
 | bankruptcy (recordsShowBusinessOrInvestment : Bool) (firstDeterminedYear : Nat)
 | collectionLimitations (defenseUpheldAndAppealPeriodExpired : Bool)
 | relatedParty (transferDesignedToAvoidForm : Bool)
 | releasedCodebtor (remainingFullyLiable : Bool)
 | guarantor | eligibleStudentLoan2025 | ordinaryIdentifiableEvent
 | actualBeforeIdentifiableEvent (fileEarly : Bool)
 deriving Repr, ToJson, FromJson

structure DebtReport where
  entity : DischargingEntity
  kind : ReleaseKind
  discharge : Date
  debtReportableForThisCreditorCents : Nat
  alreadyReported : Bool
  deriving Repr, ToJson, FromJson

def debtReportYear (q : DebtReport) : Option Nat :=
  let y := q.discharge.year
  match q.kind with
  | .bankruptcy true first => some (max first y)
  | .bankruptcy false _ | .collectionLimitations false | .relatedParty false
  | .releasedCodebtor true | .guarantor | .eligibleStudentLoan2025
  | .actualBeforeIdentifiableEvent false => none
  | _ => some y

def reportDischarge (q : DebtReport) : Option DebtReporter :=
  if q.alreadyReported || q.debtReportableForThisCreditorCents < 60000 ||
     debtReportYear q != some 2025 then none else responsibleCreditor q.entity

theorem reportable_iff (q : DebtReport) (s : DebtReporter) :
    reportDischarge q=some s ↔
     q.alreadyReported=false ∧ 60000≤q.debtReportableForThisCreditorCents ∧
     debtReportYear q=some 2025 ∧ responsibleCreditor q.entity=some s := by
  simp [reportDischarge,and_assoc]
end TaxLaw.RealEstateLaw
