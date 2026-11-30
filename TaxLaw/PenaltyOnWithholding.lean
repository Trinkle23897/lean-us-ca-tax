import TaxLaw.CashWithoutClaimedOwner
import TaxLaw.FilingPenaltyDisputes
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure UnreportedCompensation where
  reportingSection : Nat
  requiredFiler : Bool
  compensationYearBegan : Nat
  dueWithExtensions : Date
  evaluatedAfterCloseOn : Date
  remunerationForPersonalServicesCents : Nat
  reportedTimelyCents : Nat
  imposed13052_5 : Bool
  deriving Repr, ToJson, FromJson
def compensationGap (q : UnreportedCompensation) :=
  if q.requiredFiler && [13050,18631].contains q.reportingSection &&
    paidByDate q.evaluatedAfterCloseOn (some q.dueWithExtensions) then
    q.remunerationForPersonalServicesCents - q.reportedTimelyCents else 0
def compensationPenalty (q : UnreportedCompensation) : Option Nat := do
  let gap := compensationGap q
  if gap == 0 || q.imposed13052_5 then return 0
  let rate ← highest17041BP q.compensationYearBegan
  return (gap*rate + 5000)/10000
def unreportedCompensationRows (src : String) (q : UnreportedCompensation) : Plan Effect :=
  let gap := compensationGap q
  let active := gap > 0 && !q.imposed13052_5
  let fine := compensationPenalty q
  ⟨src,[
    directRow active "Potential liability for unreported services remuneration additional to section 19183." ++
      [clause active False (.cents gap)],
    [clause (active && fine.isSome) False (.cents (fine.getD 0)),
     clause (active && fine.isNone) False (.review "Verify the section 17041 maximum for this year.")],
    directRow active "Assess against the required return filer.",
    directRow active "Article 3 deficiency assessment procedure excluded.",
    directRow (gap > 0) "In lieu of UIC section 13052.5." ++
      directRow (gap > 0 && q.imposed13052_5) "If both imposed, apply only UIC section 13052.5."]⟩
structure StatementToReduceWithholding where
  individual : Bool
  made : Date
  uicSection : Nat
  division6OtherwiseWithheldCents : Nat
  withheldAfterStatementCents : Nat
  reasonableBasisAtTime : Bool
  part10TaxesCents : Nat
  chapter2AllowedCreditsCents : Nat
  allowed19002Cents : Nat
  creditedEstimatedPaymentsCents : Nat
  boardGrantedWaiverCents : Nat
  deriving Repr, ToJson, FromJson
def reductiveCertificate (q : StatementToReduceWithholding) :=
  q.individual && q.made.valid && q.made.stamp > 19811231 &&
    [13040,13041,13042].contains q.uicSection &&
    q.withheldAfterStatementCents < q.division6OtherwiseWithheldCents
def taxCoveredOnStatement (q : StatementToReduceWithholding) : Bool :=
  q.part10TaxesCents ≤ q.chapter2AllowedCreditsCents + q.allowed19002Cents + q.creditedEstimatedPaymentsCents
def statementChargeCents (q : StatementToReduceWithholding) :=
  if !reductiveCertificate q || q.reasonableBasisAtTime then 0 else
    50000 - (if taxCoveredOnStatement q then q.boardGrantedWaiverCents else 0)
def reducedWithholdingRows (src : String) (q : StatementToReduceWithholding) : Plan Effect :=
  let imposed := reductiveCertificate q && !q.reasonableBasisAtTime
  ⟨src,[directRow imposed "Additional to criminal penalties.",
    directRow (reductiveCertificate q) "Individual's covered statement decreased withholding.",
    directRow imposed "$500 per statement before any waiver. Net amount due on FTB notice and demand and collected as tax." ++
      [clause imposed False (.cents (statementChargeCents q))],
    [clause (imposed && taxCoveredOnStatement q) False (.instruction "FTB may waive all or part.")],
    [clause imposed False (.cents (q.chapter2AllowedCreditsCents + q.allowed19002Cents))],
    [clause imposed False (.cents q.creditedEstimatedPaymentsCents)],
    directRow (q.made.valid && q.made.stamp > 19811231) "Supersedes UIC section 13101."]⟩
def compensationCase : UnreportedCompensation := ⟨18631,true,2025,⟨2026,3,31⟩,⟨2026,4,6⟩,1000000,900000,false⟩
def waiverOfStatement : StatementToReduceWithholding :=
  ⟨true,⟨2025,3,2⟩,13041,5000,0,false,45000,3000,2000,40000,25000⟩
theorem compensation_priority_and_partial_waiver :
    compensationPenalty compensationCase = some 12300 ∧
    compensationPenalty {compensationCase with imposed13052_5 := true} = some 0 ∧
    statementChargeCents waiverOfStatement = 25000 ∧
    statementChargeCents {waiverOfStatement with part10TaxesCents := 45001} = 50000 := by decide +kernel
end TaxLaw.StateProcedureLaw
