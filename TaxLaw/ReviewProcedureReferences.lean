import TaxLaw.ReviewProcedureCommon
import TaxLaw.DisclosureAgreements
import TaxLaw.HistoricalDisasterRevenue
import TaxLaw.CompromiseEnforcement

namespace TaxLaw.ReviewProcedure
open Lean StateProcedureLaw

def disclosureLost (q : DisclosureAccount) : Option Bool := do
  guard (executedDisclosure q && vdYearsValid q &&
    (q.entityPaymentPlan.isNone || (applicableEntityPlan q).isSome))
  return disclosureVoided q

def disclosureEvidence (q : DisclosureAccount) : Findings :=
  let lost := disclosureLost q
  let earlyInstallment := q.estimatedInstallmentDue.any (fun d => d.valid && d.stamp < (vdSigning q).stamp)
  [showIf lost.isNone (.missing "Execution of a modern agreement, the covered years and any installment plan."),
   showIf lost.isSome (.finding "FTB finding of a §19194(a) defect supported" (lost == some true)),
   showIf (lost == some true) (.barred "Enforcement against FTB of the agreement's §19191(d)(1) assessment limit and penalty waivers."),
   showIf (lost == some true) (.reference "Section 19194(b) also cites §19191(h). In the operative §19191, (h) dates the 2004 amendments. The estimated-installment rule is in (e)."),
   showIf (lost == some false && earlyInstallment) (.barred "§19136 or §19142 addition attributable to a pre-signing estimated installment."),
   showIf (lost == some true && earlyInstallment) (.reference "Consider §19191(e) separately. Section 19194(b) does not expressly cite (e).")]

def disclosureRule := ReviewEvidence.rule disclosureEvidence defectiveVDA

theorem findings_and_qualified_amendment :
    disclosureLost defectiveVDA = some true ∧
    disclosureLost {defectiveVDA with findings := []} = some false ∧
    disclosureLost {defectiveVDA with priorSixYears := warehouseDisclosure.priorSixYears} = some false := by
  decide +kernel

def wildfireGrant (wind : Bool) :=
  if wind then Weather.terms195_131 else Weather.terms195_128

-- County ledger for the two fiscal years. Disclose both constructions
-- of the additional allocation whenever the results differ.
def wildfireTransfers (wind : Bool) (x : DisasterAccount) : Option (Nat × Nat × Nat) := do
  let a := wildfireGrant wind
  guard (affectedByGrant a none x)
  let (remit,prior) := countySettlementAmounts a none x
  let onEstimateYear := rollLossForGrant a none x true - x.controllerAllocatedCents
  return (remit,prior,onEstimateYear)

def wildfireEvidence (wind : Bool) (x : DisasterAccount) : Findings :=
  match wildfireTransfers wind x with
  | none => [showIf true (.finding "Eligible disaster and county" false)]
  | some (remit,preceding,current) =>
    [showIf true (.date ⟨2009,6,30⟩),
     showIf true (.units "county remittance using eligible 2008–09 losses, cents" remit),
     showIf true (.units "additional allocation using preceding 2007–08 fiscal year, cents" preceding),
     showIf true (.units "additional allocation using 2008–09 estimated roll year, cents" current),
     showIf (preceding == current) (.finding "Additional amount independent of year choice" true),
     showIf (preceding != current) (.conflict "The immediately preceding fiscal year and the estimate year give different additional amounts. Establish the Controller's operative roll year.")]

def wildfireLedger (wind : Bool) : DisasterAccount :=
  let x := disasterGrantExample (wildfireGrant wind)
  {x with groups := x.groups.map (fun g => {g with
    losses := g.losses ++ g.losses.map (fun r => {r with fiscalStart := 2007})})}

def wildfireRule (wind : Bool) := ReviewEvidence.rule (wildfireEvidence wind) (wildfireLedger wind)

theorem both_disaster_roll_years (wind : Bool) :
    wildfireTransfers wind (disasterGrantExample (wildfireGrant wind)) = some (0,0,400) ∧
    wildfireTransfers wind (wildfireLedger wind) = some (0,400,400) ∧
    wildfireTransfers wind {wildfireLedger wind with controllerAllocatedCents := 7000} = some (100,0,0) := by
  cases wind <;> decide +kernel

structure OilRecord where
  compromise : CompromiseRecord
  payerInformationFromRequiredReportOrReturn : Bool
  governorOrderAuthorizesPublicationOfThisItem : Bool
  deriving Repr, ToJson, FromJson

def oilPublicRecord (q : OilRecord) :=
  offerApproved (.excise (.program .oil)) .from2028 q.compromise &&
    publicReduction q.compromise.application.debt > 50000

def harmfulBusinessItem (q : OilRecord) :=
  q.compromise.aftermath.disclosure.subject != .other && q.compromise.aftermath.disclosure.adverseToPerson

-- §46751(c) imposes an independent restriction on public disclosure
-- of information supplied in a required report or return.
def oilPrivate (q : OilRecord) :=
  q.payerInformationFromRequiredReportOrReturn && !q.governorOrderAuthorizesPublicationOfThisItem

def oilEvidence (q : OilRecord) : Findings :=
  let file := oilPublicRecord q
  [showIf true (.finding "Scheduled §46628 public-record duty triggered" file),
   showIf file (.duty "Keep the compromise record for at least one year in the director's office. Prepare no lists and distribute no releases."),
   showIf (file && harmfulBusinessItem q) (.barred "Disclosure of this harmful business or technical item in the public record."),
   showIf (oilPrivate q) (.barred "Public disclosure by CDTFA of the feepayer's report or return information under §46751(c)."),
   showIf file (.reference "Scheduled §46628(j) cites §40175 on additional electricity reports. The through-2027 text cites §46751. Apply §46751's own confidentiality duties separately.")]

def oilFile : OilRecord := ⟨offerRecordExample (.excise (.program .oil)) .from2028,true,false⟩
def oilRule := ReviewEvidence.rule oilEvidence oilFile

theorem independent_business_secrecy :
    oilPublicRecord oilFile = true ∧ oilPrivate oilFile = true ∧ harmfulBusinessItem oilFile = true ∧
    oilPrivate {oilFile with governorOrderAuthorizesPublicationOfThisItem := true} = false ∧
    harmfulBusinessItem {oilFile with governorOrderAuthorizesPublicationOfThisItem := true} = true := by
  decide +kernel
end TaxLaw.ReviewProcedure
