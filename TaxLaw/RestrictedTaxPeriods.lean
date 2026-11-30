import TaxLaw.ForeignTaxHolding

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open California (Date)

inductive DiplomaticStatus where
  | unrecognizedAndIneligible | severed | suspended | designated
  deriving Repr, DecidableEq, ToJson, FromJson
structure BarredPeriod where
  cause : DiplomaticStatus
  firstQualifying : Date
  stateDepartmentCertifiedEnd : Option Date
  incomeAttributableOn : Date
  nationalInterestAndExpandedOpportunity : Bool
  intentionAndReasonsToCongress : Option Date
  applicableWaiverIssued : Option Date
  deriving Repr, ToJson, FromJson
def cutoff901 (x : BarredPeriod) : Date :=
  let d := ISO.afterMonths x.firstQualifying 6
  if d.stamp < 19870101 then ⟨1987,1,1⟩ else d
def countryDatesReady (p : BarredPeriod) :=
  p.incomeAttributableOn.valid && p.firstQualifying.valid && (ISO.afterMonths p.firstQualifying 6).valid &&
    p.stateDepartmentCertifiedEnd.all (fun d => d.valid && p.firstQualifying.stamp ≤ d.stamp) &&
    p.intentionAndReasonsToCongress.all (·.valid) && p.applicableWaiverIssued.all (·.valid)
def effectiveWaiver (p : BarredPeriod) :=
  p.nationalInterestAndExpandedOpportunity && p.applicableWaiverIssued.any (fun d =>
    d.stamp ≤ p.incomeAttributableOn.stamp &&
    p.intentionAndReasonsToCongress.any (fun notice => civilDay notice+30 ≤ civilDay d))
def closedToCredit (p : BarredPeriod) :=
  (cutoff901 p).stamp ≤ p.incomeAttributableOn.stamp &&
    p.stateDepartmentCertifiedEnd.all (fun d => p.incomeAttributableOn.stamp ≤ d.stamp) &&
    !effectiveWaiver p
def restrictedRows (x : Option BarredPeriod) (amount : Nat) : List Finding :=
  let ok := x.any countryDatesReady
  let barred := ok && x.any closedToCredit
  let cause := fun why => instructionIf (ok && x.any (fun v => v.cause == why))
  let waiver := ok && x.any effectiveWaiver
  let n := x.bind (·.intentionAndReasonsToCongress)
  let cutoff := optionalDate (x.map cutoff901)
  [instructionIf barred "Income attributed to a disallowed period." ++
     reviewIf (x.isSome && !ok) "Verify prescribed country status and period, congressional notice and waiver dates.",
   amountIf barred amount,instructionIf barred "Compute §§904 and 960 separately.",
   optionalDate (x.map (·.firstQualifying)),cause .unrecognizedAndIneligible "Unrecognized and outside the statutory exception.",
   cause .severed "Diplomatic relations severed.",cause .suspended "Diplomatic relations not conducted.",
   cause .designated "Applicable State Department designation.",
   optionalDate (x.map (·.incomeAttributableOn)),cutoff,dateIf ok ⟨1987,1,1⟩,
   optionalDate (x.map (fun v => ISO.afterMonths v.firstQualifying 6)),optionalDate (x.bind (·.stateDepartmentCertifiedEnd)),
   instructionIf barred "Disapply §§275 and 78.",instructionIf barred "Trace the origin through intermediaries.",
   instructionIf waiver "Presidential waiver applies.",instructionIf (x.any (·.nationalInterestAndExpandedOpportunity))
     "National interest and expanded trade and investment.",
   optionalDate (x.bind (·.applicableWaiverIssued)),optionalDate n,
   instructionIf n.isSome "Report intention to Congress.",instructionIf n.isSome "Report reasons at least 30 days before grant."]

def hypotheticalDesignation (day : Nat) : BarredPeriod :=
  ⟨.suspended,⟨2025,1,15⟩,none,⟨2025,7,day⟩,false,none,none⟩
theorem barred_period_begins_after_delay :
    closedToCredit (hypotheticalDesignation 14) = false ∧
    closedToCredit (hypotheticalDesignation 15) = true := by decide +kernel
end TaxLaw.CorporateEarningsLaw
