import TaxLaw.ReviewEvidence
import TaxLaw.PreparerAssessments
import TaxLaw.BusinessDays

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open California (Date)

inductive AgentCharge where
  | understatement6694a | misconduct6694b
  | copy6695a | signature6695b | id6695c | record6695d | return6695e | check6695f | diligence6695g
  | appraisal6695A | certificate6695B
  deriving Repr, ToJson, FromJson, DecidableEq

def onUnderstatement (k : AgentCharge) : Bool :=
  k == .understatement6694a || k == .misconduct6694b

def commonFilingOffice (k : AgentCharge) : Bool :=
  [AgentCharge.copy6695a,.signature6695b,.id6695c,.record6695d].contains k

def requiredClaimForm (k : AgentCharge) : Nat :=
  if k == .appraisal6695A || k == .certificate6695B then 843 else 6118

/-- First payment means first amount received or credited by IRS. Identifiers
    match notices and campuses within the claim and carry no personal data. -/
structure PaidCharge where
  kind : AgentCharge
  office : Nat
  demand : Nat
  demandDate : Date
  paid : Date
  assessedCents : Nat
  paidCents : Nat
  claimedCents : Nat
  deriving Repr, ToJson, FromJson

def mayConsolidate (a b : PaidCharge) : Bool :=
  a.office == b.office &&
    ((commonFilingOffice a.kind && commonFilingOffice b.kind) ||
     (a.kind == .return6695e && b.kind == .return6695e && a.demand == b.demand))

structure AgentClaim where
  first : PaidCharge
  others : List PaidCharge
  madeByAssessedPartyOrEstate : Bool
  form : Nat
  submittedTo : Nat
  /-- The general Form 843 instructions supply the filing office for §6695B. -/
  officeForGeneral843 : Option Nat
  namesIdentificationAndAddresses : Bool
  demandsPenaltiesDocumentsAndPaymentDates : Bool
  factsAndEachGroundInDetail : Bool
  verifiedUnderPenaltiesOfPerjury : Bool
  totalClaimedCents : Nat
  /-- Apply the relevant §7502 postmark rule before supplying this date. -/
  filingDate : Date
  holidays : List Date
  finalAdministrativeOrJudicialFindingOfNoUnderstatement : Bool
  deriving Repr, ToJson, FromJson

def claimFormat (q : AgentClaim) : Option Bool := do
  let k := q.first.kind
  let office ← if k == .certificate6695B then q.officeForGeneral843 else some q.first.office
  let assessments := q.first :: q.others
  return q.madeByAssessedPartyOrEstate && q.form == requiredClaimForm k &&
    q.submittedTo == office && q.others.all (mayConsolidate q.first) &&
    q.namesIdentificationAndAddresses && q.factsAndEachGroundInDetail && q.verifiedUnderPenaltiesOfPerjury &&
    (k == .certificate6695B || q.demandsPenaltiesDocumentsAndPaymentDates) &&
    (assessments.map (·.claimedCents)).sum == q.totalClaimedCents &&
    assessments.all (fun x => x.claimedCents > 0 && x.claimedCents ≤ x.paidCents)

def noRefundTimeBar (q : AgentClaim) :=
  onUnderstatement q.first.kind && q.finalAdministrativeOrJudicialFindingOfNoUnderstatement

def claimDateValid (q : AgentClaim) :=
  q.filingDate.valid && (q.first :: q.others).all (fun x => x.paid.valid && x.demandDate.valid &&
    x.paid.stamp ≤ q.filingDate.stamp)

def ordinaryLimit (q : AgentClaim) : Option Date := do
  guard (claimDateValid q)
  let start := q.others.foldl (fun (d : Date) x => if x.paid.stamp < d.stamp then x.paid else d) q.first.paid
  let term := if q.first.kind == .certificate6695B then 72 else 36
  Returns.following (Procedure.months start term) q.holidays

def regularClaim (q : AgentClaim) : Option Bool := do
  guard (claimDateValid q)
  if !(← claimFormat q) then return false
  if noRefundTimeBar q then return true
  return q.filingDate.stamp ≤ (← ordinaryLimit q).stamp

/-- The special collection procedure also requires later action under §6694(c)(2). -/
def initiatesPartialPayReview (q : AgentClaim) : Option Bool := do
  let x := q.first
  if !onUnderstatement x.kind || x.paidCents*100 < 15*x.assessedCents ||
      x.claimedCents != x.paidCents then return false
  if !(← regularClaim q) then return false
  let last ← Returns.following (California.Statute.plusDays 30 x.demandDate) q.holidays
  return x.demandDate.stamp ≤ x.paid.stamp && q.filingDate.stamp ≤ last.stamp

def preparerRefundTerms (q : AgentClaim) : List (Norm Effect) :=
  let endDate := ordinaryLimit q
  let valid := regularClaim q
  let supplier := q.first.kind == .certificate6695B
  [clause True False (.units "claim form number" (requiredClaimForm q.first.kind)),
   clause (!supplier) False (.duty "Use the issuing IRS office and the documentation and verification required by section 1.6696-1."),
   clause supplier False (.duty "Apply the general rules of section 301.6402-2 and the Form 843 instructions."),
   clause endDate.isSome (noRefundTimeBar q) (.date (endDate.getD q.first.paid)),
   clause valid.isSome False (.finding "Form, party, consolidation, records and ordinary filing period satisfied" (valid == some true)),
   clause (initiatesPartialPayReview q == some true) False (.reference "US:6694/c/2"),
   clause (noRefundTimeBar q) False
     (.duty "Under section 6694(d), abate the assessment and refund the amount paid to the payer at any time."),
   clause valid.isNone False (.missing "Payment and filing dates, applicable calendar or filing office.")]

def singlePenaltyRefund : AgentClaim :=
  let a := BusinessCreditsLaw.ordinaryFiling
  ⟨⟨.understatement6694a,1,1,⟨2026,5,11⟩,a.paid,150000,150000,150000⟩,
    [],true,6118,1,none,true,true,true,true,150000,⟨2026,6,10⟩,[],false⟩

def preparerClaimReview : Rule := rule preparerRefundTerms singlePenaltyRefund

theorem statutory_periods_and_consolidation :
    let q := singlePenaltyRefund
    let x := {q.first with kind := .copy6695a}
    let y := {x with kind := .signature6695b, demand := 2}
    let cert := {q with first := {x with kind := .certificate6695B}, form := 843, officeForGeneral843 := some 1}
    regularClaim q = some true ∧ initiatesPartialPayReview q = some true ∧
    ordinaryLimit q = some ⟨2029,5,21⟩ ∧ regularClaim {q with form := 843} = some false ∧
    regularClaim {q with filingDate := ⟨2032,5,20⟩} = some false ∧
    regularClaim {cert with filingDate := ⟨2032,5,20⟩} = some true ∧
    regularClaim {cert with filingDate := ⟨2032,5,21⟩} = some false ∧
    regularClaim {q with filingDate := ⟨2040,1,12⟩, finalAdministrativeOrJudicialFindingOfNoUnderstatement := true} = some true ∧
    mayConsolidate x y = true ∧ mayConsolidate x {y with office := 2} = false ∧
    mayConsolidate {x with kind := .return6695e} {y with kind := .return6695e} = false := by decide +kernel

end TaxLaw.ReviewCorporate
