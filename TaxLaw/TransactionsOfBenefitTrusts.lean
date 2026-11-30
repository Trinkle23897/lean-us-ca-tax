import TaxLaw.FederalRateYears
import TaxLaw.NotificationAndRestoration
import TaxLaw.ExemptTrustBusiness
import TaxLaw.WhichUnrelatedIncomeTax

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open FiduciaryLaw TaxExempt

def denialLines (ca : Bool) (x : Notices) : List EstimateLine :=
  let valid := dates503 ca x
  let p := valid && scope ca x.deal && barred x.deal
  let y := started503 ca x
  [taxLine (denied503 ca x == some true) "Deny exemption for 2025" ++
     missingEstimate (!valid) "Check approval, related debt, diversion and both notice dates",
   taxUnless p x.deal.substantialAndIntendedToDivert "Denial only after year of notification" ++
     numbers (p && y.isSome) (y.getD 0)]

def relatedAction : Action → Nat
  | .lend .. => 1
  | .pay .. => 2
  | .preferentialService => 3
  | .substantialPurchase .. => 4
  | .substantialSale .. => 5
  | .diversion .. => 6

def dealingLines (ca : Bool) (x : Notices) : List EstimateLine :=
  let t := x.deal
  let a := dates503 ca x && kinds503 ca t.qualifyingEntity
  let p := a && barred t
  let i := relatedAction t.event
  [taxLine p "Prohibited transaction",
   taxLine (p && i==1) "Loan fails interest or security requirements",
   taxLine (p && i==2) "Excess compensation", taxLine (p && i==3) "Preferential service",
   taxLine (p && i==4) "Substantial purchase above adequate price",
   taxLine (p && i==5) "Substantial sale below adequate price",
   taxLine (p && i==6) "Substantial diversion",taxLine (a && related t.party) "Related counterparty"]

def issueOrigin : Price → Nat
  | .underwritten .. => 2
  | .directlyIssued .. => 3
  | _ => 1

def evidenceOfDebt : Action → Option Note
  | .lend _ _ n _ => n
  | _ => none

def certificateLines (ca : Bool) (x : Notices) : List EstimateLine :=
  let n := evidenceOfDebt x.deal.event
  let a := dates503 ca x && kinds503 ca x.deal.qualifyingEntity && n.isSome
  let s := n.getD ⟨.otherMarket 0,0,0,0,0,0,0⟩
  let price := a && acceptablePrice s.price s.source
  let k := issueOrigin s.source
  let minority := a && s.issueOutstanding>0 && 4*s.heldByTrust ≤ s.issueOutstanding
  let others := a && s.issueOutstanding>0 && 2*s.independentHoldings ≥ s.issueOutstanding
  [taxLine (a && deemedSecurity s) "Deem loan secured", baseLine price s.price,
   baseLine (price && k==1) s.price,baseLine (price && k==2) s.price,baseLine (price && k==3) s.price,
   taxLine (minority && others) "Issue tests met after purchase",
   baseLine minority s.heldByTrust, baseLine others s.independentHoldings,
   baseLine (a && s.trustAssets>0 && 4*s.heldRelatedObligations ≤ s.trustAssets) s.heldRelatedObligations]

def employerDebt : Action → Option (Bool × Approval)
  | .lend rate _ _ (some q) => some (rate,q)
  | _ => none

def approvalLines (ca : Bool) (x : Notices) : List EstimateLine :=
  let n := employerDebt x.deal.event
  let a := dates503 ca x && kinds503 ca x.deal.qualifyingEntity && ok401 x.deal && n.isSome
  let s := n.getD (false,⟨true,0,0,0,0,false,0,0⟩)
  let q := s.2
  let m := a && q.brandNewOrRenewed
  [taxUnless (a && employerException q) (!s.1) "Employer loan outside prohibition",
   baseLine (m && 2*q.federallyBarredAsSecurity > q.employerAssets) q.federallyBarredAsSecurity,
   taxUnless (m && 2*q.approvedInWriting>q.independentTrustees) q.previousRefusal "Independent written approval",
   baseLine (m && 4*q.unsecuredDisregardingDeemedSecurity ≤ q.trustAssets) q.unsecuredDisregardingDeemedSecurity,
   numbers m (q.independentTrustees/2+1) ++ baseLine m q.unsecuredDisregardingDeemedSecurity]

def section503Lines (x : Notices) : List EstimateLine :=
  let endYear := ends503 false x
  let denied := dates503 false x && prohibited503 false x.deal && (started503 false x).isSome
  denialLines false x ++ dealingLines false x ++
    [numbers (denied && endYear.isSome) (endYear.getD 0),taxLine false "Former subsection (d)"] ++
    certificateLines false x ++ approvalLines false x

def trust17651 (x : Unrelated) : List EstimateLine :=
  let a := x.exemptBy17631 && x.otherwiseInChapter9
  [baseLine a ((onExemptTrust x).californiaRegular.getD 0),
   taxLine a "Exempt pension trust otherwise within chapter 9"]

def unrelated511 (x : EntityIncomeLaw.Status511 × Nat) : List EstimateLine :=
  let s := x.1
  let r := EntityIncomeLaw.impose511 s
  let org := r.any (fun w => w.1 == .corporate)
  let trust := r.any (fun w => w.1 == .fiduciary)
  let title := org && s.titleCorporation501c2
  [baseLine org (TaxExempt.ordinary false false x.2) ++ missingEstimate r.isNone "Conflicting trust and college status",
   taxUnless s.exempt501aApartFromNamedParts (s.trustSubjectToJButForExemption || s.instrumentality501c1)
     "Organization within section 511(a)",
   taxLine (org && (s.governmentCollegeOrUniversity || s.corporationWhollyOwnedBySuchColleges)) "Government college or subsidiary",
   baseLine trust (TaxExempt.ordinary false true x.2),taxLine trust "Exempt subchapter J trust",
   taxLine title "Title corporation",taxLine (title && s.netPaidToExempt501aOrCollectionCostsExceedReceipts) "Payment test",
   taxLine (title && s.filesConsolidatedWithExemptRecipient) "Joint filing test",
   taxLine (r.any (·.2)) "Add exempt recipient's purposes"]

def employerTest503 (yes : Nat) : Notices :=
  let n := pensionNotice 2024
  let a : Approval := ⟨true,100000,50001,4,yes,false,25000,100000⟩
  {n with federalDenialReceived := some 2024, deal := {n.deal with
    qualifyingEntity := .qualified401 true, event := .lend true false none (some a)}}

theorem employer_majority_threshold :
    denied503 false (employerTest503 2) = some true ∧
    denied503 true (employerTest503 2) = some true ∧
    denied503 false (employerTest503 3) = some false ∧
    denied503 true (employerTest503 3) = some false := by decide

theorem certificate_needs_interest (ca : Bool) (t : Transaction)
    (r : related t.party) (h : kinds503 ca t.qualifyingEntity) (debt : Option Note) (p : Option Approval) :
    prohibited503 ca {t with event := .lend false true debt p} = true := by
  simp [prohibited503,barred,suspect,suspectWith,r,h]

end TaxLaw.IncomeDeductionsLaw
