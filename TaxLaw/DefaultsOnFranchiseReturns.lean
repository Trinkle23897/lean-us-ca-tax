import TaxLaw.CompanyBusinessTests
import TaxLaw.RailroadReturns
import TaxLaw.PeriodOfContractRelief

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CompanyGroupLaw (BusinessForm CorporateAct SuspensionReview classAndReach suspensionAction
  statusEffects defaultDay DefaultClock ApplicationPeriod coherentPeriod voidabilityRelief
  contestContract Discontinued inactiveReturn)
open CompanyLife (Contract Court challenge Railroad affiliated)

def franchiseActorRows (x : BusinessForm) : List Finding :=
  let s := classAndReach x
  let llc := s.2.1
  [instructionIf s.2.2 "Domestic or actually qualified or registered foreign taxpayer.",
   instructionIf s.1 "Taxpayer under this article.",
   instructionIf x.corporationTaxedUnderChapter "Corporation subject to chapter tax.",
   instructionIf llc "Statutory LLC or identified foreign equivalent.",
   instructionIf llc "Apply both LLC extensions.",
   instructionIf llc "Include articles of organization.",
   instructionIf llc "Include §§17941–42 tax and fee and former §§23091–92."]

structure FranchisePowers where
  review : SuspensionReview
  act : CorporateAct
  secretaryCertificate : Bool
  deriving Repr, FromJson, ToJson

def franchiseEnforcement (transmission : Bool) (x : FranchisePowers) : List Finding :=
  let q := x.review
  let c := q.cause
  let r := suspensionAction q
  let d := r.bind (fun p => CompanyLife.since p.2)
  let code := match c with
    | .returnOrEarly19001OrPart11 .. => 1
    | .noticeDemand19001OrPart11 .. => 2
    | .articleSeven .. => 3
    | .missingPart11Return => 4
    | .established23775 => 5
    | .curedOrOther => 0
  let debt := 1 ≤ code && code ≤ 3
  let effect := statusEffects ⟨d.isSome,debt || code==4,debt,x.act,false,x.secretaryCertificate⟩
  let stop := match defaultDay c with | some (.nonpaymentAtSix day) => some day | _ => none
  let hour (k : Nat) := dateIf (code == k && stop.isSome) (stop.getD q.reviewDay) ++
    countIf (code==k && stop.isSome) 18
  let kind := if q.actor.domestic then "Suspend powers." else "Forfeit exercise of powers in California."
  let necessary := reviewIf (r.isNone || (q.transmittedToday && d.isNone))
     "Verify default, notice and Secretary of State records."
  if transmission then
    [optionalDate d ++ necessary,
     instructionIf (CompanyGroupLaw.noticeTime q) "Preliminary §21020 notice satisfied." ++
       instructionIf true "The notice requirement also applies to §23304.1(d) voidability.",
     instructionIf d.isSome kind ++ instructionIf effect.primaFacieCertificate "Certificate is prima facie evidence.",
     instructionIf effect.realtyBar "Bar sale, transfer or exchange of California real property."]
  else
    [instructionIf (debt && r.any Prod.fst) "FTB action authorized subject to transmission." ++
     instructionIf (debt && d.isSome) kind ++
     instructionIf (debt && effect.preservedPower) "Retain the specified exemption or name-change power." ++ necessary,
     hour 1,hour 2,hour 3]

def voidableContracts (x : Contract × Court) : List Finding :=
  let entry := x.1
  let r := contestContract x
  let voidable := r.any (·.voidableByOtherParty)
  let kind := match entry.thenStatus with
    | .ordinary _ => 1
    | .foreignUnqualifiedNoAccount _ llc => if llc then 3 else 2
    | .unqualifiedWithAccount .. => 4
  let start := match entry.thenStatus with
    | .foreignUnqualifiedNoAccount a llc => a.map fun (day : California.Date) =>
        let first : California.Date := if llc then ⟨2014,1,1⟩ else ⟨1991,1,1⟩
        if first.stamp > day.stamp then first else day
    | _ => none
  let bar (b : Bool) := instructionIf (b && voidable) "Voidable at the request of another contract party."
  let opening (k : Nat) := dateIf (r.isSome && kind==k && start.isSome) (start.getD entry.entered) ++
    instructionIf (r.isSome && kind==k) "Period ends at first qualification or account assignment."
  let publicEntry := CompanyLife.demandDisclosure entry
  [bar (kind==1) ++ reviewIf r.isNone "Supply valid contract and demand dates.",
   bar (kind==2 || kind==3), opening 2,opening 3,
   bar (kind==4) ++ optionalDate (publicEntry.map (·.2.1)) ++
     instructionIf (r.isSome && publicEntry.isSome)
       "Disclose name, number, noncompliance, demand and commencement dates. Qualification or relief ends the period."]

def franchiseRestorationRows (p : ApplicationPeriod) : List Finding :=
  let r := voidabilityRelief p
  let q := p.review
  let granted := r.any (·.certifyPeriodPublicPrimaFacieRecordable.isSome)
  let afterRevivor := granted && q.priorRevivorForPeriod
  let basic := granted && !q.priorRevivorForPeriod
  let doc := q.correctApplicationAndPeriod
  let settled := granted && (q.metReturnsPaymentsAndPenalty || q.approvedDisclosurePerformedAndNotVoid)
  let period (hit : Bool) := dateIf hit (CompanyLife.begin q) ++ dateIf hit q.grantedOn
  let amount (hit : Bool) := amountIf hit ((r.map (·.penalty)).getD 0)
  [instructionIf granted "Grant relief for the approved period." ++ reviewIf r.isNone "Check dates and penalty limits.",
   instructionIf doc "FTB application in the prescribed form and manner.",
   period (doc && coherentPeriod p),
   instructionIf settled "Required returns satisfied.",
   instructionIf settled "Liability and additions satisfied.",
   amount settled,
   instructionIf q.approvedDisclosurePerformedAndNotVoid "Valid fulfilled disclosure agreement satisfies paragraphs 3–5.",
   countIf basic (CompanyLife.chargeDays q), period basic, amount basic,
   countIf afterRevivor (CompanyLife.chargeDays q), period afterRevivor,
   amount (afterRevivor && q.exemptUBIT.isNone),
   amount (afterRevivor && q.exemptUBIT.isSome),
   instructionIf (r.any (·.penaltyDueOnDemandSubjectToSecurity)) "Due on demand subject to §23305.2.",
   instructionIf (granted && q.secured23305_2) "Accepted security satisfies the prerequisites subject to §23305.2.",
   instructionIf (r.any (·.enforceAsNeverVoidableAgainstAll)) "Enforce the contract against all parties as if never voidable.",
   instructionIf (r.any (·.restoreBarredPropertyTransaction)) "Validate the barred California real-property transaction.",
   period granted ++ instructionIf granted "FTB certifies the period. The certificate is prima facie and recordable.",
   instructionIf granted "Issuance and certificate contents are public information.",
   instructionIf (granted && p.certificate1990) "The 1990 revivor is within statutory transition limits."]

def suspensionAtSix (late : Bool) : FranchisePowers :=
  ⟨CompanyGroupLaw.referral late,.sellTransferExchangeCARealty,true⟩

theorem revivor_floors_and_rescission :
    let q := CompanyGroupLaw.threeDays false none
    let r := CompanyGroupLaw.threeDays true (some 160)
    (voidabilityRelief q).map (fun v => (v.penalty,v.restoreBarredPropertyTransaction)) = some (800,true) ∧
    (voidabilityRelief r).map (fun v => (v.penalty,v.restoreBarredPropertyTransaction)) = some (160,false) :=
  by decide +kernel
end TaxLaw.CorporateEarningsLaw
