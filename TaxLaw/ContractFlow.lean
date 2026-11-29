import TaxLaw.Revivor
namespace TaxLaw.CompanyLife
open California Lean

-- Chronology for one domestic corporation and an in-state contract.
-- Court findings, if any, are those BEFORE §23305.1 relief.
-- Uncertain or simultaneous events require separate fact-finding.
structure Dispute where
  original : CaseFile
  contractedInCA : Date
  anotherPartyChallenges : Bool
  ordinaryRevival : Cure
  courtBeforeRelief : Court
  specialCertificate : Option Relief
  deriving ToJson, FromJson, Repr

inductive Outcome where
  | restoredAsIfNoSuspension | outsidePeriod | voidable | rescinded | enforceableAgain
  deriving DecidableEq, ToJson, Repr

structure Consequences where
  suspended : Date
  effectiveRevival : Option Date
  status : Outcome
  challengeByThisParty : Bool
  specialPenalty : Option Nat
  securityDoesNotExtinguishDebt : Bool
  deriving DecidableEq, ToJson, Repr

def consequences (x : Dispute) (start : Date) :=
  let day := x.contractedInCA
  let effective := effectiveRevival start x.ordinaryRevival
  let was := start.stamp < day.stamp && !effective.any (fun d => d.stamp < day.stamp)
  let requested := was && x.anotherPartyChallenges
  let finalOrder := rescinded requested x.courtBeforeRelief
  let waived := x.specialCertificate.any (fun r => cures r day finalOrder)
  let outcome : Outcome :=
    if reinstated x.ordinaryRevival && x.ordinaryRevival.ftbRestoredAsError then .restoredAsIfNoSuspension
    else if !was then .outsidePeriod else if finalOrder then .rescinded
    else if waived then .enforceableAgain else .voidable
  Consequences.mk start effective outcome (requested && outcome == .voidable)
    (x.specialCertificate.map price)
    (x.ordinaryRevival.securityOrAssumptionAccepted || x.specialCertificate.any (·.secured23305_2))

def dispute (x : Dispute) : Except String Consequences := do
  let c := x.original
  let u := x.ordinaryRevival
  let .suspended s := status c | throw "Review required notice, agency transmission and effective domestic suspension"
  let some n := c.priorNotice | throw "Missing preliminary notice"
  let reasonDate := match c.reason with
    | .returnOrEarlyDebt d | .demandedOrArticle7 d => some d | _ => none
  if !x.contractedInCA.valid2025 || c.taxpayer.form != .taxableCorporation ||
     [n.dateCertain,n.correctPreliminaryNoticeMailed,s].any (fun d => !d.valid) ||
     reasonDate.any (fun d => !d.valid) || s == x.contractedInCA ||
     (u.ftbRestoredAsError && !reinstated u) ||
     u.certificate.any (fun d => !ready u || !d.valid || d.stamp < s.stamp || x.contractedInCA == d) then
    throw "Conflicting facts or unresolved same-day priority"
  if let some r := x.specialCertificate then
    if !r.ordinaryTaxYearStart.valid || !r.grantedOn.valid || r.suspensionStart != s || !reliefOK r ||
      (r.priorRevivorForPeriod && (!reinstated u ||
        u.certificate.any (fun d => d.stamp > r.grantedOn.stamp) ||
        (r.exemptUBIT.isNone && r.hypothetical17941And42or23151 < r.minimum17941or23153))) then
      throw "Review application, special certificate dates, revivor and tax base"
  let t := consequences x s
  if x.courtBeforeRelief.finalJudgment && x.courtBeforeRelief.courtFindsVoidable &&
    t.status != .rescinded then throw "Unresolved final judgment or lack of restitution"
  return t

def specimen (fee priorJudgment : Bool) : Dispute :=
  let start : Date := ⟨2025,2,3⟩
  let r : Relief := ⟨true,⟨2025,1,1⟩,true,start,3000,3000,800,none,true,false,false,⟨2025,2,7⟩⟩
  -- A later grant allows time for adjudication in the third example.
  let r := if priorJudgment then {r with grantedOn := ⟨2025,11,7⟩} else r
  ⟨⟨⟨.taxableCorporation,true,true⟩,.missingRequiredReturn,true,some ⟨⟨2024,12,2⟩,start⟩,some start⟩,
   ⟨2025,2,4⟩,true,⟨true,true,true,false,true,some ⟨2025,2,6⟩,false⟩,
   ⟨priorJudgment,priorJudgment,priorJudgment,priorJudgment,priorJudgment⟩,
   if fee then some r else none⟩

theorem different_relief :
    ((dispute (specimen false false)).toOption.map (·.status)) = some .voidable ∧
    ((dispute (specimen true false)).toOption.map (·.status)) = some .enforceableAgain ∧
    ((dispute (specimen true true)).toOption.map (·.status)) = some .rescinded := by decide +kernel

end TaxLaw.CompanyLife
