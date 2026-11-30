import TaxLaw.LegacyTargetWages
import TaxLaw.SupportedEmploymentYear
import TaxLaw.CaliforniaLinkedCredits

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open StateCreditLaw

inductive PayRelationship where
  | family | household | fiduciary | none
  deriving Repr, ToJson, FromJson, DecidableEq

structure TargetYearFacts where
  hire : OldHire
  writtenRequest : Bool
  relationship : PayRelationship
  electionChange : Option Election
  deriving Repr, ToJson, FromJson

def historicalHiringRows (corp : Bool) (t : TargetYearFacts) : List Finding :=
  let x := t.hire
  let y := targetHire x
  let award := historicHire corp x
  let eligible := Incentives.jobEligible corp y
  let deadline := if x.preliminaryWrittenByStart then 5 else 1
  let timely := x.workdayOfRequestOrReceipt ≤ deadline
  let dependent := if corp then y.relatedOrDependentOfOverHalfValueOwner else y.personalFamilyTrustOrDependent
  let disallow := fun (k : PayRelationship) => instructionIf (dependent && t.relationship == k) "Related-person wages excluded."
  let people := if corp then [disallow .family,disallow .household] else
    [disallow .family,disallow .fiduciary,disallow .household]
  let excluded := fun (test : PayrollItem → Bool) =>
    amountIf award.isSome ((x.predecessorAndCurrent.map fun i => if i.1.year == x.wageYear && test i.2 then i.2.paid else 0).sum)
  let election := t.electionChange.bind (electionDeadline true)
  [stateCreditBasis corp ++ optionalAmount (award.map Prod.fst) ++
     reviewIf award.isNone "Check age of hire, anniversary, ownership and predecessor wages.",
   countIf timely x.workdayOfRequestOrReceipt,
   instructionIf (timely && !t.writtenRequest && x.certified328) "EDD certification received.",
   instructionIf (timely && t.writtenRequest) "Timely written request. Final certification required.",
   countIf x.preliminaryWrittenByStart deadline,
   amountIf eligible (min 3000 y.netWagesWithPredecessor) ++ amountIf eligible (600-x.priorCredit),
   instructionIf dependent "Deny dependent or related person wages."] ++ people ++
   [instructionIf x.priorUncertified "Earlier uncertified employment precludes the credit.",
    excluded (·.afterNoticeOfRevocation),
    instructionIf eligible "Credit supplements otherwise available deduction.",
    amountIf eligible y.netWagesWithPredecessor ++ countIf eligible 24,
    instructionIf x.optedOut "No claim for elected-out taxable year.",
    countIf election.isSome ((election.map Prod.fst).getD 0) ++
      instructionIf (election.any Prod.snd) "Timely election or revocation.",
    instructionIf (t.electionChange.any (·.prescribedForm)) "FTB-prescribed form.",
    amountIf eligible y.netWagesWithPredecessor ++ instructionIf eligible "Treat successor wages as predecessor wages.",
    excluded (fun v => v.expectedReceiptFromCustomer.any (· ≤ v.paid)),
    instructionIf true "Exclude the specified payments from wages.",
    excluded (·.forStruckOrLockedOutService),
    amountIf (x.began.stamp > 19931231) 0]

def historicEmployee (year : Nat) : TargetYearFacts := ⟨earlierEmployee year,true,.none,none⟩

def homelessHiringRows (corp : Bool) (x : HiringYear) : List Finding :=
  let p := paidOnHire x
  let blocks := x.perPerson.flatten
  let count := fun (pred : ServiceBlock → Bool) => countIf p.isSome (blocks.filter pred).length
  let staff := (p.map (·.1.beforeCapByWorker)).getD []
  let tier := fun (n : Nat) => countIf p.isSome (staff.filter (· == n)).length
  let pool := 30000000+x.unallocatedPriorYear
  let earned := p.map (·.1.awarded.earned)
  [stateCreditBasis corp ++ optionalAmount earned ++
     reviewIf p.isNone "Check 2025 coverage dates, same-worker periods, totals and reservations.",
   amountIf p.isSome staff.sum,tier 2500,tier 5000,tier 7500,tier 10000,
   instructionIf true "Apply the employee certification definitions.",
   instructionIf true "Continuum under 24 CFR §578.3.",
   instructionIf true "Local coordinated intake and assessment system.",
   count (fun c => attended c > 0),
   count (·.job.withholdingCertificateAndAllocation),count (fun c => c.job.hourlyWageCents ≥ 1980),
   count (·.copyOnRequest),count (fun c => Incentives.hhtcQualified c.job && documented c),
   count (fun c =>
     let day := civilDay c.job.startOrRecertified
     let served := civilDay c.job.homelessOrServed
     served ≤ day && day ≤ served+180),
   count documented,
   instructionIf true "Use federal HMIS definition.",instructionIf true "Homeless under 24 CFR §578.3.",
   centsIf p.isSome 1650,centsIf p.isSome 1980,
   count (fun c => c.continuumOrConnectedProvider && c.copyOnRequest),
   count (·.continuumOrConnectedProvider),instructionIf true "Prescribed certification required.",
   instructionIf true "Certification expires one year after issuance.",
   count (fun c => c.job.renewedAfterPriorReservation && Incentives.hhtcQualified c.job),
   amountIf true pool,count (fun c => Incentives.hhtcQualified c.job),
   count (fun c => !c.job.renewedAfterPriorReservation && Incentives.hhtcQualified c.job),
   count (fun c => c.job.renewedAfterPriorReservation && Incentives.hhtcQualified c.job),
   instructionIf true "Reservation includes identity, taxpayer number, hire date and expected hours for 12 months.",
   instructionIf true "FTB administers the annual statewide pool.",
   amountIf p.isSome x.ownApproved,amountIf p.isSome (pool-x.otherReservations-x.ownApproved),
   awardUse (p.map Prod.snd) (some 3),optionalAmount earned,
   instructionIf true "FTB may prescribe rules outside the APA.",dateIf true ⟨2027,12,1⟩]

theorem cutoff_for_old_target_credit :
    historicHire true (historicEmployee 1993).hire = some (300,0) ∧
    historicHire true (historicEmployee 1994).hire = some (0,0) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
