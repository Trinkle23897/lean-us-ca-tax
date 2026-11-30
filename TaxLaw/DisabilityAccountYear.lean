import TaxLaw.AnnualTuitionUses
import TaxLaw.QualifiedDisability

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

open ExclusionLaw

structure DisabilityYear where
  plan : DisabilityPlan
  holder : Disability
  money : AbleCash
  contributionTo401Or403a : Bool := false
  contributionTo403b : Bool := false
  contributionTo457b : Bool := false
  transferFrom530AConfirmed : Bool := false
  transfer : Option ABLETransfer := none
  draw : Savings.Facts
  paid : List DisabilityCost
  returned : Option CureABLE := none
  reportsAndNoticesFiled : Bool := false
  monthlySSABalancesReported : Bool := false
  medicaidClaimFiled : Bool := false
  remainingAtDeath : Nat := 0
  unpaidDisabilityExpenses : Nat := 0
  assistanceSinceOpened : Nat := 0
  buyInPremiums : Nat := 0
  deriving Repr, ToJson, FromJson

namespace DisabilityYear
def deposit (x : DisabilityYear) :=
  let noPlans := x.money.noContributionsTo401a403a403bOr457bSpecifiedPlans &&
    !x.contributionTo401Or403a && !x.contributionTo403b && !x.contributionTo457b
  {x.money with noContributionsTo401a403a403bOr457bSpecifiedPlans := noPlans}

def owns (x : DisabilityYear) :=
  (abilityProgram false x.plan).isSome && eligiblePerson x.holder &&
    x.holder.year==x.draw.date.year && schoolFactsOK x.draw
def cash (x : DisabilityYear) :=
  x.owns && x.holder.year==x.money.year && qualifiesCash x.deposit==some true &&
    (x.money.source != .from530Ad4B || x.transferFrom530AConfirmed)
def expenses (x : DisabilityYear) := (x.paid.map qualifiesExpense).sum
def charge (x : DisabilityYear) : Option Savings.Charge := do
  guard (x.owns && [Savings.Exception.none,.death].contains x.draw.exception)
  let moved := ((x.transfer.map moves529A).map (·.1)).getD 0
  guard (moved≤x.draw.total)
  return Savings.charge false x.draw (x.expenses+moved)

def reimbursement (x : DisabilityYear) :=
  if x.draw.exception== .death && x.medicaidClaimFiled then
    min (x.remainingAtDeath-x.unpaidDisabilityExpenses) (x.assistanceSinceOpened-x.buyInPremiums)
  else 0

end DisabilityYear

theorem cap_after_provider_claims (x : DisabilityYear) :
    x.reimbursement + min x.unpaidDisabilityExpenses x.remainingAtDeath ≤ x.remainingAtDeath := by
  unfold DisabilityYear.reimbursement
  split <;> omega

namespace DisabilityYear
def lines (x : DisabilityYear) : List EstimateLine :=
  let p := x.plan
  let a := (abilityProgram false p).isSome
  let h := x.holder
  let c := x.deposit
  let w := worker c
  let extra := min c.compensation219f1Included c.precedingPovertyLineForOne
  let roll := c.source== .rollover529Ac1C || c.source== .from530Ad4B
  let t := metTest
  let z := x.charge
  let q := x.transfer.map moves529A
  let change := q.any (·.2.2)
  let death := x.draw.exception== .death
  let cured := x.returned.bind timelyRemoved
  let onset := Savings.onset h.year h.onsetAge
  let cert := h.filedByIndividualParentOrGuardianAndAcceptedForThisYear
  let rule := fun k => t ((guidance529A k).1== .prescribe)
  [taxLine a "Program exempt subject to §511.",t a,t p.stateOrAgencyForEligibleQualifiedDisabilityExpenses,
   t x.owns,t p.requiresOneAccount,t a,baseLine (a && !x.cash) 0,t c.cashPayment,
   baseLine (!roll && x.cash) c.amount,baseLine x.owns (cashBase c),
   baseLine w extra,baseLine w c.compensation219f1Included,baseLine w c.precedingPovertyLineForOne,
   t c.adequateRecordsKept,t p.separatesAccounts,t (p.maximumAnnualDirections≤2),t p.forbidsLoanCollateral,
   baseLine (c.source != .from530Ad4B) c.cumulativeRoomIncludingPriorPrograms ++
     t (x.cash && c.source== .from530Ad4B),
   t w,t w,t (!x.contributionTo401Or403a),t (!x.contributionTo403b),t (!x.contributionTo457b),
   baseLine w c.precedingPovertyLineForOne,knownDollars (z.map (·.taxableEarnings)),
   baseLine x.owns x.expenses,baseLine (x.owns && x.draw.total≤x.expenses) 0,knownDollars (z.map (·.exemptEarnings)),
   knownDollars (q.map (·.1)),t change,t (x.transfer.any (·.previousTransferToAnyForBeneficiaryWithin12Months)),
   t a,t (x.cash && !roll),baseLine (x.cash && !roll) c.amount,
   taxLine (x.cash && !roll) "Present interest outside §2503(e).",
   t x.owns,t change,knownDollars (z.map (·.additionalTax)),baseLine death 0,
   baseLine cured.isSome 0,t (x.returned.any (·.timelyReceivedIncludingExtensions)),
   t cured.isSome,knownDollars (cured.map (·.2.1)) ++ numbers cured.isSome ((cured.map (·.1)).getD 0),
   t (p.requiresOneAccount && q.all (·.2.1)),
   t x.reportsAndNoticesFiled,taxLine a "Disclose de-identified information for research.",
   t x.reportsAndNoticesFiled,t x.monthlySSABalancesReported,t (x.reportsAndNoticesFiled && x.monthlySSABalancesReported),
   t x.owns,t (eligiblePerson h),t (onset && h.entitledSSAIIorXVIForImpairment),t (onset && provesDisability h),
   t cert,t cert,t (h.blind1614a2 || (h.medicallyDeterminableAndMarkedSevereLimits &&
     (h.canCauseDeath || h.lastedOrExpectedContinuousMonths≥12))),t onset,t h.signedDiagnosisBy1861r1Physician,
   taxLine cert "Certification carries no determination of Social Security benefit eligibility.",
   t x.owns,t (x.transfer.any (fun m => m.sameOrRelated== .sibling152d2B)),baseLine x.owns x.expenses,t a,
   baseLine (death && x.medicaidClaimFiled) x.reimbursement,
   rule .otherwiseNecessaryOrAppropriate,rule .oneAccount,rule .opening,rule .expenses,
   t (guidance529A .disabilityDetermination).2,rule .abuse,rule .transferTaxes,rule .betweenAccounts]
end DisabilityYear

def workingABLE (age year : Nat) : DisabilityYear :=
  {plan:=⟨true,true,true,true,2,true,true⟩, holder:=diagnosed age year,
   money:={extraContribution true with year:=year,precedingPovertyLineForOne:=15650},
   draw:=⟨⟨year,12,1⟩,4000,1000,.none,0,0⟩, paid:=[⟨true,true,true,2000⟩]}

theorem newly_eligible_worker :
    (workingABLE 45 2025).charge=none ∧ (workingABLE 46 2026).charge=none ∧
    ((workingABLE 45 2026).charge.map (·.additionalTax))=some 50 ∧
    (workingABLE 45 2026).cash=true ∧
    ({workingABLE 45 2026 with contributionTo403b:=true} : DisabilityYear).cash=false := by decide +kernel

end TaxLaw.IncomeDeductionsLaw
