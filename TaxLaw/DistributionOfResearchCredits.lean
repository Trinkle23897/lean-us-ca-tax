import TaxLaw.ResearchCreditYear

namespace TaxLaw.BusinessCreditsLaw
open Lean
open ExpenseLaw (PayrollElection)

inductive LabTaxpayer where
  | corporation | individualBusiness | partnership | estateOrTrust | sCorporation
  deriving Repr, DecidableEq, ToJson, FromJson

def entityPayroll (x : LabTaxpayer) := x == .partnership || x == .sCorporation

structure ResearchPayrollChoice where
  aggregated448Receipts : Nat
  receiptsBeforeLastFive : Bool
  exempt501 : Bool
  previousElectionYears : Nat
  requested : Nat
  timelyUnrevokedAtCorrectLevel : Bool
  deriving Repr, ToJson, FromJson

def payrollForResearch (taxpayer : LabTaxpayer) (choice : ResearchPayrollChoice)
    (x : StudyYear) (earned forward : Nat) : PayrollElection :=
  ⟨2025,choice.aggregated448Receipts,choice.receiptsBeforeLastFive,choice.exempt501,
   choice.previousElectionYears,choice.timelyUnrevokedAtCorrectLevel,
   2*groupResearchShare x.groupAllocation 250000,entityPayroll taxpayer,choice.requested,earned,forward⟩

def useForWages (k : LabTaxpayer) (x : StudyYear) (p : Option ResearchPayrollChoice)
    (earned forward : Nat) : Option Nat :=
  match p with
  | none => some 0
  | some election => ExpenseLaw.transfer41 false (payrollForResearch k election x earned forward)

structure OwnerResearch where
  portionAfterPayroll : Nat
  attributableIncomeTax : Nat
  deriving Repr, ToJson, FromJson

def exitOwnerLimit (a : OwnerResearch) := a.portionAfterPayroll - a.attributableIncomeTax
def entersOwner38 (a : OwnerResearch) := min a.attributableIncomeTax a.portionAfterPayroll

theorem owner_research_ceiling (a : OwnerResearch) :
    entersOwner38 a + exitOwnerLimit a = a.portionAfterPayroll ∧
    entersOwner38 a ≤ a.attributableIncomeTax := by
  simp only [entersOwner38,exitOwnerLimit]
  omega

structure AnnualResearchClaim where
  taxpayer : LabTaxpayer
  costs : StudyYear
  transfer : Option BusinessTransfer := none
  payroll : Option ResearchPayrollChoice := none
  otherwiseForward39 : Nat := 0
  /-- One owner's interest. Verify attribution separately for each activity,
      including historical §41(g) carryovers and passive limitations. -/
  owner : Option OwnerResearch := none
  deriving Repr, ToJson, FromJson

structure LabDistribution where
  assessment : StudyAssessment
  transferredToPayroll : Nat
  availableBeforeOwner : Nat
  individualFor38 : Option Nat
  subjectTo41gInLaterYear : Option Nat
  deriving Repr, DecidableEq, ToJson

def distributeResearch (x : AnnualResearchClaim) : Option LabDistribution := do
  guard (x.transfer.all transferFactsKnown)
  guard (x.taxpayer == .corporation || x.costs.basic.firm != .regularCorporation ||
    x.costs.basic.payments.isEmpty || x.costs.groupAllocation.isSome)
  let a ← annualLabCredit false x.costs
  let paid ← useForWages x.taxpayer x.costs x.payroll a.afterCoordination.earned x.otherwiseForward39
  let left := a.afterCoordination.earned-paid
  guard (x.owner.all (fun o => x.taxpayer != .corporation && o.portionAfterPayroll ≤ left &&
    (x.taxpayer != .individualBusiness || o.portionAfterPayroll == left)))
  return ⟨a,paid,left,x.owner.map entersOwner38,x.owner.map exitOwnerLimit⟩

def startupPayroll (requested : Nat) : ResearchPayrollChoice := ⟨4999999,false,false,4,requested,true⟩

def directResearch (kind : LabTaxpayer) : AnnualResearchClaim :=
  {taxpayer := kind,costs := researchAccount false false,payroll := some (startupPayroll 6000),
   otherwiseForward39 := 2300}

def payrollAndExpense (x : AnnualResearchClaim) :=
  (distributeResearch x).map (fun v => (v.transferredToPayroll,v.assessment.afterCoordination.reducesExpense))

theorem payroll_branch_preserves_offset :
    payrollAndExpense (directResearch .corporation) = some (2300,7000) ∧
    payrollAndExpense (directResearch .sCorporation) = some (6000,7000) ∧
    payrollAndExpense {directResearch .partnership with
      payroll := some {startupPayroll 6000 with aggregated448Receipts := 5000000}} = none ∧
    payrollAndExpense {directResearch .corporation with
      payroll := some {startupPayroll 6000 with previousElectionYears := 5}} = none := by decide +kernel

def receiveResearch : AnnualResearchClaim :=
  {directResearch .sCorporation with owner := some ⟨1000,700⟩}

theorem cap_after_payroll :
    (distributeResearch receiveResearch).map
      (fun v => (v.individualFor38,v.subjectTo41gInLaterYear)) = some (some 700,some 300) :=
  by decide +kernel

def allocatedResearchRows (x : AnnualResearchClaim) : CreditRows :=
  let o := x.owner
  let kind := x.taxpayer
  let p := x.payroll
  let chosen := p.isSome
  let r := distributeResearch x
  let owner := r.isSome && o.isSome
  let admitted := (o.map entersOwner38).getD 0
  let excess := (o.map exitOwnerLimit).getD 0
  let sent := (r.map (·.transferredToPayroll)).getD 0
  let approved := chosen && r.isSome
  let entity := entityPayroll kind
  let corporate := entity || kind == .corporation
  let member := x.costs.groupAllocation.isSome
  let ask := (p.map (·.requested)).getD 0
  let perLimit := groupResearchShare x.costs.groupAllocation 250000
  [[note owner "Limit each individual interest separately",
    requireReview (kind != .corporation && !owner) "Check individual ownership and attributable tax"],
   [note (owner && kind == .individualBusiness) "Unincorporated trade or business"],
   [note (owner && kind == .partnership) "Partner"],
   [note (owner && kind == .estateOrTrust) "Estate or trust beneficiary"],
   [note (owner && kind == .sCorporation) "S corporation shareholder"],
   [money owner admitted,money owner excess,note owner "Carry excess under §39 using §41(g) ceiling instead of §38(c)"],
   [money approved sent,note approved "Use §3111(f). Retain payroll credit for §280C only",
    requireReview (chosen && !approved) "Check election, year, group, size, payroll amount and otherwise available carryforward"],
   [money approved sent],
   [money chosen ask],
   [money approved ((r.map (·.assessment.afterCoordination.earned)).getD 0)],
   [money (chosen && !entity) x.otherwiseForward39],
   [note chosen "Determine qualified small business under §41(h) separately from §38(c)"],
   [note approved "Qualified small business"],
   [note (chosen && corporate) "Corporation or partnership"],
   [money chosen ((p.map (·.aggregated448Receipts)).getD 0),note chosen "Current receipts strictly below $5 million under the modified §448(c)(3) test"],
   [note (p.any (·.receiptsBeforeLastFive)) "Receipts before the five-year period disqualify"],
   [note (chosen && !corporate) "Apply tests to another person"],
   [note (chosen && !corporate) "Test the person"],
   [note (chosen && !corporate) "Use receipts from all trades and businesses only"],
   [note (p.any (·.exempt501)) "§501 exempt organization excluded"],
   [note chosen "Annual election"],
   [money chosen ask],
   [note chosen "Extended filing deadline applies"],
   [note (chosen && kind == .partnership) "§6031 partnership return"],
   [note (chosen && kind == .sCorporation) "§6037 S return"],
   [note (chosen && !entity) "Income tax return"],
   [note chosen "Revocation requires consent"],
   [money chosen perLimit],
   [money chosen (2*perLimit),note chosen "Increase by a second $250,000 for years after 2022"],
   [countWhen chosen ((p.map (·.previousElectionYears)).getD 0),note chosen "Five preceding election years bar another election"],
   [note (chosen && entity) "Entity makes the election"],
   [note chosen "Apply single taxpayer group tests"],
   [note (chosen && member) "Special §3111(f) group rules"],
   [note (chosen && member) "Each member may elect separately"],
   [money (chosen && member) perLimit,note (chosen && member) "Allocate each $250,000 cap by §41(f)(1) shares"],
   [note chosen "Follow prescribed payroll guidance"],
   [note chosen "Include successors under anti-avoidance rules"],
   [note chosen "Follow authorized streamlined records procedures"],
   [note chosen "Credit adjustments may trigger recapture and require amended returns"]]

end TaxLaw.BusinessCreditsLaw
