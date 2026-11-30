import TaxLaw.AdoptionCreditComputation

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open PersonalCredit (Adoption Cost)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

/-- GPO prints captions in separate paragraphs. These indices repeat
    the operative judgment at its caption. Omitted provisions have no
    index. The source-specific facts and dollar rules are applied first. -/
def gpoFamilyRows (positions : List Nat) (entries : CreditRows) : CreditRows :=
  positions.map fun i => entries[i]?.getD []

def adoptionRows (current : Bool) (x : AdoptionLedger) : CreditRows :=
  let file := placementLedger current x
  let c := adoptionForReturn x
  let ok := file.isSome
  let u := file.getD ⟨⟨0,0,0,0⟩,0,0,[],none⟩
  let good := c.jointOrEligibleSeparateAndIdentification && !c.spousesChild
  let special := specialPlacement current c
  let yr := placementYear current
  let amount := fun (k : Cost) =>
    if current then PersonalCredit.eligibleSpend c k else priorAdoptionCost c k
  let spend := fun (accept : Cost → Bool) => ((c.costs.filter accept).map amount).sum
  let costs := spend (fun _ => true)
  let eligible := c.costs.any (·.eligibleAgeOrDisabledAtExpense)
  let govt := Norms.agencyAccepted current c.government
  let findings := x.supportingFindings
  let magi := adoptMAGI x
  let maxCost := placementLimit current
  let phase := placementStart current
  [[money ok u.credit.allowed,requireReview (!ok) "Verify claimant, age at expense, prior amounts, allocation and dates"],
   [countWhen true yr,note true "Distinguish domestic and foreign at the start of the adoption"],
   [money (ok && c.domestic) (spend (fun k => k.year+1 == yr)),note c.domestic "Pre-final costs generally follow payment by one tax year, including unsuccessful attempts"],
   [money (ok && c.finalYear.isSome) (spend (fun k => k.year == yr))],
   [money (ok && special && good) (maxCost-c.usedExpensesPreviousYears-costs),
    note special "Final-year deemed qualified costs"],
   [money (current && ok) u.credit.refundable,note current "Up to $5,000 per child of current credit under subpart C"],
   [money ok (maxCost-c.usedExpensesPreviousYears),money ok u.credit.considered],
   [money ok (u.credit.considered-u.credit.allowed),note true "Phase out after per-child ceiling, before carryforward"],
   [money true phase,money ok (magi-phase)],
   [money true 40000],
   [money ok magi,note ok "Restore §§911, 931, 933"],
   [countWhen ok (c.costs.filter (·.otherFederalCreditOrDeduction)).length,note true "Exclude costs used elsewhere"],
   [money ok ((c.costs.map (·.reimbursedOrFunded)).sum),note true "Remove government funding"],
   [money ok u.nonrefundableUsed,money ok u.carried.sum,note true "Apply §26 after other subpart A credits except §25D"],
   [money ok u.expired,countWhen ok 5,note ok "Use oldest first. Expire unused sixth-year balance."],
   [note true "Adoption, child and special-needs requirements"],
   [money (ok && good) costs],
   [note (ok && good) "Direct expense principally for legal adoption"],
   [countWhen ok (c.costs.filter (!·.reasonableNecessaryLawfulAdoptionNotSurrogate)).length],
   [money c.spousesChild 0],
   [money (ok && good) costs,note true "Remove employer and other reimbursements"],
   [note (eligible || special) "Eligible individual by age or incapacity"],
   [countWhen (findings.any (·.ageWhenPaid < 18)) ((findings.map (·.ageWhenPaid)).getD 0)],
   [note (findings.any (·.incapableOfSelfCare)) "Incapable of self-care"],
   [note special "Special-needs determination"],
   [note (govt && c.foundNoReturnAndNoPlacementWithoutAssistance) "Authorized government determines no return home"],
   [note (govt && c.foundNoReturnAndNoPlacementWithoutAssistance) "Specific barrier to placement without assistance"],
   [note c.domestic "Citizen or resident"],
   [note (!c.domestic) "Foreign adoption"],
   [money (!c.domestic && c.finalYear.isNone) 0],
   [money (ok && !c.domestic && c.finalYear == some yr) (spend (fun k => decide (k.year < yr)))],
   [note c.jointOrEligibleSeparateAndIdentification "Apply §21 marital status including eligible separated filers"],
   [money (!c.jointOrEligibleSeparateAndIdentification) 0,note true "Provide known name, age and TIN"],
   [note (findings.any (fun a => a.alternativeRequiredBySecretary && a.furnishedAlternative)) "Authorized substitute"],
   [money u.netBasisIncrease.isSome (u.netBasisIncrease.getD 0)],
   [money true maxCost,money true phase],
   [money true 10000,money true 150000],
   [countWhen true 2001],
   [money true 10,note true "Round indexed amounts to nearest multiple"],
   [money current 5000],
   [countWhen current 2026,note current "Refundable limit first indexed"],
   [countWhen current 2024],
   [money ok x.otherClaimantsUse,note true "Pool applicable limits for unmarried claimants adopting the same child"]]

def gpoAdoptionRows (x : AdoptionLedger) : CreditRows :=
  gpoFamilyRows
    [0,0,0,1,1,2,3,4,4,6,6,6,7,7,7,8,9,10,10,11,11,11,12,12,13,13,13,14,14,
     15,15,16,16,17,18,19,20,21,21,22,23,24,24,25,26,27,28,28,29,30,31,31,31,
     32,32,32,33,33,34,34,35,35,36,37,38,42,42]
    (adoptionRows false x)

structure EmployeeAdoption where
  benefits : PersonalCredit.Benefits
  program : Norms.Plan137
  voteStockS : Option (Nat × Nat) := none
  employerMAGIAndReimbursementsVerified : Bool
  deriving Repr, ToJson, FromJson

def employerAdoptionRows (x : EmployeeAdoption) : CreditRows :=
  let b := x.benefits
  let v := x.voteStockS.getD (0,0)
  let approved := Norms.employeeEligible137 x.program x.voteStockS.isSome v.1 v.2
  let ok := x.employerMAGIAndReimbursementsVerified && v.1 ≤ 10000 && v.2 ≤ 10000 &&
    b.previouslyCounted137 ≤ 17280 && approved == b.exclusiveWrittenPlanMeets127OrArmedProgram
  let qualified := ok && approved
  let excluded := PersonalCredit.exclusion137 b
  let military := match x.program with | .military1052 | .maritimeSuccessorTo541 => true | _ => false
  let cap := 17280-b.previouslyCounted137
  let special := PersonalCredit.specialNeeds b.child
  [[money ok excluded,requireReview (!ok) "Reconcile eligibility, annual expenses and the separate Form 8839 MAGI"],
   [money (qualified && special) (cap-b.qualifiedForYear)],
   [money ok cap],
   [money ok excluded,note ok "Exclusion after the separate income phaseout"],
   [money ok (b.magi137-259190)],
   [money true 40000],
   [money ok b.magi137],
   [note ok "Compute before §§85(c), 137, 221, 911, 931 and 933"],
   [note ok "Compute after §§86, 135, 219 and 469"],
   [note (approved && !military) "Separate exclusive written employee program"],
   [note approved "Adoption assistance"],
   [rateWhen (approved && !military) 500,
    note (approved && !military) "§127 class, owner share, funding and notice standards"],
   [note military "Armed forces or Coast Guard program"],
   [money ok b.qualifiedForYear,note ok "Use §23(d) without subtracting this employer's reimbursement"],
   [note ok "Apply foreign finality, filing, identification and basis adjustment rules"],
   [money true 17280,money true 259190],
   [money true 10000,money true 150000],
   [countWhen true 2001],
   [money true 10,note true "Nearest multiple"]]

def adoptingEmployee : EmployeeAdoption :=
  let q := Norms.deemedExample true
  ⟨Norms.worksheet137 q,q.employerProgram,none,true⟩

inductive PlacementQuery where
  | adopted (q : AdoptionLedger)
  | adoptedEarlier (q : AdoptionLedger)
  | receivedAssistance (q : EmployeeAdoption)
  deriving Repr, ToJson, FromJson

def placementPlan : PlacementQuery → Plan CreditEffect
  | .adopted q => ⟨"US:23",adoptionRows true q⟩
  | .adoptedEarlier q => ⟨"US:23@GPO2024",gpoAdoptionRows q⟩
  | .receivedAssistance q => ⟨"US:137",employerAdoptionRows q⟩

abbrev placementAwardsRule := readPlan placementPlan

theorem placementAwards_cases (k : String) (x : PlacementQuery) (v : Judgments CreditEffect) :
    resolve (placementAwardsRule k) x = some v ↔ permits (placementAwardsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
