import TaxLaw.PersonalLimitAccount

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open FilingCredit (Worksheet Advance ChildLines)
open TaxCode.Individual
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

/-- 2025 eligibility and computation. The optional advance is a
    separate historical reconciliation under §24(j). -/
structure DependentClaim where
  family : Worksheet
  refundPolicy : Personal.ChildPolicy := .requireAgreement
  historicalAdvance : Option Advance := none
  deriving Repr, ToJson, FromJson

def compareChild (v : ChildLines) : Personal.RefundComparison :=
  ⟨v.refundableUnderChildOnlyCap,v.refundableUnderCombinedUnusedCap⟩

def chosenChild (q : DependentClaim) : Option (Nat × Nat) := do
  let c ← (FilingCredit.evaluateCredits q.family).toOption
  let v := c.childAndOther
  guard ((compareChild v).resolved q.refundPolicy)
  return (v.nonrefundable.toNat,((compareChild v).selected q.refundPolicy).toNat)

def sampleChild : DependentClaim :=
  {family := FilingCredit.worksheetSample true}
def partlyPhased (policy : Personal.ChildPolicy) : DependentClaim :=
  let other := (FilingCredit.identification (.timely .itin)).record
  let child := (FilingCredit.identification FilingCredit.workId).record
  let v := {sampleChild.family with
    members := [(1,child),(2,other)],agi := 224000,
    receipts := [.taxableEmployee 50000 0 true],taxes := ⟨3825,0,0,0,0,0⟩}
  {family := v,refundPolicy := policy}

set_option maxRecDepth 100000 in
theorem refund_interpretations_exposed :
    chosenChild sampleChild = some (0,1125) ∧
    chosenChild (partlyPhased .requireAgreement) = none ∧
    chosenChild (partlyPhased .schedule8812) = some (0,1500) ∧
    chosenChild (partlyPhased .upstreamReading) = some (0,1000) := by decide +kernel

def basicChildRows (p : DependentClaim) : CreditRows :=
  let x := p.family
  let q := FilingCredit.derive24 x
  let explicit := chosenChild p
  let r := (FilingCredit.evaluateCredits x).toOption
  let ok := r.isSome
  let lines := (r.map (·.childAndOther)).getD FilingCredit.noChild
  let entitled := ok && !q.barredChild && q.period != .otherShort &&
    (FilingCredit.route q.possession).individual != .noFederal24
  let m := FilingCredit.magi24 q
  let f := q.filing
  let joint := f == .mfj
  let c := D.CtcCounts.mk q.kidsCounted8812 q.othersCounted8812
  let alt := lines.payrollAlternativeAvailable
  let taxes := q.taxes
  let net := roundDollar (FilingCredit.socialTwice taxes) 2
  let history := x.childHistory
  let numbers := FilingCredit.ctcFiler x.head.id (x.spouse.map (·.id))
  let timely := FilingCredit.odcFiler x.head.id (x.spouse.map (·.id))
  let people := x.members.map Prod.snd
  let fallbacks := people.filter (fun a => a.age < 17 && a.qualifyingChild152IncludingAnyRelease &&
    (FilingCredit.roles a x.head.id (x.spouse.map (·.id))).forODC)
  [[money ok lines.nonrefundable.toNat,requireReview (!ok) "Reconcile §152 claims, numbers, tax room and possession law"],
   [money entitled (D.ctcReduction f m).toNat,note entitled "Reduce by $50 for each started $1,000 of modified AGI above threshold"],
   [money true (D.ctcThreshold f).toNat],
   [money joint 400000,note joint "Post-2017 substitution"],
   [money (!x.married7703a) 200000],
   [money (x.married7703a && !joint) 200000],
   [note true "Apply §7703"],
   [note true "Qualifying dependent child"],
   [countWhen entitled c.children.toNat],
   [countWhen true (people.filter (!·.citizenNationalOrUSResidentOrEligibleAdoption)).length,
    note true "Exclude solely contiguous-country dependents"],
   [money explicit.isSome ((explicit.map Prod.snd).getD 0),
    requireReview (ok && explicit.isNone) "Child-only and combined unused-credit readings differ. Specify a policy."],
   [money entitled (D.actcCapA f m c).toNat],
   [money entitled (lines.afterPhaseout-lines.nonrefundable).toNat,note entitled "Limit by new capacity"],
   [money entitled (D.pctRound (D.pos (q.earned8812-2500)) D.actcRateBp).toNat,
    note entitled "Include excluded combat pay"],
   [money alt (net-q.eitcAllowed).toNat],
   [money alt net.toNat],
   [money alt q.eitcAllowed],
   [note true "Additional credit enters refundable credits under subpart C"],
   [note true "Compute §24 payroll alternative"],
   [fractional alt (FilingCredit.socialTwice taxes) 2],
   [money alt (taxes.employee3101+taxes.railroad3201a)],
   [fractional alt taxes.selfEmployment1401 2],
   [fractional alt taxes.representative3211a 2],
   [money alt taxes.refund6413c,note alt "Remove special refunds"],
   [money alt taxes.equivalent3121l],
   [money q.elects911 0,note q.elects911 "No refundable additional child credit"],
   [countWhen ok (people.filter (fun a => a.nameIdentificationOn8812 &&
      (a.id.dependentTIN || FilingCredit.deceased a))).length],
   [money (!timely) 0],
   [money (x.period == .otherShort) 0,note (x.period == .closedOnDeath) "Death closing excepted"],
   [money q.barredChild 0],
   [note q.barredChild "Review prior denial"],
   [countWhen (history.fraud.any (PersonalCredit.stillBarred 10 2025)) 10],
   [countWhen (history.recklessNotFraud.any (PersonalCredit.stillBarred 2 2025)) 2],
   [money (history.earlierDeficiencyProceedings && !history.requiredEligibilityProofProvided) 0],
   [note true "Use the post-2017 provisions with amendments effective in 2025"],
   [money true D.ctcPerChild.toNat],
   [money true (D.ctcThreshold f).toNat],
   [money entitled (500*q.othersCounted8812)],
   [note true "Same citizenship, nationality and residence restriction"],
   [countWhen entitled fallbacks.length],
   [money true D.actcPerChildCap.toNat,money entitled lines.refundableUnderChildOnlyCap.toNat,
    money entitled lines.refundableUnderCombinedUnusedCap.toNat,
    note true "Child-only interpretation followed by Schedule 8812 comparison"],
   [money true 2500],
   [countWhen numbers q.kidsCounted8812,note (!numbers) "Check $500 dependent credit instead"],
   [note numbers "At least one timely eligible SSN on a joint return and timely number for each filer"],
   [countWhen ok q.kidsCounted8812],
   [note true "Qualifying SSA number"],
   [note numbers "Citizenship or specified work-authorizing status"],
   [note numbers "Before return due date, including applicable extensions"],
   [money true D.actcPerChildCap.toNat],
   [money true 1400],
   [countWhen true 2017],
   [note true "Index ordinary child amount from 2026"],
   [money true 2200],
   [countWhen true 2024],
   [money true 100,note true "Round index increase down to a multiple"]]

def childAdvanceRows (p : DependentClaim) : CreditRows :=
  let prior := p.historicalAdvance.isSome
  let a := p.historicalAdvance.getD FilingCredit.illustrativeAdvance
  let r := FilingCredit.reconcile a
  let limit := r.denominator
  let excess := prior && a.paid7527A > a.beforeReconciliation24
  let territory := p.family.possession
  let route := FilingCredit.route territory
  let (mirror,pr,samoa,approved) := match territory with
    | .none => (false,false,false,false)
    | .mirror known _ _ => (known,false,false,false)
    | .puertoRico yes => (false,yes,false,false)
    | .americanSamoa plan _ _ _ => (false,false,true,plan)
  let transfer := route.transferToGovernmentUnder1324b2
  let barred := route.individual == .noFederal24
  [[money prior r.remainingCredit,note (!prior) "No §7527A payment month in 2025",
    note prior "Separate historical reconciliation. Omitting required reduction is a math error."],
   [fractional excess r.additionalTaxNumerator limit,note excess "Omitting required tax increase is a math error"],
   [money (excess && a.magi ≤ limit) r.maximumProtection],
   [fractional (excess && a.magi > limit) r.protectionNumerator limit],
   [money prior limit],
   [money (prior && (a.filing == .mfj || a.filing == .qss)) 60000],
   [money (prior && a.filing == .hoh) 50000],
   [money (prior && (a.filing == .single || a.filing == .mfs)) 40000],
   [money excess r.maximumProtection],
   [money excess 2000],
   [countWhen excess (a.childrenForAdvances-a.childrenForCredit)],
   [money mirror (transfer.getD 0),note mirror "Secretary's loss payment to the possession"],
   [money (mirror && barred) 0],
   [note mirror "Possession determines resident tax under a mirror code"],
   [note pr "Former refundable-credit cross-reference"],
   [note pr "No advance under §7527A"],
   [note pr "Bona fide Puerto Rico resident after 2021"],
   [money (pr && (chosenChild p).isSome) (((chosenChild p).map Prod.snd).getD 0)],
   [note pr "Payroll alternative without the three-child threshold"],
   [money approved (transfer.getD 0)],
   [note approved "Prompt distribution plan approved"],
   [money (approved && barred) 0],
   [note (samoa && !approved) "No approved plan"],
   [note samoa "2021 special substitution ended"],
   [requireReview (route.individual == .similarRuleForSamoa) "Apply rules similar to the Puerto Rico rule under possession law"],
   [money transfer.isSome (transfer.getD 0),note transfer.isSome "31 USC §1324(b)(2) payment"]]

inductive ChildLimitQuery where
  | dependentsAndRefund (q : DependentClaim)
  | personalCeiling (q : PersonalCredit.Charges)
  | foreignAllowance (q : ForeignPersonal)
  deriving Repr, ToJson, FromJson

def childLimitPlan : ChildLimitQuery → Plan CreditEffect
  | .dependentsAndRefund q => ⟨"US:24",basicChildRows q ++ childAdvanceRows q⟩
  | .personalCeiling q => ⟨"US:26",personalCeilingRows q⟩
  | .foreignAllowance q =>
    let v := amount27 q
    ⟨"US:27",[[money v.isSome ((v.map Prod.fst).getD 0),money v.isSome ((v.map Prod.snd).getD 0),
      note v.isSome "Regular and tentative minimum tax relief under §901",
      requireReview v.isNone "Determine eligibility, foreign source, categories and §904 limitations"]]⟩

abbrev personalLimitsRule := readPlan childLimitPlan

theorem personalLimits_cases (k : String) (x : ChildLimitQuery) (v : Judgments CreditEffect) :
    resolve (personalLimitsRule k) x = some v ↔ permits (personalLimitsRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
