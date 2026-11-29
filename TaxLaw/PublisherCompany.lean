import TaxLaw.SubscriptionEnd
namespace TaxLaw.Conditional
open Lean
-- The choice binds the whole trade. It cannot be made per receipt.
-- Separate federal and state receipt years, reorganizations, refunds,
-- grandfathered and other deferred methods require another schedule.
structure Business where
  companyExcludingThisIncome : CorpContact.Filing
  usElection : Election
  caElection : Election
  subscriptions : List Receipt
  lastYearSubjectToStateNetIncomeTax : Bool
  corporationCeasesToExist : Bool
  allContractsSameReceiptYearTreatmentAndValidSeparateElections : Bool
  equalUnitAllocationNoRefundNoSuccessorOtherTimingOrDuplicate : Bool
  deriving Repr, FromJson, ToJson

def terms (ca : Bool) (e : Election) :=
  e.consentedRevocationFrom.isNone && !e.maintainingPreStatuteMethod &&
    (!e.immediateShortPermittedAndChosen || election ca e 2025) &&
    e.effective.all (fun y => 0 < e.first && e.first ≤ y && y ≤ 2025 && canElect ca e y)

def properReceipt (r : Receipt) :=
  r.receipt.valid && r.liabilityStarts.valid && r.scheduledEnd.valid &&
    r.receipt.stamp ≤ r.liabilityStarts.stamp && r.liabilityStarts.stamp ≤ r.scheduledEnd.stamp &&
    r.receipt.year ≤ 2025 && 2025 ≤ r.scheduledEnd.year &&
    r.directObligationGrossIncludible && periodical r.fromProduct &&
    r.unitsDue > 0 && r.dischargedBefore+r.dischargedThisYear ≤ r.unitsDue &&
    (r.liabilityStarts.year < 2025 || r.dischargedBefore == 0) &&
    (r.liabilityStarts.year ≤ 2025 || r.dischargedThisYear == 0) &&
    (r.scheduledEnd.year != 2025 || r.exceptionalEndInYear ||
       r.dischargedBefore+r.dischargedThisYear == r.unitsDue)

def applicable (x : Business) :=
  terms false x.usElection && terms true x.caElection && x.subscriptions.all properReceipt &&
    (!x.corporationCeasesToExist || x.lastYearSubjectToStateNetIncomeTax) &&
    x.allContractsSameReceiptYearTreatmentAndValidSeparateElections &&
    x.equalUnitAllocationNoRefundNoSuccessorOtherTimingOrDuplicate

def earnedNow (ca : Bool) (x : Business) :=
  x.subscriptions.map (fun q => recognizes ca (if ca then x.caElection else x.usElection)
     q x.lastYearSubjectToStateNetIncomeTax x.corporationCeasesToExist)

def entered (x : Business) : CorpContact.Filing :=
  let f := x.companyExcludingThisIncome
  let c := f.company
  {f with company := {c with
    federalAdjustment := c.federalAdjustment + (earnedNow false x).sum,
    stateAdjustmentBeforeSourcing := c.stateAdjustmentBeforeSourcing + (earnedNow true x).sum}}

structure Result where
  federalRecognized : List Nat
  californiaBeforeSourcing : List Nat
  corporation : CorpContact.Result
  deriving Repr, ToJson

def file (x : Business) : Except String Result := do
  if !applicable x then
    throw "Check separate elections, adoption year, cash method, receipt dates, deliveries, liability, no prior duplication and no §381 transfer."
  let r ← CorpContact.file (entered x)
  return ⟨earnedNow false x,earnedNow true x,r⟩

theorem publisher_tax (x : Business) (r : Result) (h : file x = .ok r) :
    let c := x.companyExcludingThisIncome.company
    let y := r.corporation
    applicable x ∧
    y.us.beforeLoss + y.stateDeductionUS =
      c.operatingProfit + c.federalAdjustment + c.nonbusinessHere + c.nonbusinessElsewhere +
       r.federalRecognized.sum ∧
    (entered x).company.stateAdjustmentBeforeSourcing =
      c.stateAdjustmentBeforeSourcing+r.californiaBeforeSourcing.sum ∧
    y.combined = y.ca.tax+y.us.netTax := by
  unfold file at h
  split at h <;> try contradiction
  cases k : CorpContact.file (entered x) <;> simp only [k,Bind.bind,Except.bind] at h <;> try contradiction
  rename_i b
  have tax := (CorpContact.received _ _ k).2.2.2
  have eq := Except.ok.inj h
  rw [←eq]
  simp only [entered] at tax ⊢
  grind

def subscriber : Receipt :=
  ⟨⟨2025,7,1⟩,⟨2025,7,1⟩,⟨2027,6,30⟩,.magazine,true,false,false,24000,24,0,6,false⟩
def firstElection : Election := ⟨some 2025,2025,true,false,none,false,false,true,false⟩
def magazine (last cessation : Bool) : Business :=
  let base := {Cases.company with state := {Cases.company.state with activities :=
                {Cases.regularCA with incorporatedHere := false}}}
  ⟨CorpContact.ordinaryFiling base,firstElection,firstElection,[subscriber],last,cessation,true,true⟩
def shortRun (rightAway : Bool) :=
  let s := {subscriber with scheduledEnd := ⟨2026,6,30⟩, unitsDue := 12, gross := 12000}
  let e := {firstElection with immediateShortPermittedAndChosen := rightAway}
  {magazine false false with subscriptions := [s], usElection := e, caElection := e}
def pastDues (exitNow : Bool) : Transition :=
  ⟨2024,[⟨2022,2024,18000,18000⟩,⟨2023,2025,9000,7000⟩],exitNow,50000,true⟩
end TaxLaw.Conditional
