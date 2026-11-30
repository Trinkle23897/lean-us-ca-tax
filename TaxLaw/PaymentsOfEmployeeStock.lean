import TaxLaw.EmployeeStockPutRights

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EmployeePlan RetirementLaw California

def validSaleAward (x : Award) :=
  x.sold.valid && x.allocated.valid && x.sold.stamp ≤ x.allocated.stamp &&
    x.finalDebtAllocation.all (fun d => d.valid && x.sold.stamp ≤ d.stamp) &&
    x.maximumClassOwnershipBP ≤ 10000 && x.descendantAllocationBP ≤ 10000

def prohibitedSellerRows (q : EmployerStockElection) : List Finding :=
  let a := q.sale1042.filter validSaleAward
  let stock := instructionIf a.isSome
  let bar := a.any violation
  let e := q.firstAllocation.bind (fun d => earliestExpiry (.prohibited1042 d,q.noticeOfFailure))
  let date := match e with | some (.cannotExpireBefore d) => some d | _ => none
  let exit := workerPayout q.leaving
  let begins := exit.bind Prod.fst
  let years := exit.bind Prod.snd
  let rule := instructionIf true
  [instructionIf bar "Prohibit direct or substitute §1042 allocation including cooperative." ++ reviewIf (q.sale1042.isSome && a.isNone) "Verify sale, final debt allocation, dates and attribution.",
   stock "Protect nonallocation period.",
   stock "Electing seller.",
   stock "§267(b) relatives subject to exception.",
   ratioIf a.isSome ((a.map (·.maximumClassOwnershipBP)).getD 0) 10000 ++ stock "Above 25% barred independently.",
   stock "Test each outstanding class of issuer and group.",
   stock "Also total value of any such class.",
   stock "Use §318 ignoring employee trust exception.",
   instructionIf bar "Deemed payment and excise.",
   optionalAmount (a.map deemedPaid),
   centsIf bar (50*((a.map deemedPaid).getD 0)),
   optionalDate (date.filter (fun _ => bar)) ++ reviewIf (bar && date.isNone) "Obtain valid first allocation and Treasury notice to determine earliest assessment expiry.",
   optionalDate q.firstAllocation,
   optionalDate q.noticeOfFailure,
   stock "Apply special relationships and dates.",
   stock "Descendant exception to family bar.",
   stock "Lineal descendant only.",
   ratioIf (a.any (·.descendant)) ((a.map (·.descendantAllocationBP)).getD 0) 10000 ++ stock "Descendant aggregate up to 5% of attributable pool.",
   stock "Either ownership measurement suffices.",
   stock "One-year period ending at sale.",
   stock "Date of allocation.",
   optionalDate (a.map restrictedUntil),
   optionalDate (a.map (fun x => ISO.afterMonths x.sold 120)),
   optionalDate (a.bind (·.finalDebtAllocation)),
   reviewIf exit.isNone "Check account and loan-financed shares.",
   countIf begins.isSome (begins.getD 0) ++ rule "Latest year on election with applicable spousal consent.",
   rule "Retirement, disability or death within one year after separation year.",
   rule "Other separation add five plan years except timely reemployment.",
   amountIf exit.isSome (q.leaving.account-q.leaving.unpaidLoanShares) ++ rule "Exclude financed shares until year-end of full repayment.",
   countIf years.isSome (years.getD 0) ++ rule "Substantially equal at least annual installments unless varied by election.",
   countIf years.isSome 5,
   countIf years.isSome ((years.getD 0)-5) ++ rule "One extra year per commenced increment with five extra maximum.",
   amountIf true 1415000 ++ amountIf true 280000]

def syntheticStockRows (q : EmployerStockElection) : List Finding :=
  let ownership := q.ownership.bind ownershipReview
  let prohibited := ownership == some (true,true)
  let alloc := sAmount ⟨prohibited,q.firstNonallocationYear,q.sAllocation,q.deemedS,q.syntheticValue⟩
  let s := q.ownership.getD dilution
  let t := s.plain
  let u := s.expanded
  let year := ownership.any Prod.snd
  let rule := instructionIf true
  whenPlanApplies q.ownership.isSome [instructionIf prohibited "Prohibit allocation to disqualified person in S nonallocation year." ++ reviewIf ownership.isNone "Check attributed totals.",
   amountIf ownership.isSome alloc.1,
   centsIf ownership.isSome alloc.2,
   rule "Define restricted plan year.",
   instructionIf year "Restricted at some time during year.",
   instructionIf s.planHoldsS "S employer securities held.",
   ratioIf (t.ofOutstanding>0) t.distinctOwnedByDisqualified t.ofOutstanding ++ rule "Test at least half outstanding shares.",
   rule "Apply ownership rules.",
   rule "§318 with special family and option rules.",
   rule "Expand family.",
   rule "Ignore option attribution under paragraph (4).",
   rule "Count deemed shares despite employee trust exception.",
   rule "Apply synthetic attribution first.",
   rule "Determine disqualified holders.",
   instructionIf (ownership.any Prod.fst) "Disqualified person.",
   ratioIf (t.ofFamilyTest>0) t.family t.ofFamilyTest ++ rule "At least 20% family.",
   ratioIf (t.ofIndividualTest>0) t.individual t.ofIndividualTest ++ rule "At least 10% individual.",
   rule "Family of 20% holder with any deemed shares.",
   rule "Combine two sources.",
   rule "Allocated S stock.",
   rule "Share of unallocated stock.",
   rule "Use most recent allocation proportions.",
   rule "Expand family.",
   rule "Spouse.",
   rule "Own and spouse's ancestors and descendants.",
   rule "Own and spouse's siblings and their descendants.",
   rule "Spouses of these relatives.",
   rule "Disregard legally separated spouses.",
   rule "Include outstanding and deemed shares underlying synthetic interests if either test added.",
   instructionIf (personS u) "Expanded disqualified person.",
   instructionIf (sYear s.planHoldsS u) "Expanded restricted year.",
   rule "Use §318(a)(2),(3). Preserve restrictions even on dilution.",
   rule "Apply statutory definitions.",
   rule "§4975(e)(7) ESOP.",
   rule "§409(l) security.",
   rule "Acquisition and value rights including options, warrants, phantom and restricted shares.",
   rule "Implement Treasury rules.",
   instructionIf s.restrictedYearByRegulationOrOtherDate "Include avoidance structures covered by Treasury guidance or earlier restricted ownership."]

def allWorkerStock (q : EmployerStockElection) :=
  List.flatten [initialStockPlanRows q,prohibitedSellerRows q,syntheticStockRows q]

def distributionPutBy (day : Nat) : StockDelivery :=
  ⟨true,false,false,false,false,false,false,false,true,true,
    some ⟨2025,8,2⟩,some ⟨2025,9,day⟩,false,false,true⟩

def workerAllocationYear (pct : Nat) : EmployerStockElection :=
  let x := (employerShares 714 pct).independent1042Award
  ⟨false,true,⟨2010,3,1⟩,⟨2025,7,30⟩,false,250000,130000,[81000],0,0,0,75000,
    distributionPutBy 1,some x,some ⟨2014,12,31⟩,some ⟨2025,12,1⟩,
    ⟨true,true,false,2025,1450000,35000,false⟩,none,false,0,0,0⟩

def syntheticPlanYear : EmployerStockElection :=
  let q := workerAllocationYear 0
  {q with
   sale1042 := none
   noticeOfFailure := none
   firstAllocation := none
   delivery := {q.delivery with sCorp := true}
   ownership := some dilution
   firstNonallocationYear := true
   deemedS := 40000
   sAllocation := 1500}

theorem installment_put_stops_after_thirty_days :
    conformsToPut (distributionPutBy 1) ∧ !conformsToPut (distributionPutBy 2) ∧
    workerPayout (workerAllocationYear 501).leaving = some (some 2026,some 5) := by decide +kernel

theorem acquisition_debt_extends_descendant_restriction :
    (workerAllocationYear 501).sale1042.any violation ∧
    !(workerAllocationYear 500).sale1042.any violation ∧
    syntheticPlanYear.ownership.bind ownershipReview = some (true,true) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
