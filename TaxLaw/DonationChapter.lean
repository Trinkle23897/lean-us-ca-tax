import TaxLaw.GiftBudgets
namespace TaxLaw.IncomeDeductionsLaw
open Lean Checkoff CodeConstructionLaw

structure AdditionAct where
  secretaryFiled : Date
  chapter : Nat
  eligibleContingent : Bool
  deriving Repr, ToJson, FromJson, DecidableEq

def earlierSlot (a b : AdditionAct) :=
  decide (a.secretaryFiled.stamp < b.secretaryFiled.stamp ∨
    (a.secretaryFiled.stamp = b.secretaryFiled.stamp ∧ a.chapter < b.chapter))

def chosenInOrder (a : AdditionAct) (all : List AdditionAct) (removed : Nat) :=
  let earlier := all.eraseDups.filter (fun x => x.eligibleContingent && earlierSlot x a)
  all.contains a && a.eligibleContingent && earlier.length < removed

structure ChapterElection where
  choice : ChoiceFacts
  fund : Fund
  firstYear : Nat
  taxYear : Nat
  timely : Bool
  effective : Date
  newOrExtended : Bool
  repeal : Option Date
  specificYearRule : Bool
  specificAllocationRule : Bool
  old2016AppearanceAndMinimum2017 : Bool
  repealWithoutTest : Bool
  requirementDeterminedSept2016 : Nat
  act : AdditionAct
  allCandidates : List AdditionAct
  removed : Nat
  deriving Repr, ToJson, FromJson

def chapterRows (x : ChapterElection) : List EstimateLine :=
  let missing := !x.choice.filing.individualOriginal
  let calendar := (x.repeal.map (·.year)).getD 0
  let close := x.repeal.isSome && x.taxYear+1 == calendar
  let time := x.taxYear ≥ x.firstYear && x.repeal.all (fun d => x.taxYear < d.year)
  let free := x.choice.space.extraSpaceFound
  let shortage := (combinedGifts x.choice.filing).length > 1 &&
    x.choice.filing.paymentsOverLiability.toNat < total (combinedGifts x.choice.filing)
  let priority := chosenInOrder x.act x.allCandidates x.removed
  [taxLine true "Chapter implementation rules.",
   taxUnless time x.specificYearRule "List through the taxable year immediately before repeal.",
   quarterDate x.repeal.isSome ⟨calendar,12,31⟩ ++
    taxUnless (close && x.timely) missing "Pay transfer and collection costs for the prior year's designations under the former article.",
   taxUnless true x.specificAllocationRule "Apply default allocation rules.",
   noDesignee (if x.specificAllocationRule then 0 else x.choice.receiptWithNoDesignee)
     (if x.specificAllocationRule then 0 else x.choice.actualDirectCollectionCost),
   taxUnless shortage x.specificAllocationRule "Allocate pro rata for competing designations." ++
     (if shortage && !x.specificAllocationRule then giftAmount x.fund x.choice false else []),
   taxLine priority "Selected under enactment order for an available replacement slot.",
   taxLine true "Use the statutory definitions for priority.",
   taxLine x.act.eligibleContingent "New designation contingent on removal of an existing designation.",
   quarterDate x.act.eligibleContingent x.act.secretaryFiled ++
     numbers x.act.eligibleContingent x.act.chapter ++ taxLine true "Lower chapter number breaks a same-day tie.",
   taxLine free "The board may add other designations when space is available."]

def chapterDefaultRows (x : ChapterElection) : List EstimateLine :=
  let active := x.effective.valid && x.effective.stamp ≥ 20170102 && x.newOrExtended
  let stop := x.firstYear + 7
  let start := active && x.taxYear ≥ x.firstYear+2
  [taxLine active "Apply the general requirements to a new or extended voluntary designation.",
   taxLine active "Include voluntary tax contribution in the name.",
   taxLine active "Publish the award process, administrative spending and itemized awards including recipients.",
   taxLine active "Use the administering governmental entity other than FTB and Controller.",
   quarterDate (active && !x.specificYearRule) ⟨stop,1,1⟩ ++
     quarterDate (active && !x.specificYearRule) ⟨stop,12,1⟩ ++
     taxUnless active x.specificYearRule "Earlier minimum failure can end the default term.",
   baseLine start 250000, taxLine active "Continuous appropriation to statutory purposes.",
   quarterDate active x.effective]

def grandfatherRows (x : ChapterElection) : List EstimateLine :=
  let valid := x.old2016AppearanceAndMinimum2017 && !x.repealWithoutTest
  [taxUnless x.old2016AppearanceAndMinimum2017 x.repealWithoutTest "Transitional contribution floors.",
   baseLine (valid && x.taxYear == 2017) 0,
   baseLine (valid && x.taxYear == 2018) (max 250000 x.requirementDeterminedSept2016),
   taxLine x.repealWithoutTest "The independently scheduled repeal controls."]

def agingRows (x : GrantFacts) : List EstimateLine :=
  let split := seniorMoney x.balanceToProgram x.agingFinanceCap?
  let yes := recipientEligible .seniors x
  let known := 0 < x.statewidePopulation60 && x.agencyPopulation60 ≤ x.statewidePopulation60
  [privilege .seniors x, reimbursement .seniors x, baseLine yes split.1 ++
     taxLine yes "Commission on Aging funds the advisory council's operating support.",
   baseLine yes split.2 ++ [clause (yes && known) False
       (.fractionalDollars (split.2*x.agencyPopulation60) x.statewidePopulation60)] ++
     taxLine yes "Area agencies fund direct services and report receipts and uses.",
   taxLine yes "Commission allocation may carry forward and be encumbered in a subsequent year.",
   baseLine x.agingFinanceCap?.isSome (x.agingFinanceCap?.getD 80000) ++
     taxLine true "Finance may adjust the ceiling annually for salary, prices and travel reimbursements."]

def researchRow (f : Fund) (x : GrantFacts) : EstimateLine :=
  taxLine x.researchWithinIllustrativeList
    (if f == .dementia then "Includes care, treatment or cure of patients and families."
     else "Includes prevention, screening, treatment and cure research.") ++
  missingEstimate (!x.researchWithinIllustrativeList) "The list of qualifying research expenses is nonexclusive."

def policyRows (k : Nat) (x : GrantFacts) : List EstimateLine :=
  let declare := taxLine true
  let header := declare "Legislative findings in the enacted text."
  let additive := taxUnless true x.replacesPublicSupport "Support must supplement the other sources."
  match k with
  | 18743 | 18854 => [additive]
  | 18762 => [researchRow .dementia x]
  | 18792 => [researchRow .breast x]
  | 18773 => agingRows x
  | 18761 => [header,declare "Burden on patients and family caregivers.",
      declare "Historical 2008–2030 projection.",declare "Legislative finding on lifetime risk.",
      declare "Historical mortality ranking.",declare "Uncompensated family care.",
      declare "Medi-Cal cost comparison.",declare "State of research at enactment.",
      declare "Establish a systematic dementia research program."]
  | 18791 => [header,declare "Legislative findings on incidence and family costs.",
       declare "Screening and research at enactment.",declare "Support a systematic breast cancer research program."]
  | 18881 => [header,declare "Disease and family experience.",
       declare "Legislative findings on prognosis and treatment at enactment.",
       declare "Burden of continuous care and research needs.",declare "Develop an ALS research program."]
  | _ => [declare "Legislative finding in favor of public awareness of voluntary contributions."]

def sampleAct (ch : Nat) : AdditionAct := ⟨⟨2020,9,30⟩,ch,true⟩
def sampleChapter : ChapterElection :=
  let choices : List Gift := [⟨.parks,260⟩,⟨.wildlife,140⟩]
  let filing : GiftAccount := ⟨⟨choices,false,0⟩,none,299,true,false⟩
  ⟨{sampleElection .parks with filing}, .parks,2017,2025,true,⟨2017,1,2⟩,true,
    some ⟨2026,12,1⟩,false,false,true,false,265000,sampleAct 40,[sampleAct 41,sampleAct 40],1⟩
theorem enactment_tie_break :
    chosenInOrder (sampleAct 40) sampleChapter.allCandidates 1 = true ∧
    chosenInOrder (sampleAct 41) sampleChapter.allCandidates 1 = false := by decide +kernel
end TaxLaw.IncomeDeductionsLaw
