import TaxLaw.PermittedUsesOfSalesRecords
import TaxLaw.FranchiseRightsAdministration

namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

inductive AssessmentForList where
  | final6481or6511 | due6536 | selfAssessed | other
  deriving DecidableEq, Repr, ToJson, FromJson
structure RecordedTaxLien where
  part : String
  countyRecorderCalifornia : Bool
  noticeDate : Date
  delinquentDays : Nat
  basis : AssessmentForList
  noticedCents : Nat
  additionalInterestAndPenaltyCents : Nat
  paidCents : Nat
  deriving Repr, ToJson, FromJson
def qualifiesForListing (income : Bool) (x : RecordedTaxLien) :=
  x.noticeDate.valid && x.countyRecorderCalifornia &&
    if income then x.part == "10" || x.part == "11"
    else x.part == "1" && x.delinquentDays > 90 && x.basis != .other
def netListedAmount (ls : List RecordedTaxLien) :=
  (ls.map (fun t => t.noticedCents+t.additionalInterestAndPenaltyCents)).sum - (ls.map (·.paidCents)).sum
def earliestListedLien (ls : List RecordedTaxLien) : Option Date :=
  ls.foldl (fun earliest x => some (Procedure.earlier x.noticeDate earliest)) none
structure ListedDelinquency where
  liens : List RecordedTaxLien
  eligibleRank : Nat
  litigated : Bool
  paymentArrangementAgreed : Bool
  compliant : Bool
  filedTitle11 : Bool
  contacted : Bool
  resolutionAccepted : Bool
  verifiedBankruptcyActive : Bool
  verifiedBankruptcyEnded : Bool
  assetsUnavailable : Bool
  deemedUncollectible : Bool
  certifiedNoticeReceiptRequestedDaysAgo : Option Nat
  paidOrArrangedWithin30Days : Bool
  onListNow : Bool
  removedUnderF1 : Bool
  defaultAfterRemoval : Bool
  paidInWholeOrPartAndRequestsPaymentOnList : Bool
  corporationOrLLC : Bool
  deriving Repr, ToJson, FromJson
def anonymousListRecord (income : Bool) (x : ListedDelinquency) : TraderRights.PublicRecord :=
  let liens := x.liens.filter (qualifiesForListing income)
  let resolved := x.contacted && x.resolutionAccepted
  let bankruptcy := x.verifiedBankruptcyActive || (x.verifiedBankruptcyEnded && x.assetsUnavailable)
  ⟨!liens.isEmpty,x.eligibleRank,netListedAmount liens,(liens.head?.map (·.delinquentDays)).getD 0,
   x.litigated,x.paymentArrangementAgreed && x.compliant,x.filedTitle11,x.certifiedNoticeReceiptRequestedDaysAgo,
   x.paidOrArrangedWithin30Days,x.onListNow,x.removedUnderF1 && x.defaultAfterRemoval,
   resolved,bankruptcy,x.deemedUncollectible,x.paidInWholeOrPartAndRequestsPaymentOnList⟩
def barredFromList (income : Bool) (r : TraderRights.PublicRecord) :=
  if income then r.complyingWithAgreedArrangement || r.filedForBankruptcy || r.contactAndResolutionArranged
  else TraderRights.excluded r
def topListQualified (income : Bool) (r : TraderRights.PublicRecord) :=
  if income then r.eligibleDeterminationOrSelfAssessmentAndRecordedLien &&
    r.outstandingCents > 10000000 && r.eligibleRank ≥ 1 && r.eligibleRank ≤ 500 && !barredFromList true r
  else TraderRights.initial r
def repeatListing (income : Bool) (r : TraderRights.PublicRecord) :=
  !r.alreadyListed && r.removedAfterArrangementThenDefaulted && !barredFromList income r
def shouldListFirst (income : Bool) (r : TraderRights.PublicRecord) :=
  !r.alreadyListed && !repeatListing income r && topListQualified income r && !r.paidOrArrangedTimely &&
    r.certifiedPreliminaryReturnReceiptRequestedDaysAgo.any (· > 30)
def debtorListRows (src : String) (x : ListedDelinquency) : Plan Effect :=
  let income := src == "19195"
  let r := anonymousListRecord income x
  let flags := TraderRights.flags r
  let qualified := topListQualified income r
  let first := shouldListFirst income r
  let liens := x.liens.filter (qualifiesForListing income)
  let earliest := earliestListedLien liens
  let onList := first || x.onListNow || (!income && repeatListing income r)
  let disclose := directRow onList
  let head := [directRow true (if income then "At least twice a year disclose the 500 largest recorded Part 10 and 11 delinquencies over $100,000."
        else "Each quarter publish the 500 largest eligible Part 1 delinquencies over $100,000.") ++
    directRow qualified "Qualifies for preliminary notice at the verified rank."]
  let determination := if income then [] else [
    directRow (!liens.isEmpty) "Final Article 2 or 3 determination, Article 4 payable amount or self-assessment.",
    directRow (!liens.isEmpty) "Notice of state tax lien recorded with a California county.",
    directRow (!liens.isEmpty) "Count amounts delinquent more than 90 days."]
  let excluded := [directRow (barredFromList income r) "Exclude this delinquency."] ++
    (if income then [] else [directRow r.litigated "Pending court litigation."]) ++
    [directRow r.complyingWithAgreedArrangement "Complying with a mutually agreed payment arrangement.",
     directRow r.filedForBankruptcy "Title 11 bankruptcy protection filed."] ++
    (if income then [directRow r.contactAndResolutionArranged "FTB accepted a resolution after contact."] else [])
  let content := [disclose "Include statutory particulars for each listed debtor.",
    disclose (if income then "Include names and addresses of liable persons." else "Include names and last known addresses of liable persons."),
    [clause onList False (.cents r.outstandingCents)],
    [clause (onList && earliest.isSome) False (.deadline (earliest.getD ⟨1,1,1⟩))],
    disclose "Identify the type of delinquent tax."] ++
    (if income then [
      disclose "Include type, status and number of occupational and professional licenses.",
      directRow (onList && x.corporationOrLLC)
        "Name principal officers and titles from the Secretary of State statement or tax return. A sole listing as officer is exempt from BPC 494.5 and PCC 10295.4."] else [])
  let publication := [
    directRow (qualified && !x.onListNow && !repeatListing income r)
      "Before initial publication mail written notice by certified mail requesting a return receipt. Allow 30 days to pay or arrange payment." ++
    directRow first "Include this delinquency following the notice period.",
    directRow true "Each published list must also include correction and satisfaction information.",
    directRow true "Include the tax office telephone number and address for errors.",
    directRow true "Include the total number of formerly listed persons satisfying their debts in full and aggregate dollars paid on those debts."]
  let remove := directRow x.onListNow
  let whenRemoved := [
    directRow flags.expediteRemovalBusinessDays.isSome "Remove as promptly as feasible within five business days of the event.",
    directRow (x.onListNow && r.contactAndResolutionArranged) "Contact and arranged resolution.",
    directRow (x.onListNow && x.verifiedBankruptcyActive) "Verified initiation of active bankruptcy.",
    directRow (x.onListNow && x.verifiedBankruptcyEnded && x.assetsUnavailable) "Verified closed bankruptcy and no available assets.",
    directRow (x.onListNow && x.deemedUncollectible) "Agency determined uncollectibility.",
    remove "After full or partial satisfaction a listed person may request inclusion of payments." ++
      directRow flags.disclosePaymentsQuickly "Include these payments as promptly as feasible.",
    directRow x.removedUnderF1 "Comply with the terms of the arranged resolution." ++
      directRow (repeatListing income r) (if income then "FTB may relist without a new notice." else "Board must relist without a new notice.")]
  ⟨src,head ++ determination ++ excluded ++ content ++ publication ++ whenRemoved⟩
def debtorExample (income : Bool) : ListedDelinquency :=
  ⟨[⟨if income then "11" else "1",true,⟨2025,1,1⟩,91,.selfAssessed,10100000,1,100000⟩],
    500,false,false,false,false,false,false,false,false,false,false,some 31,false,false,false,false,false,true⟩
theorem debtor_list_cutoffs :
    let r := anonymousListRecord true (debtorExample true)
    shouldListFirst true r ∧ !shouldListFirst true {r with outstandingCents := 10000000} ∧
    !shouldListFirst true {r with eligibleRank := 501} ∧
    !shouldListFirst true {r with removedAfterArrangementThenDefaulted := true} ∧
    !shouldListFirst true {r with certifiedPreliminaryReturnReceiptRequestedDaysAgo := some 30} ∧
    shouldListFirst true {r with litigated := true} ∧
    !shouldListFirst false {r with litigated := true} ∧
    !shouldListFirst false {r with delinquentDays := 90} ∧
    shouldListFirst true {r with delinquentDays := 90} := by decide +kernel
end TaxLaw.StateProcedureLaw
