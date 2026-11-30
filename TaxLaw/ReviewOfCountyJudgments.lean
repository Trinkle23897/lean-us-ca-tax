import TaxLaw.LocalRefundActions

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure StatePetition where
  timely : Bool
  intendedClaim : Bool
  issuesRaised : List String
  decisionOrFindingsMailed : List Date
  deriving Repr, ToJson, FromJson
def statePetitionDates (p : StatePetition) :=
  if p.timely && p.intendedClaim then p.decisionOrFindingsMailed else []
structure JoinedRefundAction where
  state721 : Bool
  statePropertyOrDenied254_5OrArtXIIIReview : Bool
  stateAssessee : Bool
  oneComplaintJoinedForYear : Bool
  namedCounties : Bool
  namedBoard : Bool
  serviceOnlyOnBoard : Bool
  boardCostsByCourt : Nat
  localAGOfficeOrSignificantPresence : Bool
  claimsUnder5140Joined : Bool
  taxesPaid : Date
  commenced : Date
  petition741 : StatePetition
  petition747 : StatePetition
  valuationAndAllocationGrounds : List String
  countyCollectedForCity : Bool
  countyReceivedSummons : Option Date
  countyAdvisedByBoard : Option Date
  cityReceivesNotice : Option Date
  countyNoticeFeeByCourt : Nat
  awardWithInterest : Nat
  entityShare : Nat
  heldOrPayableToEntity : Nat
  nextApportionment : Option Date
  agreedDueOn : Option Date
  agreedNoFurtherInterest : Bool
  deriving Repr, ToJson, FromJson
def stateRefundLimit (p : JoinedRefundAction) : Option Date := do
  let days := statePetitionDates p.petition741 ++ statePetitionDates p.petition747
  let first ← days.head?
  guard (days.all Date.valid)
  return Procedure.months (days.foldl OwnerRedemption.laterDate first) 48
def joinedActionRows (src : String) (p : JoinedRefundAction) : Plan RegionalEffect :=
  let special := src=="5148"
  let onCity := p.countyCollectedForCity && special == p.state721
  let received := if special then p.countyAdvisedByBoard else p.countyReceivedSummons
  let due := fun (d : Option Date) => dueOn (onCity && d.any Date.valid) (California.Statute.plusDays 30 (d.getD p.commenced))
  let defer := p.agreedDueOn.orElse fun _ => p.nextApportionment
  let city := regionalRow onCity "Sue county. County notices city. City may intervene. Assessee pays nonrecoverable reasonable fee set by court." ++
    due received ++ due p.cityReceivesNotice ++ regionalAmount onCity p.countyNoticeFeeByCourt
  let county := regionalRow true "Includes city and county."
  let award := (onCity || (special && p.state721)) && p.awardWithInterest>0
  let recovery := min p.entityShare p.awardWithInterest
  let allocation := regionalRow award "Judgment exclusively against county. May recover each entity share separately and offset held or payable amounts." ++
    regionalAmount award recovery ++ regionalAmount award (min recovery p.heldOrPayableToEntity) ++
    regionalRow award "May defer until next apportionment or agreed date." ++ dueOn (award && defer.any Date.valid) (defer.getD p.commenced) ++
    regionalRow (award && !p.agreedNoFurtherInterest) "Interest accrues on deferral."
  let a := p.petition741
  let b := p.petition747
  let named := p.namedCounties && p.namedBoard
  let limit := stateRefundLimit p
  let claim := a.timely && a.intendedClaim || b.timely && b.intendedClaim
  let grounds := p.valuationAndAllocationGrounds.all fun g => a.issuesRaised.contains g || b.issuesRaised.contains g
  let timely := limit.any (fun d => withinProgram p.taxesPaid d p.commenced) &&
    (statePetitionDates a ++ statePetitionDates b).all (fun d => d.stamp≤p.commenced.stamp)
  let proper := p.state721 && p.stateAssessee && p.oneComplaintJoinedForYear && named && p.serviceOnlyOnBoard &&
    p.localAGOfficeOrSignificantPresence && grounds && claim && timely && !p.claimsUnder5140Joined
  let deadlines := fun q => parcelTest (! (statePetitionDates q).isEmpty)
  if !special then ⟨src,[city ++ allocation ++ regionalRow p.state721 "Use §5148 state assessment action.",county,
    regionalRow (p.state721 || p.statePropertyOrDenied254_5OrArtXIIIReview) "Join BOE."]⟩
  else ⟨src,[regionalRow p.state721 "Use exclusive state assessment procedure." ++ parcelTest proper,
    parcelTest (p.stateAssessee && p.oneComplaintJoinedForYear),parcelTest named ++ city ++ allocation,county,
    regionalRow p.state721 "Serve BOE only as counties' agent. Pay reasonable court-prescribed costs." ++ regionalAmount p.state721 p.boardCostsByCourt,
    parcelTest p.localAGOfficeOrSignificantPresence,parcelTest grounds,parcelTest (!a.issuesRaised.isEmpty),parcelTest (!b.issuesRaised.isEmpty),
    parcelTest claim,dueOn limit.isSome (limit.getD p.commenced) ++ parcelTest timely,
    deadlines a,deadlines b,parcelTest (!p.claimsUnder5140Joined),regionalAmount (p.state721 && award) p.awardWithInterest]⟩
def apportionedSuit : JoinedRefundAction :=
  ⟨true,true,true,true,true,true,true,23000,true,false,⟨2025,12,10⟩,⟨2026,2,9⟩,
    ⟨true,true,["value"],[⟨2025,11,24⟩]⟩,⟨true,true,["allocation"],[⟨2025,12,1⟩]⟩,["value"],true,
    none,some ⟨2026,2,14⟩,some ⟨2026,2,18⟩,7500,890000,460000,300000,some ⟨2027,4,30⟩,none,false⟩
theorem later_petition_controls :
    stateRefundLimit apportionedSuit = some ⟨2029,12,1⟩ ∧
    stateRefundLimit {apportionedSuit with petition747 := {apportionedSuit.petition747 with intendedClaim := false}} =
      some ⟨2029,11,24⟩ := by decide +kernel

/-- Net annualized earnings and pooled principal refer to the fiscal year preceding calculation. -/
structure CountyPoolRefund where
  due : Date
  paid : Date
  principal : Nat
  computedOn : Date
  computationThrough : Date
  mailedOrDelivered : Date
  countyYearEnds : Date
  idleFunds : Nat
  annualizedGrossEarnings : Nat
  annualizedAdministrativeCost : Nat
  dayCountBasis : Nat
  historicalRatePPM : Option Nat
  paidUsingPre2009Rate : Bool
  timelyApplication : Bool
  baseYearCorrection : Bool
  correction4831Or4876 : Bool
  eminentDeed : Option Date
  claimRequired : Bool
  claimDate : Option Date
  reductionApplicationClaim : Bool
  notice2635 : Option Date
  authorized69_69_3_170 : Option Date
  deriving Repr, ToJson, FromJson
def countyPooledRate (q : CountyPoolRefund) : Rat :=
  ((q.annualizedGrossEarnings : Rat)-q.annualizedAdministrativeCost)/q.idleFunds
def countyRefundStart (q : CountyPoolRefund) : Option Date :=
  if q.eminentDeed.isSome then q.eminentDeed
  else if q.timelyApplication || q.baseYearCorrection || q.correction4831Or4876 then some q.paid
  else q.claimDate.map (fun d => ParcelRefund.beginDay q.paid (.other d))
def zeroRefundInterest (q : CountyPoolRefund) :=
  q.notice2635.any (fun n => n.valid && !paidByDate (California.Statute.plusDays 30 n) q.claimDate) ||
    q.authorized69_69_3_170.any (fun a => a.valid && DefaultSale.noticeWindow 0 120 a q.mailedOrDelivered)
def calculatedCountyInterest (q : CountyPoolRefund) : Option Rat := do
  guard (q.due.valid && q.paid.valid && q.mailedOrDelivered.valid && q.dayCountBasis>0 &&
    q.mailedOrDelivered.stamp>19970101 && !q.paidUsingPre2009Rate &&
    [q.claimDate,q.eminentDeed,q.notice2635,q.authorized69_69_3_170].all (fun d => d.all Date.valid))
  if zeroRefundInterest q then return 0
  let start ← countyRefundStart q
  guard (paidByDate q.computationThrough (some start) && DefaultSale.noticeWindow 0 30 q.computationThrough q.mailedOrDelivered)
  let rate ← if q.due.stamp<19930301 then q.historicalRatePPM.map (fun (n : Nat) => (n : Rat)/1000000)
    else if q.computedOn.valid && q.countyYearEnds==⟨Supp.fiscal q.computedOn,6,30⟩ && q.idleFunds>0
    then some (max (3/100 : Rat) (countyPooledRate q)) else none
  let cents := (q.principal : Rat)*rate*(civilDay q.computationThrough-civilDay start : Nat)/q.dayCountBasis
  return if cents≥1000 then cents else 0
def poolInterestRows (src : String) (q : CountyPoolRefund) : Plan RegionalEffect :=
  let money := calculatedCountyInterest q
  let early := q.due.stamp<19930301
  let start := countyRefundStart q
  let direct := (q.timelyApplication || q.baseYearCorrection || q.correction4831Or4876) && q.eminentDeed.isNone
  let notice := q.claimRequired && !q.reductionApplicationClaim && q.principal>0
  ⟨src,[measured money.isSome (money.getD 0) ++ regionalRow q.paidUsingPre2009Rate "Preserve paid prior rate." ++
    seek (money.isNone && !q.paidUsingPre2009Rate) "Verify rate vintage, claim and computation dates, covered amount and county day convention." ++
    regionalRow true "Treasurer reports pooled rate and calculations to Controller." ++ dueOn q.countyYearEnds.valid (California.Statute.plusDays 90 q.countyYearEnds),
    regionalRow (early && q.mailedOrDelivered.stamp≤19950406) "Preserve earlier refund." ++ regionalRow (early && q.mailedOrDelivered.stamp>19950406) "Use pre-1993 rate.",
    startsOn direct q.paid,parcelTest q.timelyApplication,parcelTest q.baseYearCorrection,parcelTest q.correction4831Or4876,
    startsOn (q.eminentDeed.any Date.valid) (start.getD q.paid),
    startsOn (!direct && q.eminentDeed.isNone && start.any Date.valid) (start.getD q.paid) ++ parcelTest (zeroRefundInterest q),
    parcelTest (DefaultSale.noticeWindow 0 30 q.computationThrough q.mailedOrDelivered),
    regionalRow money.isSome "Auditor allocates interest to proper funds.",parcelTest (q.mailedOrDelivered.stamp>19970101),
    regionalRow notice "Auditor may mail overpayment amount and refund claim availability to last known address."]⟩
def thresholdPool : CountyPoolRefund :=
  ⟨⟨2024,12,10⟩,⟨2024,12,10⟩,25000,⟨2025,12,10⟩,⟨2025,12,10⟩,⟨2025,12,18⟩,
    ⟨2025,6,30⟩,100000000,5000000,1000000,365,none,false,true,false,false,none,true,some ⟨2025,5,1⟩,true,none,none⟩
theorem pool_interest_ten_dollars :
    calculatedCountyInterest thresholdPool = some 1000 ∧
    calculatedCountyInterest {thresholdPool with principal := 24999} = some 0 ∧
    calculatedCountyInterest {thresholdPool with notice2635 := some ⟨2025,3,31⟩} = some 0 := by decide +kernel
end TaxLaw.StateProcedureLaw
