import TaxLaw.InformalRefund
namespace TaxLaw.ReleaseRefund
open SourceReading Procedure Merchants Lean
def denial : Article "CA:19323" :=
  ⟨direct (fun disallowed : Bool => disallowed) (fun _ => "Notify and explain disallowance.")⟩
structure Review where
  deniedNoticeMailed : Date
  writtenAppeal : Option Date
  determination : Option Date
  rehearingRequest : Option Date
  rehearingOpinion : Option Date
  deriving Repr,ToJson,FromJson
def submitted (fromDay : Date) (n : Nat) (d : Date) :=
  fromDay.stamp≤d.stamp && d.stamp≤(days n fromDay).stamp
def appealRight (x : Review) := x.writtenAppeal.any (submitted x.deniedNoticeMailed 90)
def finality (d : Date) (x : Review) :=
  (if x.rehearingRequest.any (submitted d 30) then x.rehearingOpinion else some d).map (days 30)
def lastReview (x : Review) :=
  if appealRight x then x.determination.bind (finality · x)
  else some (days 90 x.deniedNoticeMailed)
def lastInterestSuit (x : Review) :=
  if appealRight x then (lastReview x).map (days 90) else some (days 90 x.deniedNoticeMailed)
theorem pending_hearing (x : Review) (d : Date) (a : appealRight x)
    (v : x.determination=some d) (e : x.rehearingRequest.any (submitted d 30)) (p : x.rehearingOpinion=none) :
    lastInterestSuit x = none := by simp [lastInterestSuit,lastReview,finality,a,v,e,p]
structure Reopening where
  receivedEvidence : Date
  lastSuitDay : Date
  unjustDenialEstablishedToAgency : Bool
  establishedExcess : Nat
  outstandingPartTax : Nat
def compelled (x : Reopening) :=
  if x.unjustDenialEstablishedToAgency && x.receivedEvidence.stamp≤x.lastSuitDay.stamp then
    some (min x.establishedExcess x.outstandingPartTax,x.establishedExcess-x.outstandingPartTax) else none
def allowedInReview : Article "CA:19324" :=
  ⟨onFacts (fun x : Review × Option Reopening =>
    (lastReview x.1,x.2.bind compelled))⟩
def historicPaper : Article "CA:19332" :=
  ⟨direct (fun statutoryBoardPaperVersionGoverns : Bool => statutoryBoardPaperVersionGoverns)
      (fun _ => "Two appeal and support copies mailed to Board. Forward one set to FTB.")⟩
def reasons : Article "CA:19333" :=
  ⟨direct (fun appealLies : Bool => appealLies) (fun _ => "Hear, determine, notify claimant and FTB with reasons.")⟩
def rehearing : Article "CA:19334" := ⟨direct appealRight lastReview⟩
def paymentConversion : Article "CA:19335" :=
  ⟨direct (fun x : Bool × Bool => x.1)
    (fun (_taxPaidWithOrAfterFilingBeforeAgencyActs,appeal) =>
     if appeal then "Appeal of denied refund claim" else "Refund claim")⟩
def interestDenied : Article "CA:19342" :=
  ⟨direct (fun denied : Bool => denied) (fun _ => "Notify taxpayer.")⟩
def interestAppeal : Article "CA:19343" := ⟨onFacts appealRight⟩
def interestPapers : Article "CA:19344" := ⟨historicPaper.rule⟩
def interestHearing : Article "CA:19345" := ⟨reasons.rule⟩
def interestFinal : Article "CA:19346" := ⟨rehearing.rule⟩
def interestAction : Article "CA:19347" := ⟨onFacts lastInterestSuit⟩
def interestSilence : Article "CA:19348" :=
  ⟨onFacts (fun q : Date × Date × Bool =>
    let (interestClaim,today,sameGroundsNoNotice) := q
    sameGroundsNoNotice && (months interestClaim 6).stamp<today.stamp)⟩
structure Comparison where
  sameProceedings : Review
  unextendedReturnDue : Date
  fullPayment : Date
  ordinaryNoCalendarAdjustments : Bool
  deriving Repr,ToJson,FromJson
structure Challenge where
  timelyWrittenAppeal : Bool
  finalAtEndOf : Option Date
  nominalInterestSuitThrough : Option Date
  nominalPrincipalSuitThrough : Option Date
  deriving DecidableEq,Repr,ToJson
def compareLiability (q : Comparison) : Except String Challenge := do
  let x := q.sameProceedings
  let ds := [q.fullPayment,x.deniedNoticeMailed] ++ x.writtenAppeal.toList ++
    x.determination.toList ++ x.rehearingRequest.toList ++ x.rehearingOpinion.toList
  if !q.ordinaryNoCalendarAdjustments || q.unextendedReturnDue != Remedy.date25 ||
     !ds.all (·.valid) || !(ds.zip ds.tail).all (fun pair => pair.1.stamp≤pair.2.stamp) ||
     (x.determination.isSome && !appealRight x) || (x.determination.isNone && x.rehearingRequest.isSome) ||
     (x.rehearingOpinion.isSome && !x.determination.any (fun d => x.rehearingRequest.any (submitted d 30))) then
    throw "Need valid payment and ordinary proceedings on the same dates for principal and interest."
  let i := lastInterestSuit x
  let p := i.map (fun d => Remedy.laterDate (Remedy.laterDate (months q.unextendedReturnDue 48)
                 (months q.fullPayment 12)) d)
  return ⟨appealRight x,lastReview x,i,p⟩
def disputed (appeal repeatPetition pending : Bool) : Comparison :=
  let d : Date := ⟨2027,4,1⟩
  let f : Date := ⟨2027,9,15⟩
  ⟨⟨d,if appeal then some (days 90 d) else none,if appeal then some f else none,
    if repeatPetition then some (days 30 f) else none,
    if repeatPetition && !pending then some ⟨2028,3,1⟩ else none⟩,Remedy.date25,Remedy.date25,true⟩
end TaxLaw.ReleaseRefund
