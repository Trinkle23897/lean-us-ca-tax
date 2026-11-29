import TaxLaw.BoardEscape
namespace TaxLaw.CountyEqualization
open SourceReading Procedure Merchants Lean
-- BOE LTA 2025/020. Both lists are kept to avoid inferring a
-- December deadline when the county or tax year is unknown.
def september : List String := ["Alameda","Alpine","Inyo","Kings","Mono","Placer","San Francisco","San Luis Obispo","Santa Clara","Sierra","Ventura"]
def december : List String := ["Amador","Butte","Calaveras","Colusa","Contra Costa","Del Norte","El Dorado","Fresno","Glenn","Humboldt","Imperial","Kern","Lake","Lassen","Los Angeles","Madera","Marin","Mariposa","Mendocino","Merced","Modoc","Monterey","Napa","Nevada","Orange","Plumas","Riverside","Sacramento","San Benito","San Bernardino","San Diego","San Joaquin","San Mateo","Santa Barbara","Santa Cruz","Shasta","Siskiyou","Solano","Sonoma","Stanislaus","Sutter","Tehama","Trinity","Tulare","Tuolumne","Yolo","Yuba"]
def ordinary (name : String) : Option Date :=
 if september.contains name then some ⟨2025,9,15⟩ else
 if december.contains name then Returns.following ⟨2025,11,30⟩ [] else none
theorem no_unlisted_deadline (county : String) (hs : !september.contains county)
 (hd : !december.contains county) : ordinary county=none := by
 simp only [Bool.not_eq_true'] at hs hd
 unfold ordinary; rw [hs,hd]; rfl
inductive Route where
 | annual
 | outside (adoptedBillRule : Bool)
 | audit469NotPreviouslyEqualized
 deriving Repr,ToJson,FromJson,DecidableEq
structure Post where
 printed : Date
 postmark : Option Date
 deriving Repr,ToJson,FromJson
def posted (p : Post) : Date :=
 let q := p.postmark.getD p.printed
 if q.stamp>p.printed.stamp then q else p.printed
structure Application where
 county : String
 route : Route
 assessmentNotice : Option Post
 legallyEffectiveNoticeOrAuditReceipt : Option Date
 receivedAssessment : Option Date
 taxBill : Option Post
 ordinaryBillMailDate : Option Date
 lateAffidavitAndQualifyingNotice : Bool
 holidays : List Date
 filed : Date
 authorizedVerifiedFormFactsAndOpinion : Bool
 factsConfirmedNoOtherDeadline : Bool
 seeksRefund5097 : Bool
 deriving Repr,ToJson,FromJson
structure Timeliness where
 principalDeadline : Date
 lateDeadline : Option Date
 throughInitial : Bool
 throughAffidavit : Bool
 eligibleThroughReportedPath : Bool
 refundClaim : Bool
 deriving Repr,ToJson,DecidableEq
def sixty (daysOff : List Date) (event : Date) :=
 Returns.following (California.Statute.plusDays 60 event) daysOff
def earlier (d e : Option Date) :=
 match d,e with
 | some x,some y => some (if x.stamp≤y.stamp then x else y)
 | _, _ => d.orElse (fun _ => e)
def lateNotice (q : Application) (due : Date) :=
 q.lateAffidavitAndQualifyingNotice && !q.receivedAssessment.any (fun d => civilDay d+15 ≤ civilDay due)
def within (filed a b : Date) := a.stamp≤filed.stamp && filed.stamp≤b.stamp
def windows (q : Application) (openOn due : Date) (lateEvent : Option Date) : Option Timeliness := do
 let ordinaryOK := within q.filed openOn due
 let mut finalLate := none
 let mut lateOK := false
 if let some d := lateEvent then
   let stop ← sixty q.holidays d
   finalLate := some stop
   lateOK := within q.filed d stop
 let ok := q.authorizedVerifiedFormFactsAndOpinion && (ordinaryOK || lateOK)
 return ⟨due,finalLate,ordinaryOK,lateOK,ok,ok && q.seeksRefund5097⟩
def period (q : Application) : Option Timeliness := do
 let main ← ordinary q.county
 guard q.factsConfirmedNoOtherDeadline
 guard (q.filed.valid && q.holidays.all (·.valid) && q.receivedAssessment.all (·.valid) &&
 (q.assessmentNotice.toList ++ q.taxBill.toList).all (fun p => p.printed.valid && p.postmark.all (·.valid)) &&
 q.ordinaryBillMailDate.all (·.valid) && q.legallyEffectiveNoticeOrAuditReceipt.all (·.valid))
 match q.route with
 | .annual =>
   let slow := lateNotice q main
   let early := earlier q.receivedAssessment q.ordinaryBillMailDate
   guard (!slow || early.isSome)
   windows q ⟨2025,7,2⟩ main (if slow then early else none)
 | .outside election =>
   let effective ← q.legallyEffectiveNoticeOrAuditReceipt
   let byBill := election || q.county=="Los Angeles"
   let letter ← if byBill then q.taxBill else q.assessmentNotice
   let due ← sixty q.holidays (posted letter)
   let backup := !byBill && lateNotice q due
   guard (!backup || q.taxBill.isSome)
   windows q effective due (if backup then q.taxBill.map posted else none)
 | .audit469NotPreviouslyEqualized =>
   let effective ← q.legallyEffectiveNoticeOrAuditReceipt
   let due ← sixty q.holidays effective
   windows q effective due none
def filing (q : Application) : Except String Timeliness :=
 match period q with
 | none => .error "需确认县、送达、邮戳、声明、申请日及全部适用时限"
 | some r => .ok r
def countyCase (county : String) (receipt : Nat) : Application :=
 ⟨county,.annual,some ⟨⟨2025,8,20⟩,none⟩,some ⟨2025,8,20⟩,some ⟨2025,8,receipt⟩,
  some ⟨⟨2025,10,3⟩,none⟩,some ⟨2025,10,3⟩,true,[],⟨2025,10,15⟩,true,true,true⟩
def lastFortnight : Application :=
 {countyCase "San Francisco" 31 with receivedAssessment:=some ⟨2025,9,1⟩}
def supplement (county : String) :=
 {countyCase county 31 with route:=.outside false, filed:=⟨2025,10,21⟩}
def ordinaryOrLate : Article "CA:1603" :=
  ⟨direct (fun q : Application => q.route==.annual) period⟩
def duplicate : Article "CA:1603.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (priorSamePrincipal,sameYear,sameProperty,sameRelief,amendment) := q
    priorSamePrincipal && sameYear && sameProperty && sameRelief && !amendment)⟩
def outOfPeriod : Article "CA:1605" :=
  ⟨direct (fun q : Application => q.route != .annual) period⟩
end TaxLaw.CountyEqualization
