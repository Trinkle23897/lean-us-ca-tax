import TaxLaw.FundAllocation
namespace TaxLaw.Checkoff
open SourceReading Procedure Merchants Lean
/-- Money in cents. Each input amount aggregates all qualifying funds
    from a distinct individual, after period and documentation review. -/
def credited (cents : List Nat) := (cents.map (min 25000 ·)).sum
theorem person_bound (cs : List Nat) : credited cs ≤ 25000*cs.length := by
  induction cs with
  | nil => simp [credited]
  | cons n ns ih =>
    simp only [credited,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add] at *
    omega
theorem twenty_not_enough (cs : List Nat) (h : cs.length ≤ 20) :
    ¬ credited cs > 500000 := by have t := person_bound cs; omega
structure States where
  distinctStates : Nat
  sameTotalsByUniqueIndividualCents : List Nat
  deriving Repr, ToJson, FromJson
def support (s : States) :=
  if credited s.sameTotalsByUniqueIndividualCents > 500000 then s.distinctStates else 0
def amount (s : States) := credited s.sameTotalsByUniqueIndividualCents*s.distinctStates
structure Primary where
  groups : List States
  agreedInWritingAndCertifiedUnder9033aAndb : Bool
  otherTermination : Bool
  suspendedAfterTwoLowVotePrimaries : Bool
  qualifiesForReinstatement : Bool
  applicableNationalExpenseLimitDollars : Nat
  personalFamilyFundsSpentDollars : Nat
  illustrativeThresholdTestAllSubjectsDistinctCertificationsAndAmountsConfirmed : Bool
  deriving Repr,ToJson,FromJson
def enough (q : Primary) : Bool := (q.groups.map support).sum≥20
def qualifies (q : Primary) :=
 q.agreedInWritingAndCertifiedUnder9033aAndb && enough q && !q.otherTermination &&
   (!q.suspendedAfterTwoLowVotePrimaries || q.qualifiesForReinstatement)
def entitlementCents (q : Primary) :=
 min (q.groups.map amount).sum (50*q.applicableNationalExpenseLimitDollars)
theorem half_limit (q : Primary) : 2 * entitlementCents q ≤ 100*q.applicableNationalExpenseLimitDollars := by
  unfold entitlementCents; omega
def nominationEnd (convention : Bool) (selected lastMajorEnd : Date) :=
 if convention || selected.stamp≤lastMajorEnd.stamp then selected else lastMajorEnd
def expenseBar (personal spent authorized : Nat) (knowingly : Bool) :=
  knowingly && (personal > 50000 || spent > authorized)
def shortName (n : String) := onFacts (fun _ : Unit => n)
def tenDays := direct (fun eligibilityMetOn : Date => eligibilityMetOn.valid)
  (fun start => ("Certify to Secretary by",Examination.add 10 start))
def review30 := direct (fun actionOn : Date => actionOn.valid)
  (fun d => (Examination.add 30 d,"DC Circuit"))
def excessRule := direct (fun q : Nat × Nat × Date × Date => q.1>q.2.1 &&
     q.2.2.2.stamp ≤ (months q.2.2.1 36).stamp)
  (fun (received,entitled,_periodEndOrElection,_auditFindingNotified) => received-entitled)
def recovery := direct (fun payableOnAudit : Nat => payableOnAudit>0)
   (fun x => ("Commission may seek district court recovery for Secretary",x))
def primaryName : Article "US:9031" :=
  ⟨shortName "Presidential Primary Matching Payment Account Act"⟩
def paymentPeriod : Article "US:9032" :=
  ⟨onFacts (fun q : Nat × Bool × Date × Date =>
   let (electionYear,byConvention,partyNominates,lastMajorConventionDay) := q
   ((⟨electionYear,1,1⟩ : Date),nominationEnd byConvention partyNominates lastMajorConventionDay))⟩
def supportGate : Article "US:9033" :=
  ⟨onFacts qualifies⟩
def primaryFunds : Article "US:9034" :=
  ⟨direct qualifies entitlementCents⟩
def expenseLimits : Article "US:9035" :=
  ⟨onFacts (fun x : Nat × Nat × Nat × Bool => expenseBar x.1 x.2.1 x.2.2.1 x.2.2.2)⟩
def certifiesPrimary : Article "US:9036" :=
  ⟨tenDays⟩
def priority : Article "US:9037" :=
  ⟨onFacts (fun p : Nat × Nat × Nat =>
    let (fund,available9006c,available9008i2) := p
    fund-available9006c-available9008i2)⟩
def matchingRefund : Article "US:9038" :=
  ⟨excessRule⟩
def matchingReport : Article "US:9039" :=
  ⟨shortName "Report to both houses as soon as practicable after matching payment period."⟩
def matchingRecovery : Article "US:9040" :=
  ⟨recovery⟩
def actionAppeal : Article "US:9041" :=
  ⟨review30⟩
def matchingPenalty : Article "US:9042" :=
  ⟨direct (fun offense9035OrKnowingCommitteeConsent : Bool => offense9035OrKnowingCommitteeConsent)
  (fun _ => Proceedings.stated 25000 60)⟩
structure Matching where
  qualifyingStates : Nat
  threshold : Bool
  personalLimitExceeded : Bool
  projectedCentsIfActive : Option Nat
  deriving Repr,DecidableEq,ToJson
def matchPrimary (q : Primary) : Except String Matching := do
  if !q.illustrativeThresholdTestAllSubjectsDistinctCertificationsAndAmountsConfirmed ||
    (q.groups.map States.distinctStates).sum>51 || q.groups.any (fun s => s.distinctStates==0) then
    throw "Illustrative threshold only. Verify election period, matching amounts, distinct residents and limits."
  let over := expenseBar q.personalFamilyFundsSpentDollars 0 0 true
  return ⟨(q.groups.map support).sum,enough q,over,
    if qualifies q && !over then some (entitlementCents q) else none⟩
def donors (states extra : Nat) : Primary :=
   let people := List.replicate 20 30000 ++ (if extra==0 then [] else [extra])
   ⟨[⟨states,people⟩],true,false,false,false,60000000,38000,true⟩
end TaxLaw.Checkoff
