import TaxLaw.CollectionClock
namespace TaxLaw.Remedy
open SourceReading Procedure Merchants Lean
structure WrongRefund where
  claimTimely : Bool
  paidBeyondClaimPeriod : Bool
  claimDenied : Bool
  issuedBeyondSuitPeriod : Bool
  timelySuit : Bool
  creditAgainst6401aTimeBar : Bool
  independentlyErroneous : Bool
  fraudOrMaterialMisrepresentationCaused : Bool
  paid : Date
  deriving Repr,ToJson,FromJson
def wrong (s : WrongRefund) :=
 (!s.claimTimely && s.paidBeyondClaimPeriod) ||
    (s.claimTimely && s.claimDenied && s.issuedBeyondSuitPeriod && !s.timelySuit)
def noCredit (s : WrongRefund) := wrong s || s.creditAgainst6401aTimeBar
def recover (s : WrongRefund) := wrong s || s.independentlyErroneous
def suitBy (s : WrongRefund) := months s.paid (if s.fraudOrMaterialMisrepresentationCaused then 60 else 24)
def voidUsed : Article "US:6514" := ⟨onFacts (fun s => (wrong s,noCredit s))⟩
def collectImproper : Article "US:7405" :=
   ⟨direct recover (fun s => ("United States may sue under §6532(b)",suitBy s))⟩
def refundedInterest : Article "US:6602" :=
   ⟨direct recover (fun s => (s.paid,"Section 6621 underpayment rate from payment of refund. Review separate abatement."))⟩
def employmentError : Article "US:6521" :=
  ⟨direct (fun q : Bool × Bool × Nat × Nat => q.1 && !q.2.1)
    (fun (_oneSideOnlyCh2And3101Corrected,_blockedByCompromise,authorized,barredOpposite) =>
        authorized-barredOpposite)⟩
def references (refs : List String) := direct (fun clauseNumber : Nat => 0 < clauseNumber && clauseNumber ≤ refs.length)
  (fun i => refs[i-1]?)
def specialAssessment : Article "US:6504" :=
 ⟨references ["905(c)","63(e)(3)","1033(a)(2)(C) and (D)","2204","7507","7508","Chapter 71","6206","6601(g)","6696(d)(1)"]⟩
def refundExceptions : Article "US:6515" := ⟨references ["547","6411","7508","6532(a)","860"]⟩
def suitExceptions : Article "US:6533" := ⟨references ["28 USC 2462","7508","18 USC 3287"]⟩
def offenses : Article "US:6531" :=
  ⟨onFacts (fun q : Date × Bool × Nat × Option Date =>
      let (offenseAfter6513,listed1To8,alreadyCountedSuspensionDays,complaintBeforeCommissioner) := q
      let d := California.Statute.plusDays alreadyCountedSuspensionDays (months offenseAfter6513 (if listed1To8 then 72 else 36))
      match complaintBeforeCommissioner with
      | none => d
      | some t => if t.stamp ≤ d.stamp then laterDate d (months t 9) else d)⟩
theorem independent_error (q : WrongRefund) (e : q.independentlyErroneous) : recover q := by simp [recover,e]
end TaxLaw.Remedy
