import TaxLaw.LienCalendar
namespace TaxLaw.LevyAuthority
open SourceReading Procedure Merchants Lean
inductive Reason where
 | limitedPossessory | transitNoLand | separateImprovements | noFaultPlan
 | unsecured (noReal delinquent previousUnpaidDelinquentSame : Bool)
 | listedUnsecuredEntry | transferred | none
 deriving DecidableEq,ToJson,FromJson,Repr
def recordable : Reason → Bool
 | .none => false
 | .unsecured noR late before => noR && (late || before)
 | _ => true
def released (paidIncludingFees canceled recorded : Bool) :=
 recorded && (paidIncludingFees || canceled)
def expires (d : Secured.Moment) : Secured.Moment := ⟨months d.day 120,d.minute⟩
def onward (d : Secured.Moment) (list : List Secured.Moment) : Option Secured.Moment :=
 match list with
 | [] => some (expires d)
 | x::xs => if d.value < x.value ∧ x.value < (expires d).value then onward x xs else none
theorem new_filing_too_late (d x : Secured.Moment) (xs : List Secured.Moment)
 (h : (expires d).value ≤ x.value) : onward d (x::xs)=none := by
 simp [onward,Nat.not_lt.mpr h]
theorem record_to_release (a b : Bool) : released a b false = false := by simp [released]
def protectedBuyer (unsecured purchaserForValue encumbrancer knowledge : Bool) :=
 unsecured && (purchaserForValue || encumbrancer) && !knowledge
structure Certificate where
 reason : Reason
 localLimit : Nat
 principal : Nat
 interestPenalty : Nat
 recorded : Secured.Moment
 extensions : List Secured.Moment
 asOf : Secured.Moment
 properRecordAndSameCountyPropertyCovered : Bool
 unsecuredProperty : Bool
 purchaserForValue : Bool
 encumbrancer : Bool
 knewAtAcquisition : Bool
 discharged : Bool
 otherLienAttachedEarlier : Bool
 deriving ToJson,FromJson,Repr
structure Status where
 amountWhenCovered : Nat
 expirationUnlessDischarged : Secured.Moment
 activeAgainstSubject : Bool
 protectedAcquirer : Bool
 cannotPreferOverPrior : Bool
 deriving ToJson,Repr,DecidableEq
def statusNow (c : Certificate) (last : Secured.Moment) : Status :=
 let buyer := protectedBuyer c.unsecuredProperty c.purchaserForValue c.encumbrancer c.knewAtAcquisition
 let live := !buyer && !c.discharged && c.asOf.value<last.value
 ⟨c.principal+c.interestPenalty,last,live,buyer,c.otherLienAttachedEarlier⟩
def certificateOn (c : Certificate) : Except String Status := do
 if !(recordable c.reason) || !c.properRecordAndSameCountyPropertyCovered ||
    c.localLimit>20000 || c.principal=0 || below c.localLimit c.principal ||
    !(c.asOf::c.recorded::c.extensions).all
      (fun d => d.day.valid && d.minute<1440 && d.value≤c.asOf.value) then
   throw "Confirm filing, tax eligibility, asset scope at each extension, dates and other discharge rules."
 let some t := onward c.recorded c.extensions |
   throw "A renewal is out of order or too late. Review any new, separate lien."
 return statusNow c t
theorem no_effect_on_protected (c : Certificate) (d : Secured.Moment)
 (h : (statusNow c d).protectedAcquirer=true) : (statusNow c d).activeAgainstSubject=false := by
 simp only [statusNow] at *
 simp [h]
def certificateEligible : Article "CA:2191.3" :=
  ⟨onFacts (fun q : Reason × Bool × Date =>
    let (why,lateUnsecured,filed) := q
    (recordable why, if recordable why && lateUnsecured then some (California.Statute.plusDays 30 filed) else none))⟩
def extensions : Article "CA:2191.4" :=
  ⟨onFacts certificateOn⟩
def noPreference : Article "CA:2191.5" :=
  ⟨onFacts (fun earlierLien : Bool => earlierLien)⟩
def releaseRecorded : Article "CA:2191.6" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (paidAll,canceled,releasedAll) := q
    (released paidAll canceled releasedAll, canceled))⟩
def onPersonal (owned here entered interveningValueBuyer anyControl : Bool) :=
 owned && here && entered && !(interveningValueBuyer && !anyControl)
theorem buyer_protected (o h r : Bool) : onPersonal o h r true false = false := by simp [onPersonal]
structure Route where
 securedRoll : Bool
 lienOnLand : Bool
 unsecuredAuthorized : Bool
 transferCostsToo : Bool
 deriving ToJson,Repr,DecidableEq
def lienRoute (onLand unpaidAtDelinquency unpaidAtDefault : Bool) : Route :=
 let transferNow := !onLand && unpaidAtDefault
 ⟨!transferNow,onLand,!onLand && unpaidAtDelinquency,transferNow⟩
theorem secure_without_lien : lienRoute false true false=⟨true,false,true,false⟩ := rfl
def sameLand : Article "CA:2188" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (taxable,sameAssessee) := q
    taxable && sameAssessee)⟩
def otherOwner : Article "CA:2188.1" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (different,otherParcelOwned,mark) := q
    (different && otherParcelOwned && mark, different))⟩
def separateTitle : Article "CA:2188.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (different,timelyOwnerWriting,eitherTransferred,revoked) := q
    different && timelyOwnerWriting && !eitherTransferred && !revoked)⟩
def personalOnLand : Article "CA:2189" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool × Bool × Nat × List Date =>
    let (owner,here,entered,valueBuyer,anyControl,wrongOwner,year,closed) := q
    (onPersonal owner here entered valueBuyer anyControl, if wrongOwner then (Returns.following ⟨year,12,10⟩ closed).map (fun d => Secured.Moment.mk d 1020) else none))⟩
def stateBilled : Article "CA:2189.1" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (late,outstandingAfterJune) := q
    (late, outstandingAfterJune))⟩
def offSite : Article "CA:2189.3" :=
  ⟨onFacts (fun q : Nat × Bool × Bool × Bool × Bool =>
    let (year,sameOwnerCounty,away,approvedSufficient,issuedAndRecordedByLien) := q
    year≥1959 && sameOwnerCounty && away && approvedSufficient && issuedAndRecordedByLien)⟩
def productionLease : Article "CA:2189.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (belongs,appurtenant,sufficient,delinquent,defaultUnpaid) := q
    (belongs && appurtenant && sufficient, delinquent, defaultUnpaid))⟩
def differentWater : Article "CA:2189.6" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (late,stillUnpaid) := q
    lienRoute false late stillUnpaid)⟩
def floating : Article "CA:2189.7" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (onLand,late,unpaid) := q
    (lienRoute onLand late unpaid, 2))⟩
def clearance : Article "CA:2189.8" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (applied,noneLikely,paid,arranged) := q
    (applied, applied && (noneLikely || paid || arranged)))⟩
def possessionExemptLand : Article "CA:2190" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (late,unpaid) := q
    lienRoute false late unpaid)⟩
def veteransBoard : Article "CA:2190.1" :=
  ⟨onFacts (fun q : Bool × Nat × Nat × Nat =>
    let (delinquent,tax,penalties,costs) := q
    if delinquent then tax+penalties+costs else 0)⟩
def interestItself : Article "CA:2190.2" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (possessory,separateImprovement,exempt,mark) := q
    (possessory || separateImprovement) && (exempt || mark))⟩
end TaxLaw.LevyAuthority
