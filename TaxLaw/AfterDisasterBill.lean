import TaxLaw.QualifiedDisasterDamage
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

def reassessmentComplete (x : DisasterInstallment) :=
  match x.decision with | .approved _ => true | _ => false
def assessorDeniedRelief (x : DisasterInstallment) :=
  match x.decision with | .denied .. => true | _ => false
def regularDecisionUsable (x : DisasterInstallment) :=
  let ok := fun (d : Date) => d.valid && x.disaster.firstOccurrence.stamp ≤ d.stamp
  match x.decision with
  | .pending => true
  | .approved sent => ok sent
  | .denied printed postmarked => ok printed && ok postmarked
def deferredBillDue (historical : Bool) (x : DisasterInstallment) : Option Date := do
  guard (regularDisasterDeferral historical x && regularDecisionUsable x)
  let sent ← Parcel.dateFrom x.decision
  if historical then
    guard (reassessmentComplete x)
    let got ← x.correctedBillReceived
    guard (got.valid && sent.stamp ≤ got.stamp)
    return plusDays 30 got
  return Parcel.later (nextDisasterInstallment false x) (plusDays 30 sent)
def billUnpaidAfter (x : DisasterInstallment) (day : Date) :=
  x.unpaidAsOf.any (fun q => q.valid && day.stamp < q.stamp)
def unpaidBadFaithDeferral (historical : Bool) (x : DisasterInstallment) :=
  regularDisasterDeferral historical x && reassessmentComplete x && regularDecisionUsable x &&
    x.lackOfGoodFaithFoundAfterReassessment && billUnpaidAfter x (nextDisasterInstallment historical x)
def outcomeBillRow (historical approved : Bool) (x : DisasterInstallment) : List (Norm Effect) :=
  let covered := regularDisasterDeferral historical x &&
    if approved then reassessmentComplete x else assessorDeniedRelief x
  let due := deferredBillDue historical x
  [clause (covered && due.isSome) False (.deadline (due.getD (nextDisasterInstallment historical x))),
   clause (covered && due.any (billUnpaidAfter x)) False
     (.instruction "Delinquency and penalties apply subject to section 2610.5 and any date adjustments."),
   clause (covered && due.isNone) False (.review "Check the corrected bill or denial and the statutory trigger dates.")]
def disasterDeferralRows (src : String) (historical : Bool) (x : DisasterInstallment) : Plan Effect :=
  let eligible := regularDisasterDeferral historical x
  let deferred := directRow eligible "Defer payment without penalty or interest pending disposition of reassessment under section 170."
  let badFaith := directRow (unpaidBadFaithDeferral historical x)
    "Assess the delinquency penalty on nonpayment where lack of good faith is found after reassessment."
  let impound := directRow x.paidByImpound "Exclude taxes paid through an impound account from this regular-roll deferral."
  if historical then
    ⟨src,[deferred ++ outcomeBillRow true true x ++
       [clause (eligible && assessorDeniedRelief x) False (.review "Verify the treatment of the 1989 denial.")],
       badFaith,impound]⟩
  else
    ⟨src,[directRow eligible "Grant regular secured-roll deferral of the next current-year installment.",
       deferred,outcomeBillRow false true x,outcomeBillRow false false x,badFaith,impound]⟩
def aftershockClaim : DisasterInstallment :=
  ⟨octoberAftershock,damagedInAftershock,true,true,false,false,
    some ⟨1989,12,10⟩,false,some ⟨1989,12,10⟩,.approved ⟨1990,1,1⟩,some ⟨1990,1,8⟩,false,none⟩
def wildfireClaim : DisasterInstallment :=
  ⟨declaredExample "Los Angeles" ⟨2025,1,7⟩,damagedHome "Los Angeles" ⟨2025,1,7⟩,true,true,false,false,
    some ⟨2025,2,10⟩,false,some ⟨2025,2,10⟩,.approved ⟨2025,3,1⟩,some ⟨2025,3,7⟩,false,none⟩
theorem reassessed_bill_and_rejected_claim :
    deferredBillDue true aftershockClaim = some ⟨1990,2,7⟩ ∧
    deferredBillDue false wildfireClaim = some ⟨2025,4,10⟩ ∧
    deferredBillDue false {wildfireClaim with decision := .denied ⟨2025,4,1⟩ ⟨2025,4,5⟩} =
      some ⟨2025,5,5⟩ ∧
    deferredBillDue false {wildfireClaim with paidByImpound := true} = none := by decide +kernel
end TaxLaw.StateProcedureLaw
