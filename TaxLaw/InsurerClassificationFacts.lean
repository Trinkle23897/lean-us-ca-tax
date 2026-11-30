import TaxLaw.LifeTax
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)
open Insurers

inductive StatutoryReserve where
  | contingent (tablesAndInterest unaccruedQualifyingClaims requiredByLaw weeklyLifetimeCombined : Bool)
  | assessment (stateDepositUnderLaw exclusivelyForAssessmentClaimsUnderApprovedCharter : Bool)
  | unearnedOrUnpaid (noncancelable guaranteedRenewable : Bool)
  | other (requiredByLaw : Bool)
  deriving Repr, FromJson, ToJson
structure ClassificationItem where
  kind : StatutoryReserve
  opening : Nat
  closing : Nat
  deficiency : Bool := false
  heldAtInterestWithoutPermanentGuarantee : Bool := false
  deriving Repr, FromJson, ToJson

def reserveIsLife : StatutoryReserve → Bool
  | .contingent tables claims law weekly => tables && claims && (law || weekly)
  | .assessment state bylaw => state || bylaw
  | _ => false
def otherwiseRequired : StatutoryReserve → Bool
  | .other required => required
  | .contingent _ _ required _ => required
  | _ => false
def isUnearnedOrUnpaid : StatutoryReserve → Bool
  | .unearnedOrUnpaid .. => true
  | _ => false
def isUncancelled : StatutoryReserve → Bool
  | .unearnedOrUnpaid noncancelable renewable => noncancelable || renewable
  | _ => false
def otherReserve (r : StatutoryReserve) := !reserveIsLife r && otherwiseRequired r
def groupReserveSum (xs : List ClassificationItem) (atEnd : Bool) (f : ClassificationItem → Bool) :=
  ((xs.filter (fun z => !z.deficiency && f z)).map (fun z => if atEnd then z.closing else z.opening)).sum
def meanReserveBook (xs : List ClassificationItem) (loans : Nat) (atEnd : Bool) : ClassificationBook :=
  let sum := groupReserveSum xs atEnd
  ⟨sum (fun z => reserveIsLife z.kind),sum (fun z => isUnearnedOrUnpaid z.kind),
   sum (fun z => isUncancelled z.kind),sum (fun z => otherReserve z.kind),loans,
   sum (fun z => z.heldAtInterestWithoutPermanentGuarantee && reserveIsLife z.kind),
   sum (fun z => z.heldAtInterestWithoutPermanentGuarantee && otherReserve z.kind)⟩
structure InsurerStatus where
  issuanceAndReinsurance : Nat
  totalBusiness : Nat
  qualifyingLifeOrNoncancelableOrRenewable : Bool
  burialDirectManufacturerOrServices : Bool
  reserves : List ClassificationItem
  loansOpening : Nat
  loansClosing : Nat
  disjointAndComplete : Bool
  deriving Repr, FromJson, ToJson
def classifyByReserve (x : InsurerStatus) : Company :=
  ⟨x.issuanceAndReinsurance,x.totalBusiness,x.qualifyingLifeOrNoncancelableOrRenewable,
    x.burialDirectManufacturerOrServices,meanReserveBook x.reserves x.loansOpening false,
    meanReserveBook x.reserves x.loansClosing true,x.disjointAndComplete⟩

def classificationRows (x : InsurerStatus) : List Finding :=
  let q := classifyByReserve x
  let ok := carrierOK q
  let a := q.initialBook
  let b := q.closingBook
  let mean := fun (f : ClassificationBook → Nat) => shareIf ok (f a+f b) 2
  let part := fun (f : StatutoryReserve → Bool) =>
    let sum := fun c => groupReserveSum x.reserves c (fun z => f z.kind)
    shareIf ok (sum false + sum true) 2
  let weekly := fun (z : StatutoryReserve) => match z with | .contingent _ _ _ w => w | _ => false
  let deposit := fun (z : StatutoryReserve) => match z with | .assessment d _ => d | _ => false
  let fund := fun (z : StatutoryReserve) => match z with | .assessment _ f => f | _ => false
  let special := fun z => deposit z || fund z
  [instructionIf (ok && category q == .life) "Life insurance company under Part I." ++
     reviewIf (!ok) "Reconcile business volumes, policy loans and disjoint reserve classifications.",
   mean lifeBucket, mean (·.ofThoseNoncancelableOrGuaranteedRenewable),
   ratioIf ok q.insuranceIssuanceOrReinsuranceBusiness q.totalBusinessSameMeasure ++
     ratioIf ok (numerator a+numerator b) (denominator a+denominator b) ++
     instructionIf (ok && category q == .otherInsurance) "Apply §831.",
   part reserveIsLife,
   part (fun z => match z with | .contingent t _ _ _ => t | _ => false),
   part (fun z => match z with | .contingent _ claims _ _ => claims | _ => false),
   part (fun z => weekly z || special z), part weekly, part special,
   part (fun z => otherwiseRequired z && reserveIsLife z),
   part special,part deposit,part fund,
   mean numerator,mean denominator,mean lifeBucket,mean (·.unearnedAndUnpaidNotInLife),
   mean (fun s => s.otherRequiredReserves - s.noPermanentGuaranteeOther),mean (·.qualifiedLoansOutstanding),
   part (fun z => match z with | .unearnedOrUnpaid _ renewable => renewable | _ => false),
   mean (fun s => s.noPermanentGuaranteeLife + s.noPermanentGuaranteeOther),
   instructionIf (ok && mostlyInsurance q && x.burialDirectManufacturerOrServices) "Tax the burial insurer under §831.",
   shareIf ok ((x.reserves.filter (·.deficiency)).map (fun z => z.opening+z.closing)).sum 2 ++
     instructionIf ok "Exclude deficiency reserves under this section and §842(b)(2)(B)(i)."]

def ordinaryLifeStatus (life : Nat) : InsurerStatus :=
  let base : ClassificationItem := {kind := .contingent true true true false,opening := life,closing := life}
  let unpaid : ClassificationItem := {kind := .unearnedOrUnpaid false true,opening := 10,closing := 30}
  let other : ClassificationItem := {kind := .other true,opening := 45,closing := 55}
  ⟨80,100,true,false,[base,unpaid,other,{base with deficiency := true}],10,10,true⟩

theorem two_separate_majorities :
    category (classifyByReserve (ordinaryLifeStatus 40)) = .otherInsurance ∧
    category (classifyByReserve (ordinaryLifeStatus 41)) = .life ∧
    category (classifyByReserve {ordinaryLifeStatus 41 with issuanceAndReinsurance := 50}) = .outside ∧
    category (classifyByReserve {ordinaryLifeStatus 41 with burialDirectManufacturerOrServices := true}) =
      .otherInsurance := by decide +kernel
theorem deficiency_never_counts (r : ClassificationItem) (xs : List ClassificationItem)
    (yes : r.deficiency) (loans : Nat) (last : Bool) :
    meanReserveBook (r::xs) loans last = meanReserveBook xs loans last := by
  simp [meanReserveBook,groupReserveSum,yes]
end TaxLaw.CorporateEarningsLaw
