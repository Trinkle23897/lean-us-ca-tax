import TaxLaw.ForfeitureClaims
namespace TaxLaw.Stamped
open SourceReading Procedure Merchants Lean
def fineScale (limit count : Nat) := if count < limit then 5000 else 50000
def addedEach (sticks : Nat) := ((sticks+199)/200)*50
theorem portion_is_counted (full remainder : Nat) (h : 0<remainder) (k : remainder≤200) :
 addedEach (200*full+remainder)*2 = 100*(full+1) := by unfold addedEach; omega
def supplemental (specifiedKnowingOffense licensedPreMarkHold conviction : Bool) (qty : Nat) :=
 if specifiedKnowingOffense && !licensedPreMarkHold then
  let a := if conviction then addedEach qty else 0
  some (25000,12,a,a) else none
theorem distributor_exception (s c : Bool) (n : Nat) : supplemental s true c n = none := by
 simp [supplemental]
def report_30471 : Article "CA:30471" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (requiredDataFailureRefusalInspectionOrFalseReport,count) := q
    if requiredDataFailureRefusalInspectionOrFalseReport then some (1000*count) else none)⟩
def fraudulent_30472 : Article "CA:30472" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (obligor,falseOrFraudulent,intent) := q
    if obligor && falseOrFraudulent && intent then some (300,5000,12) else none)⟩
def defraud_30473 : Article "CA:30473" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (listedFraudulentActs,evasionPurpose) := q
    if listedFraudulentActs && evasionPurpose then some (1000,25000,[24,36,48]) else none)⟩
def falseMark_30473_5 : Article "CA:30473.5" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (coveredAction,falseFraudulentOrPreviouslyPaidAndAffixed,quantity) := q
    if coveredAction && falseFraudulentOrPreviouslyPaidAndAffixed && quantity>0 then some (fineScale 2000 quantity,12,true) else none)⟩
def unmarked_30474 : Article "CA:30474" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Nat =>
    let (coveredConduct,licensedPreStamp,convicted,qty) := q
    supplemental coveredConduct licensedPreStamp convicted qty)⟩
def counterfeit_30474_1 : Article "CA:30474.1" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (saleOrPossessionForSale,coveredActorCounterfeitSticks,quantity) := q
    if saleOrPossessionForSale && coveredActorCounterfeitSticks then some (fineScale 400 quantity,12,true,true) else none)⟩
def appropriation_30474_5 : Article "CA:30474.5" :=
  ⟨onFacts (fun allRemaining2006MoneysAppropriatedOn : Option Date => allRemaining2006MoneysAppropriatedOn.map (fun d => later (California.Date.mk 2006 12 1) (some d)))⟩
def transport_30475 : Article "CA:30475" :=
  ⟨onFacts (fun q : Bool × Bool × Nat × Nat =>
    let (requiredDocumentOrPermitFailure,intent,count,otherCents) := q
    let aggravated := intent && (count≥40000 || otherCents≥500000)
    if requiredDocumentOrPermitFailure then some ((if aggravated then 25000 else 1000),12,aggravated) else none)⟩
def machine_30476 : Article "CA:30476" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (controlOrAccess,knowingOrWillful,unmarkedForSale) := q
    if controlOrAccess && knowingOrWillful && unmarkedForSale then some (1000,12) else none)⟩
def general_30477 : Article "CA:30477" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (violates,otherwiseProvided) := q
    violates && !otherwiseProvided)⟩
def purchases_30478 : Article "CA:30478" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (retailer6015,knowinglyResale,licensedDistributorOrWholesaler) := q
    retailer6015 && knowinglyResale && !licensedDistributorOrWholesaler)⟩
def revokeSalesPermits_30479 : Article "CA:30479" :=
  ⟨onFacts (fun q : Bool × Bool × Date =>
    let (retailer,priorUnderPartWithinTen,currentConviction) := q
    if retailer && priorUnderPartWithinTen then some (months currentConviction 12) else none)⟩
def enhanced_30480 : Article "CA:30480" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (requiredApproval,requisiteIntent,rollingTaxLiabilityDollars) := q
    if requiredApproval && FuelSale.felony requisiteIntent rollingTaxLiabilityDollars then some FuelSale.felonySanctions else none)⟩
def limitation_30481 : Article "CA:30481" :=
  ⟨onFacts (fun offense : Date => months offense 72)⟩
def costs_30482 : Article "CA:30482" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (convicted,courtOrders,investigationAndProsecution) := q
    if convicted && courtOrders then investigationAndProsecution else 0)⟩
def restitution_30483 : Article "CA:30483" :=
  ⟨FuelSale.debtAuthority "board" 5⟩
end TaxLaw.Stamped
