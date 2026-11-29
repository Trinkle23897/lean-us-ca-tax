import TaxLaw.CountyAdvance
namespace TaxLaw.SaleProceeds
open SourceReading Procedure Merchants Lean
-- Part 7.5 sells an intangible right to collections. Neither tax lien nor
-- taxpayer delinquency disappears upon the sale.
def penaltySections := ["2617","2618","2704","2705","2759","2760","2761","2762"]
def minimumReserve (sale outstanding fund : Nat) :=
 if 100*fund≥3*outstanding then 0 else (3*sale+99)/100
theorem mandatory_three (sale outstanding fund : Nat) (h : 100*fund<3*outstanding) :
 100*minimumReserve sale outstanding fund ≥ 3*sale := by
 simp [minimumReserve,show ¬100*fund≥3*outstanding by omega]
 omega
structure Certificate where
 countyAuthorizedProceduresAndPriorRightsChecked : Bool
 declaredDefaultOnSecuredOrSupplemental : Bool
 governmentOwned : Bool
 assignedTaxesAndAssessments : Nat
 inBulk : Bool
 recordedHazardOrEarlierBankruptcyOrCondemnation : Bool
 other4528c : Bool
 lawfulDiscountElection : Bool
 price : Nat
 principalAllOutstanding : Nat
 redemptionFund : Nat
 deriving Repr,ToJson,FromJson
def special (x : Certificate) :=
 (x.assignedTaxesAndAssessments<10000 && !x.inBulk) ||
   x.recordedHazardOrEarlierBankruptcyOrCondemnation
def permissible (x : Certificate) :=
 x.declaredDefaultOnSecuredOrSupplemental && !x.governmentOwned &&
 ((!special x && x.price≥x.assignedTaxesAndAssessments) ||
    ((special x || x.other4528c) && x.lawfulDiscountElection))
theorem no_government_discount (x : Certificate) (h : x.governmentOwned=true) :
 permissible x=false := by simp [permissible,h]
structure Placement where
 discretionary : Bool
 minimumToFund : Option Nat
 taxExtinguishedBySale : Bool
 deriving Repr,ToJson,DecidableEq
def place (x : Certificate) : Except String Placement := do
 if !x.countyAuthorizedProceduresAndPriorRightsChecked then
    throw "Confirm authorization, offer rules and any earlier holder's priority."
 let can := permissible x
 return ⟨can,if can then some (minimumReserve x.price x.principalAllOutstanding x.redemptionFund)
                    else none,false⟩
def holderWindows (eligible receipt : Date) := (months eligible 6,months receipt 1)
def oldestFirst (collected : Nat) (penaltyAndPrincipal : List (Nat × Nat)) :=
 tiers collected (penaltyAndPrincipal.flatMap (fun (p,t) => [p,t]))
inductive CertificateEvent where
 | paidBeforeSale | canceledNotPaid | nonexceptedLienRemovedBeforeFull | deededAgency
 | impairment (holderAsked : Bool)
 | penaltyCanceled (holderWantsCancel : Bool)
 | issued41052 (unpaidAssigned : Nat)
 | noneOfThese
def buyback (x : CertificateEvent) (price taxes interestOnPrice interestOnDifference : Nat)
  : Option (Nat × Bool) :=
 match x with
 | .noneOfThese | .impairment false => none
 | .penaltyCanceled false =>
   if price≥taxes then some (price-taxes+interestOnDifference,false) else none
 | .issued41052 n => some (n,false)
 | _ => some (price+interestOnPrice,true)
def smallOffer (inBulk discount : Bool) : Certificate :=
 ⟨true,true,false,9500,inBulk,false,false,discount,if discount then 9200 else 9500,100000,2999⟩
def certDefinition : Article "CA:4501" :=
  ⟨CivicProperty.institution "Use Chapter 1 terms throughout Part 7.5."⟩
def penaltyAssigned : Article "CA:4502" :=
  ⟨onFacts (fun q : Bool × String =>
    let (assignedAndRelated,sectionNum) := q
    assignedAndRelated && (penaltySections.contains sectionNum || sectionNum=="4103"))⟩
def dateAttached : Article "CA:4503" :=
  ⟨onFacts (fun q : String × Date =>
    let (sectionNum,attaches) := q
    if penaltySections.contains sectionNum || sectionNum=="75.52" then some attaches else none)⟩
def remains : Article "CA:4504" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (defaulted,securedAfter) := q
    defaulted && securedAfter)⟩
def intangible : Article "CA:4505" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (soldByCollector4521,separatedDelinquentParcels,securedOrSupplement) := q
    soldByCollector4521 && separatedDelinquentParcels && securedOrSupplement)⟩
def runoff : Article "CA:4511" :=
  ⟨onFacts (fun q : Bool × Bool × Nat =>
    let (recommendedAndTimelyResolution,discontinued,outstanding) := q
    (recommendedAndTimelyResolution && !discontinued,discontinued && outstanding>0,discontinued && outstanding==0))⟩
def earmark : Article "CA:4512" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (elected,allowedPurpose) := q
    (elected,elected && allowedPurpose))⟩
def owedLimit : Article "CA:4513" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (otherwiseOwed,proposed) := q
    min proposed otherwiseOwed)⟩
def eligible : Article "CA:4521" :=
  ⟨onFacts (fun q : Bool × Bool × Date × Date =>
    let (authorized,securedOrSupplement,dayDefault,offered) := q
    authorized && securedOrSupplement && dayDefault.stamp≤offered.stamp)⟩
def collectionsEntry : Article "CA:4522" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (collected,assigned) := q
    (assigned,collected-assigned,false))⟩
def lossFund : Article "CA:4523" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Bool =>
    let (sale,outstanding,fund,electedTeeter) := q
    (minimumReserve sale outstanding fund,electedTeeter))⟩
def oldest : Article "CA:4524" :=
  ⟨onFacts (fun q : Nat × List (Nat × Nat) =>
    let (money,byAge) := q
    oldestFirst money byAge)⟩
def endCollection : Article "CA:4525" :=
  ⟨onFacts (fun q : Bool × Nat =>
    let (collectorCancels,owes) := q
    if collectorCancels then some owes else none)⟩
def noSitus : Article "CA:4526" :=
  ⟨CivicProperty.institution "No county situs from the specified real property."⟩
def cancelAndReturn : Article "CA:4527" :=
  ⟨onFacts (fun q : CertificateEvent × Nat × Nat × Nat × Nat =>
    let (event,price,taxes,onPrice,onBalance) := q
    buyback event price taxes onPrice onBalance)⟩
def offerCertificate : Article "CA:4528" :=
  ⟨onFacts place⟩
def listCertificate : Article "CA:4529" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (saleDate,property,purchaserOrSuccessor,purchasePrice,paidToHolderAndApplication) := q
    saleDate && property && purchaserOrSuccessor && purchasePrice && paidToHolderAndApplication)⟩
def transfer : Article "CA:4530" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool =>
    let (canceled,paper,endorsed,electronicallyTransferred) := q
    !canceled && (if paper then endorsed else electronicallyTransferred))⟩
def duplicate : Article "CA:4531" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (ownerAffidavitLostOrDestroyed,prescribedFeePaid) := q
    ownerAffidavitLostOrDestroyed && prescribedFeePaid)⟩
end TaxLaw.SaleProceeds
