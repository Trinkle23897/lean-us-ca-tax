import TaxLaw.NonprofitProducts

namespace TaxLaw.Products
open SourceReading Lean California

structure Paper where
  isNewspaper : Bool
  annualIssues : Nat
  literaryContinuitySimilarStyleNews : Bool
  salesMessageOrShoppingGuide : Bool
  any12MonthsMajorityAbove90PctAds : Bool
  averageAtMostThreeMonths : Bool
  issueOrIngredient : Bool
  free : Bool
  soldOnSubscriptionMailedOrCarrier : Bool
  publisherOrPurchaser501c3 : Bool
  memberDuesOrContributor : Bool
  publisherNoAdvertisingOrAdRevenue : Bool
  nonprofitDistributionForMembership : Bool
  printingCost : Nat
  periodDues : Nat
  deriving Repr, ToJson, FromJson

def excessiveAdvertising (issues : List (Nat × Nat)) :=
  2*(issues.filter fun (ads,total) => 10*ads > 9*total).length > issues.length
def periodical (x : Paper) :=
  !x.isNewspaper && 4 ≤ x.annualIssues && x.annualIssues ≤ 60 &&
  x.literaryContinuitySimilarStyleNews && !x.salesMessageOrShoppingGuide && !x.any12MonthsMajorityAbove90PctAds
def coversIssues (x : Paper) :=
  (x.isNewspaper || periodical x) && x.averageAtMostThreeMonths && x.issueOrIngredient
def circulate (x : Paper) := coversIssues x && (x.free || (periodical x && x.soldOnSubscriptionMailedOrCarrier))
def forMembers (x : Paper) :=
  coversIssues x && ((x.publisherOrPurchaser501c3 &&
    (x.memberDuesOrContributor || x.publisherNoAdvertisingOrAdRevenue)) ||
    (x.nonprofitDistributionForMembership && 10*x.printingCost < x.periodDues))

def press : Article "CA:6362.7" := ⟨direct (fun _ => true) circulate⟩
def orgPress : Article "CA:6362.8" := ⟨direct (fun _ => true) forMembers⟩

theorem ads_threshold :
    ¬excessiveAdvertising [(91,100),(90,100)] ∧
    excessiveAdvertising [(91,100),(91,100),(90,100)] := by
  unfold excessiveAdvertising; decide +kernel

inductive Publications where
  | subscription (newspaperPeriodicalDuringTerm : Bool) (entered prepaid : Nat)
  | circular (specifiedSpecialOrderPrintedSales sellerAgentOrMailhouseUSPSCarrier recipientOwnsFree : Bool)
  | addresses (statutoryMailList contractSingleUse : Bool)
  | digitalCopy (year : Nat) (forThirdPartyReproductionForConsideration : Bool)
  | service (year : Nat) (primarilyHuman afterRequest excludedCloudRight : Bool)
  deriving Repr, ToJson, FromJson

def published : Publications → Result
  | .subscription a b c => on "6362.3" (a && b < 19910715 && c < 19910715)
  | .circular a b c => on "6379.5" (a && b && c)
  | .addresses a b => on "6379.8" (a && b)
  | .digitalCopy y c => on "6362.4" (y ≥ 2027 && c)
  | .service y a b c => on "6372.1" (y ≥ 2027 && a && b && !c)
def subscriptions : Article "CA:6362.3" := ⟨rule published "6362.3"⟩
def copyDigital : Article "CA:6362.4" := ⟨rule published "6362.4"⟩
def printedAds : Article "CA:6379.5" := ⟨rule published "6379.5"⟩
def mailingList : Article "CA:6379.8" := ⟨rule published "6379.8"⟩
def serviceDigital : Article "CA:6372.1" := ⟨rule published "6372.1"⟩

def master : Article "CA:6362.5" :=
  ⟨direct (fun x : Bool × Nat × Nat => x.1)
    (fun totalAndOtherwiseTaxableStudioTangibles =>
      totalAndOtherwiseTaxableStudioTangibles.2.1-totalAndOtherwiseTaxableStudioTangibles.2.2)⟩

structure Digital where
  year : Nat
  tangibleMedia : Bool
  solelyOutsideOrInterstateForeign : Bool
  certificate : Bool
  goodFaith : Bool
  certifiedThenUsedHere : Bool
  purchaserCost : Nat
  alternateCDTFAMethod : Bool
def outsideDigital : Article "CA:6372" :=
  ⟨direct (fun x : Digital => x.year ≥ 2027 && !x.tangibleMedia)
    (fun x => (x.solelyOutsideOrInterstateForeign,x.certificate && x.goodFaith,
      if x.certificate && x.certifiedThenUsedHere then x.purchaserCost else 0,!x.alternateCDTFAMethod))⟩
theorem future_digital (a b c : Bool) :
    (published (.digitalCopy 2025 a)).effect = .noGrant ∧
    (published (.service 2025 a b c)).effect = .noGrant := by simp [published,on]

inductive Nursing where
  | statutoryPump | breastPad | designatedCollectionStorage
  | accessoryOrNursingBra (qualifyingManufacturerDistributorKit : Bool)
  | kit (containsPump hasCollectionOrUsefulExtra : Bool) (usefulOtherCents totalCents : Nat)
  deriving Repr, ToJson, FromJson

def pump (day : Date) (n : Nursing) :=
  day.stamp ≥ 20240401 && day.stamp < 20290401 && match n with
  | .accessoryOrNursingBra part => part
  | .kit p supplies v t => p && supplies && 10*v < t
  | _ => true
def breastfeeding : Article "CA:6370.2" := ⟨direct (fun s : Date × Nursing => s.1.valid) (fun s => pump s.1 s.2)⟩

def remaining (beforeTaxable calFresh : Nat) := beforeTaxable-calFresh
def benefits : Article "CA:6373" :=
  ⟨direct (fun x : Bool × Nat × Nat => x.1)
     (fun x => (remaining x.2.1 x.2.2,"No tax or reimbursement on exempt consideration"))⟩
theorem first_taxable (taxable benefit : Nat) :
    remaining taxable benefit + min taxable benefit = taxable := by unfold remaining; omega

end TaxLaw.Products
