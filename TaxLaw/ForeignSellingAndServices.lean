import TaxLaw.PassiveForeignTransactions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Overseas (ForeignBase)
structure SellingOutside where
  onBehalfOfRelated : Bool := false
  madeInCountry : Bool := false
  soldForUseInCountry : Bool := false
  manufacturedBySeller : Bool := false
  agriculturalNotMarketableUS : Bool := false
  offshoreBranchDeemedSubsidiary : Bool := false
  rawTimber865 : Bool := false
  milledSuchTimberOutsideUS : Bool := false
  deriving Repr, ToJson, FromJson
structure ServingOutside where
  forOrOnBehalfOfRelated : Bool := false
  coveredType : Bool := true
  performedAbroad : Bool := false
  sellerProducedGoodsBeforeSale : Bool := false
  offerOfOwnGoods : Bool := false
  otherwiseExempt953eOrDealer : Bool := false
  deriving Repr, ToJson, FromJson
inductive BusinessTransaction where
  | investment (x : PassiveAttributes)
  | sale (x : SellingOutside)
  | services (x : ServingOutside)
  | insurance (x : InsuranceHome)
  | generalBusiness
  deriving Repr, ToJson, FromJson
/-- One tranche after §954(c) basket netting, partnership look-through
    and allocation of partially eligible receipts. -/
structure CFCIncomeTranche where
  transaction : BusinessTransaction
  relation : InternationalRelation := {}
  finance : Option ForeignFinance := none
  reserves : Option ProtectedAssets := none
  specialInterest : StatutoryInterest := .ordinary
  usSourceECINonTreaty : Bool := false
  grossAfterNetting : Nat
  expensesIncludingInterest : Nat
  highTaxElected : Bool := false
  effectiveLevy : Nat := 0
  effectiveDenominator : Nat := 0
  deriving Repr, ToJson, FromJson
def activeEarningsException (x : CFCIncomeTranche) :=
  x.finance.any excludedFinance || x.reserves.any investmentsExempt
def timberSaleRule (p : SellingOutside) := p.rawTimber865 || p.milledSuchTimberOutsideUS
def classifiedAbroad (x : CFCIncomeTranche) : ForeignBase :=
  let related := foreignRelated x.relation
  let active := activeEarningsException x
  match x.transaction with
  | .investment p => .passive (passivePrimaFacie p) (!active && !passiveExclusion p related x.specialInterest)
  | .sale sale =>
    if timberSaleRule sale then .buySell true false false false false
    else .buySell (related || sale.onBehalfOfRelated || sale.offshoreBranchDeemedSubsidiary)
        sale.madeInCountry sale.soldForUseInCountry sale.manufacturedBySeller sale.agriculturalNotMarketableUS
  | .services s => .services (s.coveredType && (related || s.forOrOnBehalfOfRelated)) s.performedAbroad
       (s.sellerProducedGoodsBeforeSale || s.offerOfOwnGoods) (active || s.otherwiseExempt953eOrDealer)
  | .insurance a => if policyExempt a false then .other else .insuranceSubject
  | .generalBusiness => .other
def evaluatedTranche (x : CFCIncomeTranche) : EarningsItem :=
  let nature := classifiedAbroad x
  {item := ⟨nature,x.grossAfterNetting,x.expensesIncludingInterest,x.highTaxElected,x.effectiveLevy,x.effectiveDenominator⟩,
   usSource := x.usSourceECINonTreaty,effective := x.usSourceECINonTreaty,
   statutoryInterest := if Overseas.basePart nature then x.specialInterest else .ordinary}
def trancheValid (x : CFCIncomeTranche) :=
  let relation := x.relation
  validFBCItem (evaluatedTranche x) &&
  Overseas.shareOK relation.directReverseOrIndirect && Overseas.shareOK relation.sameOwnersOfIssuer &&
  Overseas.shareOK relation.sameOwnersOfOtherEntity &&
  (x.finance.isNone || x.finance.any financeValid) && (x.reserves.isNone || x.reserves.any investmentsValid) &&
  match x.transaction with
  | .investment p => p.capitalOrProfitsMaximum.valid && p.namedServiceOwnerHigh.valid &&
    (x.specialInterest == .ordinary || p.kind == .interest || (p.kind == .interestEquivalent && x.specialInterest == .receivable864))
  | .insurance a => x.specialInterest == .ordinary && validCarrierHome a
  | _ => x.specialInterest == .ordinary
structure CompanyBaseSchedule where
  focal : CFCIncomeTranche
  remainder : List CFCIncomeTranche
  relatedInterestToAllocate : Nat
  allocablePassiveCategoryCapacity : Nat
  assignedToPassive : Nat
  categoriesHedgesNoFurtherAggregationAndSpecialInclusionsSeparated : Bool
  deriving Repr, ToJson, FromJson
def groupItems954 (x : CompanyBaseSchedule) :=
  (x.focal :: x.remainder).map evaluatedTranche
def baseScheduleValid (x : CompanyBaseSchedule) :=
  let xs := x.focal :: x.remainder
  x.categoriesHedgesNoFurtherAggregationAndSpecialInclusionsSeparated &&
    x.assignedToPassive == min x.relatedInterestToAllocate x.allocablePassiveCategoryCapacity &&
    x.relatedInterestToAllocate ≤ (xs.map (·.expensesIncludingInterest)).sum && xs.all trancheValid
def passiveTranche (x : CFCIncomeTranche) :=
  match x.transaction with
  | .investment p => p
  | _ => {kind := PassiveType.unrelated}
def saleTranche (x : CFCIncomeTranche) : SellingOutside :=
  match x.transaction with | .sale a => a | _ => {}
def serviceTranche (x : CFCIncomeTranche) : ServingOutside :=
  match x.transaction with | .services a => a | _ => {}
def outsideBusiness (localPct : Nat) : CompanyBaseSchedule :=
  let interest : CFCIncomeTranche :=
    {transaction := .investment {kind := .interest},finance := some (foreignLending localPct),
     grossAfterNetting := 150000,expensesIncludingInterest := 30000}
  let unrelated : CFCIncomeTranche :=
    {transaction := .generalBusiness,grossAfterNetting := 90000,expensesIncludingInterest := 9000}
  ⟨interest,[unrelated],0,0,0,true⟩
def specialForeignTimber : CompanyBaseSchedule :=
  let s := outsideBusiness 31
  {s with focal := {s.focal with transaction := .sale {rawTimber865 := true},finance := none}}
theorem finance_and_timber_bases :
    earnedFBC (groupItems954 (outsideBusiness 31)) = 0 ∧
    earnedFBC (groupItems954 (outsideBusiness 30)) = 120000 ∧
    earnedFBC (groupItems954 specialForeignTimber) = 120000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
