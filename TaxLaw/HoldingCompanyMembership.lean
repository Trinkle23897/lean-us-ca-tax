import TaxLaw.OwnershipOfHoldingCompany

namespace TaxLaw.CorporateEarningsLaw
open Lean

inductive WorkKind542 where
  | loan | purchaseOrDiscount | ownService | affiliatedService
  deriving Repr, FromJson, ToJson, DecidableEq
structure FinancingItem where
  kind : WorkKind542
  directlyEarned : Nat
  otherwisePassive : Nat
  activeAndRegular : Bool
  remainingMonths : Nat := 0
  borrowerExtension : Nat := 0
  securedByQualifyingGoodsOrServicesTransaction : Bool := false
  creditOnDemandUpToLimit : Bool := false
  repayableInFullOrByInstallments : Bool := false
  registeredOrCouponSeriesUnderIndenture : Bool := false
  servicesRelateToQualifyingFinancing : Bool := false
  deriving Repr, FromJson, ToJson
def business542 (i : FinancingItem) : BarrierLaw.FinanceWork :=
  ⟨i.kind == .loan || i.kind == .purchaseOrDiscount,i.remainingMonths,i.borrowerExtension,
   i.securedByQualifyingGoodsOrServicesTransaction,
   i.creditOnDemandUpToLimit && i.repayableInFullOrByInstallments,
   i.registeredOrCouponSeriesUnderIndenture,i.servicesRelateToQualifyingFinancing⟩
def eligibleWork542 (i : FinancingItem) :=
  i.activeAndRegular && BarrierLaw.coveredFinanceWork (business542 i)
structure LenderAccounts where
  items : List FinancingItem
  ordinaryGross : Nat
  otherPassiveIncludingGrossRoyaltyRentFilmAndPropertyUse : Nat
  lawfulPassiveFromQualifiedAffiliates : Nat
  direct162or404 : Nat
  shareholderAndFamilyCompensation : Nat
  directUseDepreciationAndRealPropertyTax : Nat
  -- Per shareholder, highest attributed value BP (family included)
  -- and peak outstanding aggregate loan principal in the tax year.
  ownerLoans : List (Nat × Nat)
  recomputedPassiveAndFinancingScopeConfirmed : Bool
  deriving Repr, FromJson, ToJson
def lenderTest542 (b : LenderAccounts) : BarrierLaw.LoanCompany :=
  let active := ((b.items.filter eligibleWork542).map (·.directlyEarned)).sum
  let passive := ((b.items.filter (fun i => !eligibleWork542 i)).map (·.otherwisePassive)).sum
  let maximum := ((b.ownerLoans.filter (fun h => h.1 ≥ 1000)).map Prod.snd).foldl max 0
  let valid := b.recomputedPassiveAndFinancingScopeConfirmed && b.ownerLoans.all (fun h => h.1 ≤ 10000) &&
    b.items.all (fun i => i.otherwisePassive ≤ i.directlyEarned) &&
    (b.items.map (·.directlyEarned)).sum+b.otherPassiveIncludingGrossRoyaltyRentFilmAndPropertyUse ≤ b.ordinaryGross
  ⟨b.ordinaryGross,active,passive+b.otherPassiveIncludingGrossRoyaltyRentFilmAndPropertyUse,
    b.lawfulPassiveFromQualifiedAffiliates,b.direct162or404,b.shareholderAndFamilyCompensation,
    b.directUseDepreciationAndRealPropertyTax,maximum,valid⟩
def qualifiedLender542 (b : LenderAccounts) := BarrierLaw.qualifiedFunds (lenderTest542 b)
def renewalAccount (renewal stake principal : Nat) : LenderAccounts :=
  ⟨[{kind := .loan,directlyEarned := 600000,otherwisePassive := 600000,activeAndRegular := true,
      remainingMonths := 120,borrowerExtension := renewal}],
    1000000,210000,10000,70000,10000,20000,[(stake,principal)],true⟩
theorem financing_at_each_limit :
    qualifiedLender542 (renewalAccount 24 1000 5000) = some true ∧
    qualifiedLender542 (renewalAccount 25 1000 5000) = some false ∧
    qualifiedLender542 (renewalAccount 24 1000 5001) = some false ∧
    qualifiedLender542 (renewalAccount 24 999 5001) = some true := by decide +kernel

inductive Company542 where
  | ordinary | exempt | bankOrBuildingLoan | life | surety | foreign
  | lender (b : LenderAccounts)
  | sbic (licensedActive : Bool) (maximumInterestOrValueBP : Nat)
  | title11 (institutionOrContinuationMajorAvoidance : Bool)
  deriving Repr, FromJson, ToJson
def companyExcluded542 : Company542 → Option Bool
  | .ordinary => some false
  | .lender b => qualifiedLender542 b
  | .sbic active owner => BarrierLaw.excludedStatus ⟨.licensedSBIC,active,owner,true⟩
  | .title11 purpose => some (Retained.excepted (.title11 purpose))
  | _ => some true
structure ToCommonParent where
  outsideGroup : Bool
  voteDirectOrIndirectBP : Nat
  payerPHCInPayoutYear : Bool
  dividend : Nat
  deriving Repr, FromJson, ToJson
def moreThanHalfParent (s : ToCommonParent) :=
  s.voteDirectOrIndirectBP > 5000 && !s.payerPHCInPayoutYear
structure IncomeMember542 where
  business : Company542
  gross : Nat
  personal : Nat
  outsideGross : Nat
  outsidePersonalRecomputedAfterDividendExclusions : Nat
  dividendsToCommonParent : List ToCommonParent
  deriving Repr, FromJson, ToJson
def excludedDividends542 (s : IncomeMember542) (outside : Bool) :=
  ((s.dividendsToCommonParent.filter (fun p => p.outsideGroup == outside && moreThanHalfParent p)).map (·.dividend)).sum
def testedMember (s : IncomeMember542) : BarrierLaw.HoldingMember :=
  let external := excludedDividends542 s true
  ⟨(companyExcluded542 s.business).getD false,s.gross-external-excludedDividends542 s false,
   s.outsideGross-external,s.outsidePersonalRecomputedAfterDividendExclusions⟩
def validMember542 (s : IncomeMember542) :=
  (companyExcluded542 s.business).isSome && s.personal ≤ s.gross && s.outsideGross ≤ s.gross &&
    excludedDividends542 s true ≤ s.outsideGross && excludedDividends542 s false ≤ s.gross-s.outsideGross &&
    s.dividendsToCommonParent.all (fun p => p.voteDirectOrIndirectBP ≤ 10000)

structure CompanyGroup542 where
  tested : IncomeMember542
  otherMembers : List IncomeMember542
  consolidatedFiledOrDue : Bool
  consolidatedGross : Nat
  consolidatedPersonal : Nat
  life801OnlyExcludedBy1504b2 : Nat
  shares : OwnershipReview
  membershipAnd543RecomputationsConfirmed : Bool
  deriving Repr, FromJson, ToJson
def toGroup542 (g : CompanyGroup542) : BarrierLaw.PHC :=
  let life := g.life801OnlyExcludedBy1504b2
  let valid := g.membershipAnd543RecomputationsConfirmed && life ≤ g.consolidatedPersonal &&
    g.consolidatedPersonal ≤ g.consolidatedGross && (g.tested::g.otherMembers).all validMember542
  ⟨testedMember g.tested,g.otherMembers.map testedMember,g.tested.gross,g.tested.personal,
    g.consolidatedGross-life,g.consolidatedPersonal-life,g.consolidatedFiledOrDue,true,valid⟩
def groupStatus542 (g : CompanyGroup542) : Option (Bool × Bool) := do
  let (together,qualifies) ← BarrierLaw.holdingStatus (toGroup542 g)
  if !qualifies then return (together,false)
  guard (g.shares.purpose == .concentrated)
  let held ← conclusion544 {g.shares with adverseIncomeEffect := true}
  return (together,held)
def parentDividendCase (bp : Nat) : CompanyGroup542 :=
  let outside := if bp > 5000 then 0 else 20000
  let parent : IncomeMember542 := ⟨.ordinary,200000,130000,20000,outside,[⟨true,bp,false,20000⟩]⟩
  ⟨parent,[⟨.ordinary,100000,0,90000,0,[]⟩],true,210000,110000,10000,registerExample false,true⟩
theorem income_switch_is_groupwide :
    groupStatus542 (parentDividendCase 5000) = some (false,true) ∧
    groupStatus542 (parentDividendCase 5001) = some (true,false) ∧
    companyExcluded542 (.sbic true 499) = some true ∧
    companyExcluded542 (.sbic true 500) = some false := by decide +kernel
end TaxLaw.CorporateEarningsLaw
