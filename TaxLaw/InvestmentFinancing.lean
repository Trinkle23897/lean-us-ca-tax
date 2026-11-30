import TaxLaw.ProjectCreditTerms
import TaxLaw.CreditForFinancedProperty
import TaxLaw.RatableHistoricCredit

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open BarrierLaw (BasisFor CreditInvestment ShareholderDebt)
open California (Date)

-- Debt tranches share a single four-fifths test. The applicant
-- supplies owner-level nonrecourse after all liability rules.
structure InvestmentFinance where
  atRisk465 : Bool
  sellerRelatedAtYearEnd : Bool
  tranches : List Passive.Finance
  attributionAndLossProtectionChecked : Bool
  deriving Repr, ToJson, FromJson

def toCreditInvestment (f : InvestmentFinance) (kind : BasisFor) (before : Nat) : CreditInvestment :=
  ⟨kind,f.atRisk465,before,f.sellerRelatedAtYearEnd,f.tranches,f.attributionAndLossProtectionChecked⟩

def financedBase (f : InvestmentFinance) (kind : BasisFor) (before : Nat) :=
  BarrierLaw.checkInitial (toCreditInvestment f kind before)

theorem debt_limit_by_property (f : InvestmentFinance) (k : BasisFor) (before : Nat)
    (b : Passive.CreditBase) (h : financedBase f k before = some b) (applies : b.applies)
    (excess : 4*before < 5*(f.tranches.map Passive.Finance.allocated).sum) :
    b.left = before - (f.tranches.map Passive.Finance.allocated).sum := by
  have v := (BarrierLaw.all_of_the_debt (toCreditInvestment f k before) b).mp h
  have gate : BarrierLaw.barredPrincipal (toCreditInvestment f k before) = Passive.Finance.allocated := by
    funext a; simp [BarrierLaw.barredPrincipal,toCreditInvestment,excess]
  rcases v with ⟨_,_,debt,left⟩
  simp [applies,gate] at debt
  simpa [debt,toCreditInvestment] using left

def energyHalf (kind : BasisFor) :=
  kind == .energy || kind == .cleanFacility || kind == .storage

inductive PrimaryLodgingUse where
  | none | publicNonlodging | transientHotel | other
  deriving DecidableEq, Repr, ToJson, FromJson

inductive InvestmentUser where
  | taxableOrCoop521
  | exempt (predominant511Trade : Bool) (debtFinanced514PercentBps : Option Nat)
  | government
  | coveredForeign
  deriving DecidableEq, Repr, ToJson, FromJson

structure AssetUse where
  predominantlyForeign : Bool
  foreignException168g4 : Bool
  lodging : PrimaryLodgingUse
  energyProperty : Bool
  user : InvestmentUser
  leased : Bool
  termUnderSixMonths168i3 : Bool
  /-- Includes §168(h)(5)–(6) mixed use and the surviving legacy
      limitations of §50(d). Elective payment requires its own rules. -/
  proportionsAndSpecialRulesChecked : Bool
  deriving Repr, ToJson, FromJson

def ordinaryAssetUse : AssetUse :=
  ⟨false,false,.none,false,.taxableOrCoop521,false,false,true⟩

def permittedLocation (p : AssetUse) :=
  !p.predominantlyForeign || p.foreignException168g4
def permittedLodging (k : BasisFor) (p : AssetUse) :=
  p.lodging != .other || k == .rehab || k == .energy || p.energyProperty

-- §50(b)(3)–(4). The separate §47(c)(2)(B)(v) tax-exempt
-- use exclusion still removes allocated costs of leased realty.
def usePercent (k : BasisFor) (p : AssetUse) : Option Nat := do
  guard (k != .other && p.proportionsAndSpecialRulesChecked && (!p.termUnderSixMonths168i3 || p.leased))
  if !permittedLocation p || !permittedLodging k p then return 0
  if p.leased && (p.termUnderSixMonths168i3 || k == .rehab) then return 10000
  match p.user with
  | .taxableOrCoop521 => return 10000
  | .exempt related percent =>
    let n := percent.getD (if related then 10000 else 0)
    guard (n ≤ 10000)
    return n
  | .government | .coveredForeign => return 0

structure PriorAllowance where
  year : Nat
  actuallyUsed38 : Nat
  recomputedWithoutAffectedPart : Nat
  deriving Repr, ToJson, FromJson

/-- Aggregate decrease across recomputed returns. Displaced credits
    can raise usage in a later year. Net the amounts before truncation. -/
def netAllowanceChange (s : List PriorAllowance) :=
  (s.map PriorAllowance.actuallyUsed38).sum -
    (s.map PriorAllowance.recomputedWithoutAffectedPart).sum

def priorAllowancesKnown (s : List PriorAllowance) :=
  s.all (·.year < 2025) &&
    (s.map PriorAllowance.year).eraseDups.length == s.length

structure DebtMovement where
  originalYear : Nat
  previous : Nat
  closing : Nat
  decreaseByFinancedProperty : Nat
  increaseByDebtTransferAfterYear : Nat
  prior : List PriorAllowance
  allPriorPeriodsRecomputed : Bool
  deriving Repr, ToJson, FromJson

def debtChange (q : DebtMovement) : Option Passive.Update := do
  guard (q.allPriorPeriodsRecomputed && priorAllowancesKnown q.prior)
  Passive.financedLater q.originalYear 2025 q.previous q.closing q.decreaseByFinancedProperty
    q.increaseByDebtTransferAfterYear (netAllowanceChange q.prior)

structure RiskReview where
  initial : CreditInvestment
  shareholderDebt : Option ShareholderDebt
  later : Option DebtMovement
  deriving Repr, ToJson, FromJson

def atRiskRows (q : RiskReview) : CreditRows :=
  let x := q.initial
  let result := BarrierLaw.checkInitial x
  let risk := result.any (·.applies)
  let property := BarrierLaw.initialInvestment x
  let debt := x.shareOfNonrecourse
  let whole := Passive.nonrecourseTotal property
  let funds := fun (accept : Passive.Finance → Bool) =>
    ((debt.filter accept).map Passive.Finance.allocated).sum
  let qualified := funds (Passive.qualifiesDebt property)
  let owner := q.shareholderDebt
  let update := if risk then q.later.bind debtChange else none
  let falling := update.any (·.creditBaseChange > 0)
  let rising := update.any (·.creditBaseChange < 0)
  [[money result.isSome ((result.map (·.left)).getD 0),
    requireReview result.isNone "Verify the service-year financing and legacy rules at owner level"],
   [note risk "§49(a)(1) applies to this investment"],
   [note x.atRiskUnder465 "Taxpayer described in §465(a)(1) in the service year"],
   [note x.atRiskUnder465 "Losses on the relevant activity are subject to §465"],
   [money (x.use != .other) x.basis]] ++
  ([.rehab,.energy,.advancedCoal,.gasification,.energyProject,.manufacturing,.cleanFacility,.storage].map
    (fun (k : BasisFor) => [money (x.use == k) x.basis])) ++
  [[money risk (whole-qualified)],
   [money risk qualified, note risk "Qualified commercial financing excepted"],
   [note (risk && x.purchasedFromRelatedAtYearEnd) "Related seller prevents the exception"],
   [money (risk && whole*5 > 4*x.basis) whole, note risk "All tranches share one 80 percent ceiling"],
   [money risk (funds (fun f => f.lender.governmentOrGovernmentGuaranteed || Passive.independent false f.lender))],
   [money risk (funds (·.convertible)), note risk "Convertible debt cannot qualify"],
   [money risk whole],
   [note risk "Include guarantees, stop-loss agreements and other protection"],
   [note risk "Include prohibited insider or related lending except as regulations permit"],
   [note risk "Mere ownership of stock by a corporate lender-shareholder falls outside the interest rule"],
   [money risk (funds (fun f => Passive.independent false f.lender))],
   [money risk (funds (·.lender.relatedBorrower)), note risk "Related private lender excluded"],
   [money risk (funds (·.lender.sellerOrRelated)), note risk "Seller or related private lender excluded"],
   [money risk (funds (·.lender.promotionFeeOrRelated)), note risk "Fee recipient or related private lender excluded"],
   [note risk "Apply §465(b)(3)(C) at the close of the service year subject to regulations"],
   [note risk "Apply owner-level financing rules in initial and later years"],
   [note risk "Test nonrecourse and commercial qualification at partner or S shareholder level"],
   [note (owner.any BarrierLaw.liableAtShareholder) "S shareholder deemed liable for the share of qualified-person financing"],
   [note (owner.any (·.recourseAtS)) "Debt recourse at corporate level"],
   [note owner.isSome "Debt must finance qualified business property"],
   [note (owner.any (fun s => s.active && s.nonOwners ≥ 3 && s.managerWholeTwelve)) "Qualified business property"],
   [note (owner.any (·.active)) "Property used in active conduct"],
   [note (owner.any (·.nonOwners ≥ 3)) "At least three full-time nonowners throughout the twelve months"],
   [note (owner.any (·.managerWholeTwelve)) "At least one full-time active manager throughout the twelve months"],
   [note risk "Allocate financing as the §38 credit is allocated"],
   [note risk "Apply rules similar to former §46(c)(8)(F)"],
   [money falling ((update.map (·.creditBaseChange.toNat)).getD 0),
    requireReview (risk && q.later.isSome && update.isNone) "Recompute all previous affected years"],
   [money (risk && q.later.isSome) ((q.later.map (·.decreaseByFinancedProperty)).getD 0),
    note risk "Ignore decreases from surrender or use of the financed property"],
   [countWhen falling ((update.map (·.serviceYear)).getD 0), note falling "Use the original service year for rate and disposition"],
   [countWhen falling 2025, note falling "Incremental credit earned this year"],
   [money rising ((update.map (·.additionalTaxIneligibleAsCreditBase)).getD 0),
    note rising "Reduce original-year credit base and add the recomputed decrease in allowances to current tax"],
   [money (risk && q.later.isSome) ((q.later.map (·.increaseByDebtTransferAfterYear)).getD 0),
    note risk "Exclude the transfer or agreement more than a year after incurrence"],
   [note rising "Apply former §47(d)(3) rules"],
   [note rising "Additional tax creates no room for credits"]]

def atRiskExample : RiskReview := ⟨BarrierLaw.splitDebt 80001,none,none⟩

theorem recomputed_offsets_net :
    (debtChange ⟨2022,0,10000,0,0,[⟨2023,1200,400⟩,⟨2024,200,400⟩],true⟩).map
       (·.additionalTaxIneligibleAsCreditBase) = some 600 ∧
    (debtChange ⟨2024,6000,0,6000,0,[],true⟩).map (·.creditBaseChange) = some 0 := by decide +kernel

end TaxLaw.BusinessCreditsLaw
