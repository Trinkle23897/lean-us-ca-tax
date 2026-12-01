import TaxLaw.CheckCorporateTradingIncome
import TaxLaw.CheckCorporateRetailFindings

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open California (Date)

namespace Traded

/-- Direct and lower-tier gross amounts are cents, with separate
    chapter 17 / §25110 sourcing for each California amount. -/
structure ActiveShares where
  direct : ConstructionLaw.ActivePair
  sharesAllLowerTiers : List ConstructionLaw.ActivePair
  requiredFiling18633 : Option Date
  deriving Repr, ToJson, FromJson

inductive Remittance where
  | usChapter1Estimate6655As11OnGross
  | californiaPart11LikeCorporationInterestAndPenalties19147OnGross (payBy : Date)
  deriving Repr, ToJson, DecidableEq

structure ElectionTax where
  partnershipLiable : Remittance
  activeGrossCents : Nat
  taxThousandthsOfCent : Nat
  increasesCreditBase : Bool
  deriving Repr, ToJson, DecidableEq

def grossReport (state : Bool) (active : ActiveShares) : Option ElectionTax := do
  let (us,ca) := ConstructionLaw.activeAcross (active.direct,active.sharesAllLowerTiers)
  if state then
    let d ← active.requiredFiling18633.filter Date.valid
    some ⟨.californiaPart11LikeCorporationInterestAndPenalties19147OnGross d,ca,ca*10,false⟩
  else some ⟨.usChapter1Estimate6655As11OnGross,us,us*35,false⟩

def DueOnShares (state : Bool) (s : ActiveShares) (v : ElectionTax) :=
  let shares := s.direct::s.sharesAllLowerTiers
  v.increasesCreditBase = false ∧
    ((state ∧ v.activeGrossCents = (shares.map Prod.snd).sum ∧
        100*v.taxThousandthsOfCent = 1000*v.activeGrossCents ∧
        ∃ date, s.requiredFiling18633 = some date ∧ date.valid ∧
          v.partnershipLiable = .californiaPart11LikeCorporationInterestAndPenalties19147OnGross date) ∨
     (¬state ∧ v.activeGrossCents = (shares.map Prod.fst).sum ∧
        200*v.taxThousandthsOfCent = 7000*v.activeGrossCents ∧
        v.partnershipLiable = .usChapter1Estimate6655As11OnGross))

theorem active_at_every_tier (state : Bool) (s : ActiveShares) (v : ElectionTax) :
    grossReport state s = some v ↔ DueOnShares state s v := by
  cases v
  cases h:s.requiredFiling18633 <;> cases state <;>
    simp [grossReport,DueOnShares,ConstructionLaw.activeAcross,h,Option.filter] <;> grind

structure Partnership where
  period : Dates
  asOf : Date
  onEstablishedMarket : Bool
  readilyTradableOnSecondaryMarketOrEquivalent : Bool
  election : ElectionHistory
  wouldBeRICUnder851aIfDomestic : Bool
  tradesNoninventoryCommoditiesOrContractsAsPrincipalActivity : Bool
  exemptFromRICLimitByRegulation : Bool
  alreadyCorporateUnderThisRule : Bool
  income : Option PassiveIncome
  active : Option ActiveShares
  deriving Repr, ToJson, FromJson

def isPublic (x : Partnership) :=
  x.onEstablishedMarket || x.readilyTradableOnSecondaryMarketOrEquivalent

def adequate (x : Partnership) :=
  x.period.first.year == 2025 && x.period.ordered && x.period.contains x.asOf && x.election.complete

def ric (x : Partnership) :=
  x.wouldBeRICUnder851aIfDomestic &&
  !(x.tradesNoninventoryCommoditiesOrContractsAsPrincipalActivity && x.exemptFromRICLimitByRegulation)

def OrdinaryLimit (x : Partnership) :=
  x.wouldBeRICUnder851aIfDomestic ∧
   (¬x.exemptFromRICLimitByRegulation ∨ ¬x.tradesNoninventoryCommoditiesOrContractsAsPrincipalActivity)

/-- Check the factual condition on the commodity route before using
    the items for the 90% test. Independently qualifying items can use
    another category. -/
def yearReady (p : PassiveIncome) (x : Partnership) :=
  incomeEvidence p x.election x.period.first &&
    (x.tradesNoninventoryCommoditiesOrContractsAsPrincipalActivity ||
     !p.receipts.any (fun f => f.1 == .eligibleCommodityOrContract true))

def passiveException (x : Partnership) : Option Bool :=
  if ric x then some false else
    (x.income.filter (fun p => yearReady p x)).map (fun p => passive p x.election)

def RetainPassThrough (x : Partnership) (b : Bool) :=
  (OrdinaryLimit x ∧ b = false) ∨ (¬OrdinaryLimit x ∧
     ∃ p, x.income = some p ∧ yearReady p x ∧ (b = true ↔ SafeHistory p x.election))

theorem income_and_fund_limit (x : Partnership) (b : Bool) :
    passiveException x = some b ↔ RetainPassThrough x b := by
  have t : ric x ↔ OrdinaryLimit x := by simp [ric,OrdinaryLimit]; grind
  rw [RetainPassThrough,←t]
  cases h:ric x <;> cases k:x.income <;>
    simp [passiveException,k,h,Option.filter,←all_later_years] <;> grind

inductive Treatment where
  | electing1987 (charge : ElectionTax)
  | qualifyingIncomeException
  | corporation (todayDeemedAllAssetsWithLiabilitiesForNewCompanyStockThenLiquidation : Bool)
  | rentalItem (attributePartnerStock qualifies : Bool)
  deriving Repr, ToJson, DecidableEq

def taxStatus (state : Bool) (x : Partnership) : Option Treatment :=
  if bindConsent x.asOf x.election then
    (x.active.bind (grossReport state)).map Treatment.electing1987
  else (passiveException x).map (fun b =>
    if b then .qualifyingIncomeException else .corporation (!x.alreadyCorporateUnderThisRule))

def PublicTax (state : Bool) (x : Partnership) : Treatment → Prop
  | .electing1987 c => ElectedUntil x.asOf x.election ∧
       ∃ a, x.active = some a ∧ DueOnShares state a c
  | .qualifyingIncomeException => ¬ElectedUntil x.asOf x.election ∧ RetainPassThrough x true
  | .corporation start => ¬ElectedUntil x.asOf x.election ∧
       RetainPassThrough x false ∧ (start = true ↔ ¬x.alreadyCorporateUnderThisRule)
  | .rentalItem .. => False

theorem unique_liability (state : Bool) (x : Partnership) (t : Treatment) :
    taxStatus state x = some t ↔ PublicTax state x t := by
  cases t <;> simp only [taxStatus,PublicTax,←first_effective_day,←income_and_fund_limit,←active_at_every_tier]
  all_goals cases bindConsent x.asOf x.election <;>
    simp [Option.bind_eq_some_iff,Option.map_eq_some_iff] <;> grind

end Traded
end TaxLaw.CheckCorporate
