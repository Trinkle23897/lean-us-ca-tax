import TaxLaw.FoodSalesAndMeals
import TaxLaw.YouthGroupPaperwork
import TaxLaw.ArtMadeByMembers
import TaxLaw.VendingRolesAndBasis

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw SaleExemptionsLaw
open California (Date)
def organizationConsumer (b : Bool) := regionalRow b "Organization treated as consumer."

def youthRows (src : String) (p : EventSale) : Plan RegionalEffect :=
  let g := p.club
  let ok := isGroup g
  let pub := ok && (g matches .publicSchoolGroup ..)
  let priv := ok && (g matches .privateSchoolGroup ..)
  let a := retailCriterion
  ⟨src,[organizationConsumer (eventOutcome p == .consumer),a ok,a (ok && (g matches .nonprofit ..)),
    a (g matches .nonprofit true _ _),a (g matches .nonprofit _ true _),a (g matches .nonprofit _ _ true),
    a (pub || priv),a (pub || priv),a pub,a priv,a (g matches .named _),
    a (p.directlyAtEventOrScheduledLeagueStand && !p.storeOrMobileRetailOrdinarilyLicensed)]⟩
def memberArtRows (src : String) (p : Artwork) : Plan RegionalEffect :=
  let a := retailCriterion
  ⟨src,[organizationConsumer (artResult p == .consumer),a (artWorkEligible p),a (p.itemPrice ≤ 2000),
    a p.occasionalSale,a p.profitExclusivelyForPurpose,a (artGroup p.seller),a (cThree p.seller),
    a p.seller.primaryServiceForDevelopmentallyDisabledOrChildrenWithSevereEmotionalDisturbance,
    a (!p.seller.discriminatesRaceSexNationalityOrReligion)]⟩

inductive LocalAuxiliary where
  | charteredPTA | equivalentAuthorizedSchoolGroup | parentCooperativeNursery | authorizedLibraryFriendsOrEquivalent
  | authorizedCityOrCountyMuseum (annualRummageSale : Bool) (precedingConsecutiveYears : Nat) | other
  deriving Repr, ToJson, FromJson
structure AuxiliarySale where
  group : LocalAuxiliary
  nonprofit : Bool
  stateOrSubdivision : Bool
  profitsOnlyForPurpose : Bool
  deriving Repr, ToJson, FromJson
def schoolOrLibrary (q : AuxiliarySale) :=
  q.nonprofit && match q.group with
  | .authorizedCityOrCountyMuseum .. | .other => false
  | _ => true
def exemptAuxiliary (q : AuxiliarySale) :=
  charitable "6370" (.auxiliary (schoolOrLibrary q) (!q.stateOrSubdivision) q.profitsOnlyForPurpose) == some .consumer
def auxiliarySaleRows (src : String) (q : AuxiliarySale) : Plan RegionalEffect :=
  let a := fun b => retailCriterion (q.nonprofit && b)
  let bar := regionalRow q.stateOrSubdivision "Government entity excluded."
  if src == "6370" then
    ⟨src,[a (schoolOrLibrary q),a ((q.group matches .charteredPTA) || (q.group matches .equivalentAuthorizedSchoolGroup)),
      a (q.group matches .parentCooperativeNursery),a (q.group matches .authorizedLibraryFriendsOrEquivalent),
      organizationConsumer (exemptAuxiliary q),bar]⟩
  else
    let museum := match q.group with | .authorizedCityOrCountyMuseum event n => (event,n) | _ => (false,0)
    let role := charitable src (.rummage (q.nonprofit && museum.1) (!q.stateOrSubdivision) q.profitsOnlyForPurpose museum.2)
    ⟨src,[a (museum.2 ≥ 5),organizationConsumer (role == some .consumer),bar]⟩

structure CharityMachines where
  vending : Products.Batch
  school : Option StudentSale
  auxiliary : Option AuxiliarySale
  priceIncludesTaxAtPPM : Option Nat
  deriving Repr, ToJson, FromJson
def machineSales (p : CharityMachines) : Products.Batch :=
  {p.vending with
    qualifiesSchoolMeal := p.school.any mealEligible6363, qualifies6370 := p.auxiliary.any exemptAuxiliary}
def machineSaleRows (src : String) (p : CharityMachines) : Plan RegionalEffect :=
  let s := machineSales p
  let consumer := fun b => regionalRow (homogeneous s && b) "Operator is consumer."
  if src == "6359.4" then
    ⟨src,[consumer (s.date.year ≥ 1986 && s.item != .other && s.unitCents ≤ 15),
      consumer (s.date.year ≥ 1988 && s.item == .coldFood && s.coinUnsortedRandomEqualNoChoice && s.unitCents ≤ 25)]⟩
  else if src == "6359.45" then
    ⟨src,[consumer (s.date.stamp ≥ 19830721 && s.nonprofitCharityOrEducation && s.unitCents ≤ 15),
      consumer (s.date.year ≥ 1985 && s.libraryOrContractCopiesByCoinAtLibrary)]⟩
  else
    let a := fractionDue s
    let tier := fun (year b : Nat) =>
      let valid := a.isSome && min 1990 s.date.year == year
      let part := valid && a == some (.retailer b)
      let price := s.units*s.unitCents
      let coins := Products.coinAmount price (p.priceIncludesTaxAtPPM.getD 0) (.retailer b)
      consumer (valid && a == some .consumer) ++ retailExempt (valid && a == some .exempt) ++
        [clause part False (.percent b 1)] ++ measured (part && p.priceIncludesTaxAtPPM.isNone) ((b : Rat)*price/100) ++
        regionalAmount (part && p.priceIncludesTaxAtPPM.isSome) coins.taxableCents ++
        regionalAmount (part && p.priceIncludesTaxAtPPM.isSome) coins.taxIncludedCents
    ⟨src,[tier 1988 77 ++ seek a.isNone "Check homogeneous batch, price and year.",tier 1989 55,tier 1990 33,
      regionalRow true "Average statewide taxable share adopted for uniformity and audit.",
      regionalRow true "Fiscal phase-in for 1988 and 1989.",
      regionalRow (a == some (.retailer 100)) "Item outside partial exemption." ++
        regionalRow (s.item == .separateHotCoffeeTeaOrChocolate) "Separate-price drink treated as food."]⟩

structure ThriftReceipts where
  soldOn : Date
  exempt23701d : Bool
  servesLifeThreateningChronicIllness : Bool
  qualifyingUsedMerchandise : Bool
  thriftFundsSpecifiedServices : Bool
  netIncome : Nat
  spentOnSpecifiedServices : Nat
  deriving Repr, ToJson, FromJson
def thriftElection (p : ThriftReceipts) :=
  let organization := p.exempt23701d && p.servesLifeThreateningChronicIllness
  charitable "6363.3" (.chronic p.soldOn.year organization p.qualifyingUsedMerchandise
    p.thriftFundsSpecifiedServices p.spentOnSpecifiedServices p.netIncome)
def serviceShopRows (src : String) (p : ThriftReceipts) : Plan RegionalEffect :=
  let ok := p.soldOn.valid && p.netIncome > 0
  ⟨src,[retailExempt (ok && thriftElection p == some .exemptBoth) ++ seek (!ok) "Check date and income base.",
    retailCriterion (p.exempt23701d && p.servesLifeThreateningChronicIllness),dueOn true ⟨2028,12,31⟩]⟩
def militaryShopRows (src : String) (p : Bool × Bool × Bool) : Plan RegionalEffect :=
  let (onInstallation,welfare1033,defensePartnerAssistingNeedy) := p
  ⟨src,[retailExempt (charitable src (.militaryThrift onInstallation (welfare1033 && defensePartnerAssistingNeedy)) == some .exemptBoth),
    retailCriterion welfare1033]⟩
structure ChildrenClothing where
  day : Date
  charitablePurpose : Bool
  exempt23701d : Bool
  povertyAndDistressRelief : Bool
  chieflyFinancialAssistanceByNewClothes : Bool
  newChildClothesToOrganizationForFreeElementaryDistribution : Bool
  deriving Repr, ToJson, FromJson
def schoolClothingRows (src : String) (p : ChildrenClothing) : Plan RegionalEffect :=
  let b := p.charitablePurpose && p.exempt23701d && p.povertyAndDistressRelief && p.chieflyFinancialAssistanceByNewClothes
  let role := charitable src (.children p.day.year b p.newChildClothesToOrganizationForFreeElementaryDistribution)
  let a := retailCriterion
  ⟨src,[retailExempt (p.day.valid && role == some .exemptBoth),a b,a p.charitablePurpose,a p.exempt23701d,
    a p.povertyAndDistressRelief,a p.chieflyFinancialAssistanceByNewClothes,startsOn true ⟨2014,1,1⟩]⟩
def candySales (n : Nat) : CharityMachines := ⟨Products.candies n,none,none,some 72500⟩
def hospiceGoods : ThriftReceipts := ⟨⟨2028,12,31⟩,true,true,true,true,10000,7500⟩
theorem machine_and_hospice_thresholds :
    fractionDue (machineSales (candySales 25)) = some .consumer ∧
    fractionDue (machineSales (candySales 26)) = some (.retailer 33) ∧
    fractionDue (machineSales {candySales 26 with
      school := some {schoolTrip with humanFood := some (.pantry .candyGumConfectionery)}}) = some .exempt ∧
    eventOutcome (booth true) = .noGrant ∧
    thriftElection hospiceGoods = some .exemptBoth ∧
    thriftElection {hospiceGoods with spentOnSpecifiedServices := 7499} = some .noGrant := by decide +kernel
end TaxLaw.StateProcedureLaw
