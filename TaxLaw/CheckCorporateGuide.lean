import TaxLaw.CheckCorporateRetailFindings
import TaxLaw.AdjustedReceipts

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

inductive HomeSaleMethod where
  | ownerThroughHSCDealerNotOwnAccount | ownerThroughBroker10131point6 | other
  deriving DecidableEq, Repr, ToJson, FromJson

inductive GuideQuote where
  | modelAndManufacturer (listed : Nat)
  | modelOrManufacturerMissing (highestForAgeAndSize : Nat)
  deriving Repr, ToJson, FromJson

structure HomeContract where
  mobilehome : Bool
  used18014 : Bool
  saleMethod : HomeSaleMethod
  purchaserOwesUseToHCD : Bool
  allConsiderationIncludingLocationAccessoriesAndDocumentation : Nat
  separateEscrowIncluded : Nat
  separateRegistrationIncluded : Nat
  purchaseDocumentsSupportPrice : Bool
  currentApprovedGuide : Option GuideQuote
  deriving Repr, ToJson, FromJson

def coveredHomeSale (x : HomeContract) :=
  x.mobilehome && x.used18014 && (x.purchaserOwesUseToHCD || x.saleMethod != .other)

def GuidedResale (x : HomeContract) :=
  x.mobilehome ∧ x.used18014 ∧ (x.saleMethod = .ownerThroughHSCDealerNotOwnAccount ∨
    x.saleMethod = .ownerThroughBroker10131point6 ∨ x.purchaserOwesUseToHCD)

def guideCost (x : HomeContract) :=
  x.allConsiderationIncludingLocationAccessoriesAndDocumentation -
    (x.separateEscrowIncluded+x.separateRegistrationIncluded)

/-- The guide values the mobilehome itself. Separately stated contract
    fees can only be subtracted from a base that contains those charges. -/
def guideValue : GuideQuote → Nat
  | .modelAndManufacturer n | .modelOrManufacturerMissing n => n

def quotedAmount (x : HomeContract) : Option Nat := do
  let n := guideValue (← x.currentApprovedGuide)
  if x.allConsiderationIncludingLocationAccessoriesAndDocumentation < n then
    if x.purchaseDocumentsSupportPrice then some (guideCost x) else none
  else some n

def Valuation (x : HomeContract) (v : Nat) :=
  ∃ n, (x.currentApprovedGuide = some (.modelAndManufacturer n) ∨
        x.currentApprovedGuide = some (.modelOrManufacturerMissing n)) ∧
       ((n ≤ x.allConsiderationIncludingLocationAccessoriesAndDocumentation ∧ v = n) ∨
        (x.allConsiderationIncludingLocationAccessoriesAndDocumentation < n ∧
         x.purchaseDocumentsSupportPrice ∧ v = guideCost x))

theorem documented_price_caps_guide (x : HomeContract) (n : Nat) :
    quotedAmount x = some n ↔ Valuation x n := by
  cases h : x.currentApprovedGuide with
  | none => simp [quotedAmount,Valuation,h]
  | some g => cases g <;> simp [quotedAmount,Valuation,h,guideValue] <;> grind

/-- §6276 was repealed operative August 1, 1991. In 2025 the
    independently enacted §6012.2 still supplies the guide rule.
    An ordinary dealer sale on own account is outside that rule. -/
structure MobileValuation where
  grossAndPriceUnder6012point2Cents : Option Nat
  separatelyStatedEscrowExcludedCents : Nat
  separatelyStatedRegistrationExcludedByRegulationCents : Nat
  guidesRequireBoardApprovalByRegulation : Bool
  marketValuePresumption6276Applies : Bool
  deriving Repr, ToJson, DecidableEq

def mobileValuation (x : HomeContract) : Option MobileValuation :=
  if !x.mobilehome then some ⟨none,0,0,true,false⟩ else
    if x.separateEscrowIncluded + x.separateRegistrationIncluded >
        x.allConsiderationIncludingLocationAccessoriesAndDocumentation then none else
    let r : MobileValuation := ⟨none,x.separateEscrowIncluded,x.separateRegistrationIncluded,true,false⟩
    if !coveredHomeSale x then some r else
      (quotedAmount x).map fun n => {r with grossAndPriceUnder6012point2Cents := some n}

def HomeValuation (x : HomeContract) (v : MobileValuation) :=
  v.guidesRequireBoardApprovalByRegulation ∧ ¬v.marketValuePresumption6276Applies ∧
  ((¬x.mobilehome ∧ v.grossAndPriceUnder6012point2Cents = none ∧
    v.separatelyStatedEscrowExcludedCents = 0 ∧ v.separatelyStatedRegistrationExcludedByRegulationCents = 0) ∨
   (x.mobilehome ∧ v.separatelyStatedEscrowExcludedCents = x.separateEscrowIncluded ∧
    v.separatelyStatedRegistrationExcludedByRegulationCents = x.separateRegistrationIncluded ∧
    v.separatelyStatedEscrowExcludedCents + v.separatelyStatedRegistrationExcludedByRegulationCents +
       guideCost x = x.allConsiderationIncludingLocationAccessoriesAndDocumentation ∧
    ((GuidedResale x ∧ ∃ n, v.grossAndPriceUnder6012point2Cents = some n ∧ Valuation x n) ∨
     (¬GuidedResale x ∧ v.grossAndPriceUnder6012point2Cents = none))))

theorem guide_authority_and_charges (x : HomeContract) (v : MobileValuation) :
    mobileValuation x = some v ↔ HomeValuation x v := by
  have g : coveredHomeSale x ↔ GuidedResale x := by
    cases h : x.saleMethod <;> simp [coveredHomeSale,GuidedResale,h] <;> grind
  rcases v with ⟨w,a,b,r,s⟩
  simp only [mobileValuation,HomeValuation,←g,←documented_price_caps_guide]
  cases h : quotedAmount x <;> simp [guideCost] <;> grind

def throughDealer : HomeContract :=
  ⟨true,true,.ownerThroughHSCDealerNotOwnAccount,false,9200000,50000,3000,true,
    some (.modelAndManufacturer 9900000)⟩
def valueGuide := established "Contract charges, current approved guide or evidence of lower purchase price"
  guide_authority_and_charges throughDealer

theorem guide_does_not_restore_repealed_presumption :
    mobileValuation throughDealer = some ⟨some 9147000,50000,3000,true,false⟩ ∧
    mobileValuation {throughDealer with saleMethod := .other, currentApprovedGuide := none} =
      some ⟨none,50000,3000,true,false⟩ ∧
    mobileValuation {throughDealer with purchaseDocumentsSupportPrice := false} = none := by decide +kernel

theorem fees_not_embedded_in_guide :
    let h := { throughDealer with
      allConsiderationIncludingLocationAccessoriesAndDocumentation := 10100
      separateEscrowIncluded := 200
      separateRegistrationIncluded := 0
      currentApprovedGuide := some (.modelAndManufacturer 10000) }
    quotedAmount h = some 10000 ∧
    quotedAmount {h with currentApprovedGuide := some (.modelOrManufacturerMissing 10300)} =
      some 9900 := by decide +kernel

end TaxLaw.CheckCorporate
