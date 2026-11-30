import TaxLaw.MarketEntries
import TaxLaw.AuthorizedWager

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

inductive GamingRelief where
  | none | licensedParimutuel | coveredCoin | stateOfferedAndAccepted
  | conductedInPresence | exemptDrawing
  deriving Repr, BEq, ToJson, FromJson
structure WagerYear where
  wager : SpecialExcise.Gaming
  firstBusinessMonth : Nat
  relief : GamingRelief := .none
  receivingAgent : Bool := false
  principalRegistered : Bool := false
  otherAnnualTaxableBusiness : Bool := false
  onlyAuthorizedAcrossYear : Bool := false
  partnership : Bool := false
  supplementRequested : Bool := false
  specialPaidCents : Nat := 0
  registeredDeathOrMoveWithinPaidTerm : Bool := false
  requestedIRSRecord : Bool := false
  committeeUnder6103f : Bool := false
  forCodeAdministration : Bool := false
  criminalUseOfTaxpayerPaper : Bool := false
  criminalOffensePredatesEnactment : Bool := false
  deriving Repr, ToJson, FromJson

def typedWager (x : WagerYear) : SpecialExcise.Gaming :=
  {x.wager with
    excludedLottery := x.wager.excludedLottery ||
      x.relief == .conductedInPresence || x.relief == .exemptDrawing
    parimutuelLicenseSpecifiedCoinOrQualifyingState :=
      x.wager.parimutuelLicenseSpecifiedCoinOrQualifyingState ||
        [GamingRelief.licensedParimutuel,.coveredCoin,.stateOfferedAndAccepted].contains x.relief}

structure GamingBill where
  underlyingTaxCents : Nat
  personalWagerTaxCents : Nat
  register : Bool
  annualSpecialDollars : Nat
  proratedCents : Nat
  specialTaxPaid : Bool
  deriving Repr, DecidableEq, ToJson

def issueOccupation (x : WagerYear) : GamingBill :=
  let w := typedWager x
  let subject := SpecialExcise.wagerTax w
  let register := subject || x.otherAnnualTaxableBusiness
  let annual := SpecialExcise.rateYear register (x.onlyAuthorizedAcrossYear && (!subject || w.legalWhereAccepted))
  let due := if x.registeredDeathOrMoveWithinPaidTerm then 0
    else (100*annual*SpecialExcise.monthCount x.firstBusinessMonth+6)/12
  let underlying := (SpecialExcise.wager400 w+200)/400
  ⟨underlying,if x.receivingAgent && x.principalRegistered then 0 else underlying,
    register,annual,due,decide (x.specialPaidCents ≥ due)⟩
def assessedGaming (x : WagerYear) : Option GamingBill := do
  guard (1 ≤ x.firstBusinessMonth && x.firstBusinessMonth ≤ 12 &&
    x.wager.establishedSeparateTaxCents ≤ x.wager.chargesIncludingIncidentalCents)
  return issueOccupation x

def wagerBaseRows (x : WagerYear) : TradeRows :=
  let t := typedWager x
  let charge := SpecialExcise.wager400 t
  let due (b : Bool) := ratioIf (b && SpecialExcise.wagerTax t) charge 40000
  [[due t.legalWhereAccepted],
   [due (!t.legalWhereAccepted)],
   [ratioIf (SpecialExcise.wagerTax t) (t.chargesIncludingIncidentalCents-t.establishedSeparateTaxCents : Nat) 100],
   [due (!x.receivingAgent || !x.principalRegistered)]]

def wagerExemptRows (x : WagerYear) : TradeRows :=
  let except (k : GamingRelief) := valueIf (x.relief == k) 0
  [[valueIf (typedWager x).parimutuelLicenseSpecifiedCoinOrQualifyingState 0],
   [except .licensedParimutuel],
   [except .coveredCoin],
   [except .stateOfferedAndAccepted]]

def wagerLocationRows (x : WagerYear) : TradeRows :=
  let w := typedWager x
  let placed := w.placedFromUSWithUSCitizenOrResident
  [[traceIf (SpecialExcise.withinUS w) "United States nexus"],
   [traceIf w.acceptedUS "Accepted here"],
   [traceIf placed "Domestic bettor"],
   [traceIf (placed && w.event == .businessSportsOrContest) "US citizen or resident counterparty"],
   [traceIf (placed && (w.event == .profitLottery || w.event == .sportsPoolForProfit)) "US citizen or resident operator"]]

def occupationTaxRows (x : WagerYear) : TradeRows :=
  let bill := issueOccupation x
  let legal := x.onlyAuthorizedAcrossYear && x.wager.legalWhereAccepted
  [[ratioIf bill.register bill.annualSpecialDollars 1],
   [valueIf (bill.register && legal) 50],
   [valueIf (bill.register && legal && !x.receivingAgent) 50],
   [valueIf (bill.register && legal && x.receivingAgent) 50]]

def occupationRegistrationRows (x : WagerYear) : TradeRows :=
  let registers := (issueOccupation x).register
  let require (b : Bool) (s : String) := traceIf (b && registers) s
  [[require true "Name and residence"],
   [require true "Name and residence"],
   [require (!x.receivingAgent || !x.principalRegistered) "Business locations and agents"],
   [require x.receivingAgent "Name and residence of each principal"],
   [require x.partnership "Members individually"],
   [require x.supplementRequested "Provide supplemental information"]]

def wagerClassRows (x : WagerYear) : TradeRows :=
  let t := typedWager x
  let scope (k : SpecialExcise.Event) := traceIf (SpecialExcise.wagerType t && t.event == k) "Wager"
  List.flatten
    [[[traceIf (SpecialExcise.wagerType t) "Within wagering tax"],
      [traceIf (SpecialExcise.wagerType t) "Within wagering tax"],
      [scope .businessSportsOrContest],
      [scope .sportsPoolForProfit],
      [scope .profitLottery],
      [scope .profitLottery]],
     List.replicate 4 [valueIf (t.event == .profitLottery && x.relief == .conductedInPresence) 0],
     [[valueIf (t.event == .profitLottery && x.relief == .exemptDrawing) 0]]]

def wagerPrivacyRows (x : WagerYear) : TradeRows :=
  let officer := x.requestedIRSRecord && !x.committeeUnder6103f
  let allowed := x.forCodeAdministration
  let refuse := traceIf (officer && !allowed) "Disclosure prohibited"
  let criminal := traceIf (!allowed && x.criminalUseOfTaxpayerPaper) "Taxpayer's papers or fruits inadmissible"
  List.flatten
    [List.replicate 4 [refuse],
     [[traceIf (officer && allowed) "Code administration only"],
      [traceIf (officer && allowed) "Code administration only"],
      [traceIf x.criminalOffensePredatesEnactment "No use in prosecution for preceding offense"]],
     List.replicate 5 [criminal],
     [[traceIf x.committeeUnder6103f "Committee access subject to 6103(f)"]]]

def commencementPaymentRows (x : WagerYear) : TradeRows :=

  [[traceIf ((issueOccupation x).register && !(issueOccupation x).specialTaxPaid) "Prepay special tax before business"],
   [ratioIf true (issueOccupation x).proratedCents 100]]

def successorLicenseRows (x : WagerYear) : TradeRows :=

  [[valueIf x.registeredDeathOrMoveWithinPaidTerm 0],
   [traceIf (issueOccupation x).register "Registration under 4412"]]


def newBookmaker (legal : Bool) : WagerYear :=
  {wager := ⟨.businessSportsOrContest,false,false,true,false,legal,40000,0⟩,
   firstBusinessMonth := 1, onlyAuthorizedAcrossYear := legal}
theorem new_business_partial_period :
    assessedGaming (newBookmaker true) = some ⟨100,100,true,50,2500,false⟩ ∧
    assessedGaming (newBookmaker false) = some ⟨800,800,true,500,25000,false⟩ := by decide +kernel
theorem registered_principal_still_requires_agent :
    assessedGaming {newBookmaker true with receivingAgent := true,principalRegistered := true} =
      some ⟨100,0,true,50,2500,false⟩ := by decide +kernel

def gamingRegimeCalcRule (k : String) (x : WagerYear) : Option (Resolution GamingBill) := do
  guard (["US:4401","US:4402","US:4404","US:4411","US:4412","US:4421","US:4424","US:4901","US:4905"].contains k)
  let r ← assessedGaming x
  return .onlyWhen true r r

theorem gamingRegimeCalc_exact (k : String) (x : WagerYear) (r : GamingBill) :
    resolve (gamingRegimeCalcRule k) x = some r ↔ permits (gamingRegimeCalcRule k) x r :=
  prescribed_effect _ _ _

inductive GamingIssue where
  | wagerBase (facts : WagerYear)
  | wagerExempt (facts : WagerYear)
  | wagerLocation (facts : WagerYear)
  | occupationTax (facts : WagerYear)
  | occupationRegistration (facts : WagerYear)
  | wagerClass (facts : WagerYear)
  | wagerPrivacy (facts : WagerYear)
  | commencementPayment (facts : WagerYear)
  | successorLicense (facts : WagerYear)
  deriving Repr, ToJson, FromJson

def gamingRegimePlan : GamingIssue → Plan TradeEffect
  | .wagerBase x => ⟨"US:4401",wagerBaseRows x⟩
  | .wagerExempt x => ⟨"US:4402",wagerExemptRows x⟩
  | .wagerLocation x => ⟨"US:4404",wagerLocationRows x⟩
  | .occupationTax x => ⟨"US:4411",occupationTaxRows x⟩
  | .occupationRegistration x => ⟨"US:4412",occupationRegistrationRows x⟩
  | .wagerClass x => ⟨"US:4421",wagerClassRows x⟩
  | .wagerPrivacy x => ⟨"US:4424",wagerPrivacyRows x⟩
  | .commencementPayment x => ⟨"US:4901",commencementPaymentRows x⟩
  | .successorLicense x => ⟨"US:4905",successorLicenseRows x⟩

abbrev gamingRegimeRule := readPlan gamingRegimePlan
theorem gamingRegime_cases (k : String) (x : GamingIssue) (v : Judgments TradeEffect) :
    resolve (gamingRegimeRule k) x = some v ↔ permits (gamingRegimeRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
