import TaxLaw.CompanyBusinessTests
import TaxLaw.DealerAndTraderElections

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Accounts

inductive MarkAssetClass where
  | stock | widelyHeldInterest | debt | notional | derivative | positionHedge | activeCommodity
  deriving Repr, ToJson, FromJson, DecidableEq

inductive DealerExclusion where
  | investment | debt | hedge | outsideTrading | none
  deriving Repr, ToJson, FromJson, DecidableEq

/-- One period with one character. The optional pre-close sale amount is
    allocated to this period after historic tax basis adjustments. -/
structure DealerPeriod where
  holding : Holding
  kind : MarkAssetClass
  exception : DealerExclusion := .none
  contract1256a : Bool := false
  continuousNonfinancialCustomerPaper : Bool := false
  inventoryOverrideByReg : Bool := false
  dealerExceptionDisplacedByReg : Bool := false
  hedgeIdentified : Bool := true
  unusedEarlierMarkGains : Nat := 0
  connectedPeriod : Bool := true
  restriction1236b : Bool := false
  recognizedOnSale : Option Int := none
  deriving Repr, ToJson, FromJson

def tradingCommodity (h : Holding) := h.participant == .traderCommodity || h.participant == .dealerCommodity
def customerDealer (h : Holding) := h.participant == .dealerSecurity || h.participant == .dealerCommodity

def excludedReceivable (x : DealerPeriod) :=
  x.kind == .debt && x.continuousNonfinancialCustomerPaper && !x.inventoryOverrideByReg

def periodHolding (x : DealerPeriod) : Holding :=
  let h := x.holding
  let eligible := match x.kind with
    | .notional | .positionHedge => true
    | .activeCommodity => tradingCommodity h
    | .derivative => tradingCommodity h || !x.contract1256a
    | _ => !tradingCommodity h && !excludedReceivable x
  let dealer := customerDealer h
  let exception := if dealer then !x.dealerExceptionDisplacedByReg &&
      x.exception != .none && x.exception != .outsideTrading
    else x.exception == .outsideTrading
  { h with
    eligibleSecurityOrCommodity := h.eligibleSecurityOrCommodity && eligible,
    dealerExceptionOrUnconnectedTrade := exception }

structure PeriodMark where
  applied : Bool
  improper : Bool
  delta : Int
  recognized : Int
  deferred : Nat
  book : Int
  ordinary : Bool
  deriving Repr, DecidableEq, ToJson

def valuationPeriod (ca : Bool) (x : DealerPeriod) : Option PeriodMark := do
  let h := periodHolding x
  guard (h.rolesOrdinaryAndYearEndHeldVerified && (h.valueWhenExceptionEnded.isNone || identified h) &&
    (!h.stockInTrade || (customerDealer h && !identified h)))
  let improper := (h.identifiedTimely && !h.dealerExceptionOrUnconnectedTrade) ||
    (x.kind == .positionHedge && !x.hedgeIdentified)
  let r := market ca h
  let applied := r.marked && x.recognizedOnSale.isNone
  let delta := if applied then r.current else 0
  let recognized := if improper then max delta (-(x.unusedEarlierMarkGains : Int)) else delta
  let book := (if ca then h.costCA else h.costUS) + recognized
  guard (book >= 0)
  let ordinary := r.marked && !improper && x.connectedPeriod && !x.restriction1236b &&
    x.exception != .hedge
  return ⟨applied,improper,delta,recognized,(recognized-delta).toNat,book,ordinary⟩

def securitiesUnder475 (x : DealerPeriod) : List Finding :=
  let rule := instructionIf true
  let h := periodHolding x
  let kind := x.kind
  let dealer := customerDealer h
  let commodity := tradingCommodity h
  let trader := !dealer && h.participant != .investor
  let receivable := excludedReceivable x
  let r := valuationPeriod false x
  let z := r.getD ⟨false,false,0,0,0,0,false⟩
  let mark := z.applied
  let disposed := r.isSome && x.recognizedOnSale.isSome
  let excepted := identified h && h.valueWhenExceptionEnded.isNone
  [reviewIf r.isNone "Check roles, basis and periods." ++
   instructionIf (dealer && mark) "Dealer subject to mark-to-market.",
   amountIf (dealer && mark && h.stockInTrade) h.marketAtClose,
   instructionIf (dealer && mark && !h.stockInTrade) "Noninventory position held at close.",
   balanceIf (dealer && mark && !h.stockInTrade) z.delta,
   balanceIf (dealer && mark) z.recognized,
   balanceIf (dealer && mark) z.book,
   instructionIf (dealer && excepted) "Qualified identified exclusion.",
   instructionIf (x.exception == .investment && excepted) "Investment.",
   instructionIf (x.exception == .debt && excepted) "Ordinary-course debt held other than for sale or obligation to acquire it.",
   instructionIf (x.exception == .hedge && excepted) "Except qualifying hedges.",
   instructionIf (x.exception == .hedge && excepted) "Hedge of unmarked security.",
   instructionIf (x.exception == .hedge && excepted) "Hedge of other position, income right or liability.",
   instructionIf x.dealerExceptionDisplacedByReg "Apply dealer capacity restrictions.",
   instructionIf h.identifiedTimely "Exception timely recorded by acquisition, origination or entry day or prescribed time.",
   optionalAmount h.valueWhenExceptionEnded ++ instructionIf h.valueWhenExceptionEnded.isSome "Mark only changes after cessation.",
   instructionIf x.dealerExceptionDisplacedByReg "Apply limitations on investment classification of notional contracts and derivatives.",
   rule "Definitions.",
   instructionIf (h.participant == .dealerSecurity) "Dealer in securities.",
   rule "Regular purchases from or sales to customers.",
   rule "Regular customer offers to enter, assume, offset, assign or terminate.",
   instructionIf (h.eligibleSecurityOrCommodity && !commodity) "Eligible security.",
   instructionIf (kind == .stock) "Corporate stock.",
   instructionIf (kind == .widelyHeldInterest) "Widely held or publicly traded partnership or trust interest.",
   instructionIf (kind == .debt) "Evidence of debt.",
   instructionIf (kind == .notional && !commodity) "Interest, currency or equity notional contract.",
   instructionIf (kind == .derivative && !commodity) "Interest or derivative in securities or currency.",
   instructionIf (kind == .positionHedge && !commodity) "Residual hedge position.",
   instructionIf (kind == .positionHedge && !commodity) "Otherwise outside enumeration.",
   instructionIf (kind == .positionHedge && !commodity) "Hedges enumerated security.",
   instructionIf (kind == .positionHedge && !commodity) "Identify in dealer books by acquisition or entry day close or prescribed time.",
   instructionIf (kind == .derivative && !commodity && x.contract1256a) "Exclude §1256(a) contract from derivative class.",
   instructionIf (kind == .positionHedge && !commodity) "Hedge manages changes in price, rate or currency.",
   instructionIf receivable "Exclude nonfinancial customer paper.",
   instructionIf receivable "Customer paper conditions.",
   instructionIf receivable "Evidence of indebtedness.",
   instructionIf receivable "Nonfinancial sale or services by principally nonfinancial supplier.",
   instructionIf receivable "Continuous holding from issue by seller or §267(b) or §707(b) related party.",
   rule "Coordination.",
   instructionIf mark "Displace §§263(g),263A,1256(a). For recognized mark losses displace §1091 and apply §1092.",
   instructionIf z.improper "Identification penalty.",
   instructionIf (h.identifiedTimely && !h.dealerExceptionOrUnconnectedTrade) "Improper identification of exception.",
   instructionIf (kind == .positionHedge && !x.hedgeIdentified) "Missing hedge identification.",
   balanceIf (mark && z.improper) z.recognized ++ amountIf (mark && z.improper) z.deferred,
   instructionIf z.ordinary "Ordinary under §475(d)(3) subject to §1236(b).",
   balanceIf (mark && z.ordinary) z.recognized,
   instructionIf disposed "Test before-year-end disposition.",
   balanceIf disposed (x.recognizedOnSale.getD 0),
   instructionIf (disposed && z.ordinary) "Would be marked if retained.",
   balanceIf (disposed && z.ordinary) (x.recognizedOnSale.getD 0),
   instructionIf (!z.ordinary) "Carve out periods outside ordinary rule.",
   instructionIf (!z.ordinary) "Qualifying excluded hedge even if not identified.",
   instructionIf (!z.ordinary) "Unconnected period.",
   instructionIf (!z.ordinary) "Misidentification period.",
   instructionIf (h.participant == .dealerCommodity && h.validFederalElectionInTrade) "Apply same rules to commodity dealer by election.",
   instructionIf commodity "Definition for dealers and traders.",
   instructionIf (kind == .activeCommodity) "Actively traded under §1092.",
   instructionIf commodity "Commodity notional contract.",
   instructionIf commodity "Commodity derivative or interest including future, forward, option or short.",
   instructionIf commodity "Other position conditions.",
   instructionIf commodity "Outside preceding classes.",
   instructionIf commodity "Hedge of covered commodity.",
   instructionIf commodity "Clear identification by prescribed time.",
   instructionIf commodity "Elect without consent. Continue until revocation with consent.",
   instructionIf trader "Trading as business and valid election required.",
   balanceIf (mark && trader) z.delta,
   balanceIf (mark && trader) z.recognized,
   balanceIf (mark && trader) z.book,
   instructionIf trader "Excluded property.",
   instructionIf trader "Establish no connection to trading activity.",
   instructionIf trader "Identify by acquisition, origination or entry day or prescribed cutoff.",
   optionalAmount h.valueWhenExceptionEnded,
   instructionIf trader "Disregard ordinary-course marked securities under §1259 for unmarked positions.",
   instructionIf trader "Apply parallel limits and coordination. Ordinary character rule excepted for §§1402,7704.",
   instructionIf (h.participant == .traderCommodity) "Apply parallel commodity election.",
   instructionIf trader "Elect by trade without consent. Revoke only with consent.",
   rule "Treasury implementation.",
   rule "Prevent year-end transfers, related parties or other avoidance.",
   rule "Address hedges lacking specific assignment.",
   rule "Prevent customer-paper exception for inventory held by taxpayer or related party."]

def misidentifiedShare : DealerPeriod :=
  { holding := ⟨.dealerSecurity,false,false,true,true,false,none,false,50000,50000,30000,true⟩,
    kind := .stock, unusedEarlierMarkGains := 6000 }

def investmentJoinsTrading : DealerPeriod :=
  {holding := positionCase true true true, kind := .stock, exception := .outsideTrading}

theorem false_identification_limits_loss_and_basis_reduction :
    valuationPeriod false misidentifiedShare = some ⟨true,true,-20000,-6000,14000,44000,false⟩ := by decide +kernel

theorem marking_from_reclassification_preserves_embedded_difference :
    (valuationPeriod false investmentJoinsTrading).map (·.book) = some 77000 ∧
    (valuationPeriod true investmentJoinsTrading).map (·.book) = some 87000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
