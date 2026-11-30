import TaxLaw.MethodsForFarmsAndBusiness
import TaxLaw.MarketBooks

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EntityIncomeLaw AnnualTaxLaw

def ratableAdjustment (ok : Bool) (n : Int) (d : Nat) : Finding :=
  shareIf ok n.natAbs d ++ instructionIf (ok && n < 0) "Subtract this adjustment."

def methodCatchupRows (x : Accounts.Correction) : List Finding :=
  let v := correctiveAmounts true x
  let r := v.getD (0,0)
  [balanceIf v.isSome r.1 ++ countIf v.isSome r.2 ++
     reviewIf (x.differentMethod && v.isNone) "Establish the adjustment period.",
   instructionIf (x.revocationEligible && x.attributableToRevocation) "Omit the six-year §481(d) S-to-C rule."]

def oldBasisMethodRows (x : HistoricalAdjustment) : List Finding :=
  let v := fromSuspense x
  let ok := v.isSome
  let (sum,years) := v.getD (0,0)
  [instructionIf ok "Change following the elected final pre-1990 year.",
   instructionIf ok "Taxpayer initiated.",
   instructionIf ok "FTB consent granted.",
   balanceIf ok sum,amountIf ok x.suspenseAtClose,
   countIf ok years, ratableAdjustment (ok && years == 2) sum 2,
   ratableAdjustment (ok && years < 2) sum years]

def stateCompensationTiming (q : PayYear) : List Finding :=
  let v := correction2002 q
  let approved := v.any (·.changeDeemedInitiatedAndApproved)
  let amount := v.bind (·.exactShare)
  let a := amount.getD (0,1)
  [instructionIf (v.any (·.actualReceiptTestSatisfied)) "Actual receipt under §404(a)(11)." ++
    instructionIf (v.any (!·.actualReceiptTestSatisfied)) "Actual receipt required.",
   instructionIf approved "First taxable year beginning from 2002.",
   instructionIf approved "Taxpayer-initiated change.",
   instructionIf approved "FTB consent deemed.",
   ratableAdjustment amount.isSome a.1 a.2]

inductive MarketTransitionEvent where
  | none
  | dealer1997
  | elective1998
  | compelled2002
  deriving Repr, ToJson, FromJson, DecidableEq

structure StateMarkingYear where
  holding : Accounts.Holding
  taxYearBegins : Nat
  firstFederalElectionYear : Option Nat
  transition : MarketTransitionEvent
  periodsSinceFirst : Nat
  netAdjustment : Int
  deriving Repr, ToJson, FromJson

def stateMarkedHolding (s : StateMarkingYear) : Option Accounts.Mark := do
  let x := s.holding
  guard (s.taxYearBegins ≥ 1997 && x.rolesOrdinaryAndYearEndHeldVerified)
  guard (!x.validFederalElectionInTrade || s.firstFederalElectionYear.any (· ≤ s.taxYearBegins))
  let use := x.validFederalElectionInTrade && s.taxYearBegins ≥ 1998
  return Accounts.market true {x with validFederalElectionInTrade := use}

def sMarketTransition (co : Bool) (s : StateMarkingYear) : List Finding :=
  let x := s.holding
  let r := stateMarkedHolding s
  let rate := fun (k : MarketTransitionEvent) (first periods : Nat) =>
    ratableAdjustment (s.transition == k && s.taxYearBegins ≥ first && s.periodsSinceFirst < periods)
      s.netAdjustment periods
  let elected := r.isSome && x.validFederalElectionInTrade && s.taxYearBegins ≥ 1998
  let outcome := balanceIf (r.any (·.marked)) ((r.map (·.current)).getD 0) ++
    balanceIf (r.any (·.marked)) ((r.map (·.newBook)).getD 0) ++
    reviewIf r.isNone "Verify the election year, status and holding."
  let pair := fun (p : Accounts.Participant) =>
    [instructionIf (elected && x.participant == p) "Federal §475 election binds this trade in California.",
     instructionIf (x.participant == p && !x.validFederalElectionInTrade) "State-only election barred."]
  let link := pair .dealerCommodity ++ pair .traderSecurity ++ pair .traderCommodity ++
    [instructionIf (elected && s.firstFederalElectionYear.any (· < 1998)) "Effective for the first year beginning from 1998.",
     instructionIf (elected && x.identifiedTimely) "Accept timely federal identification." ++ rate .elective1998 1998 4]
  let required := s.transition == .compelled2002
  let change :=
    [instructionIf required "1998 Reform Act §7003 requires a change.",
     instructionIf required "Taxpayer initiated.",instructionIf required "FTB consent granted.",
     instructionIf required "First required change year begins from 2002.",rate .compelled2002 2002 3]
  let dealer := rate .dealer1997 1997 5
  if co then [outcome,dealer] ++ link ++ change else [dealer ++ outcome] ++ change ++ link

def markFromStateBasis (federal : Bool) : StateMarkingYear :=
  ⟨Accounts.positionCase federal false false,2025,if federal then some 2020 else none,.none,0,0⟩

theorem no_local_mark_election :
    (stateMarkedHolding (markFromStateBasis false)).map (·.current) = some 0 ∧
    (stateMarkedHolding (markFromStateBasis true)).map (·.current) = some 22000 ∧
    (Accounts.market false (markFromStateBasis true).holding).current = 32000 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
