import TaxLaw.SourceReading
import California.Enterprise

namespace TaxLaw.Related
open Lean SourceReading
open California.Enterprise (Factor)

inductive Kin where
  | sibling | halfSibling | spouse | ancestor | descendant | collateralOrOther
  deriving Repr, DecidableEq, FromJson, ToJson
def family (k : Kin) := k != .collateralOrOther
def majority (f : Factor) := 2*f.here > f.total && f.here ≤ f.total
inductive Attribution where | direct | entity | family | partner
  deriving DecidableEq
def mayPassAgain (fromStock : Attribution) := fromStock == .direct || fromStock == .entity
def fromPartner (hasStockApartFromFamily : Bool) (origin : Attribution) :=
  hasStockApartFromFamily && mayPassAgain origin

inductive Link where
  | relatives (kin : Kin)
  | personOrTrustToCorp (after267c : Factor)
  | group (discInvolved : Bool)
  | trust (sameGrantorOrTrustForListedPair : Bool)
  | controlled501
  | corpPartnership (stock capital profits : Factor)
  | commonSAndSOrC (stock1 stock2 : Factor)
  | executorBeneficiary (satisfyingPecuniaryBequest : Bool)

def covered (forSale : Bool) : Link → Bool
  | .relatives k => family k
  | .personOrTrustToCorp value => majority value
  | .group disc => !disc || !forSale
  | .trust same => same
  | .controlled501 => true
  | .corpPartnership stock cap profits => majority stock && (majority cap || majority profits)
  | .commonSAndSOrC a b => majority a && majority b
  | .executorBeneficiary pay => !pay

structure Transfer where
  loss : Nat
  links : List Link
  liquidation : Bool
  section1041a : Bool
  forexLoanReliefUnderRegulation : Bool
  bothDealerPropertyOrdinaryForeignExceptionAllowed : Bool
  redeemableRICOnDemandByRICExceptionAllowed : Bool

def groupLoss (x : Transfer) :=
  x.links.any (fun r => match r with | .group false => true | _ => false)
def inventoryLink (x : Transfer) :=
  groupLoss x || x.links.any (fun r => match r with | .corpPartnership .. => covered true r | _ => false)
def exempt (x : Transfer) :=
  x.liquidation || x.section1041a || x.redeemableRICOnDemandByRICExceptionAllowed ||
  (groupLoss x && x.forexLoanReliefUnderRegulation) ||
  (inventoryLink x && x.bothDealerPropertyOrdinaryForeignExceptionAllowed)

inductive Loss where
  | otherRules | denied (amount : Nat) | deferred (amount : Nat)
  deriving Repr, DecidableEq, ToJson

def ordinary (x : Transfer) : Loss :=
  if groupLoss x then .deferred x.loss else if x.links.any (covered true) then .denied x.loss else .otherRules
def lossRule (x : Transfer) := if exempt x then Loss.otherRules else ordinary x

def subsequentGain (gain allocableWouldOffset1or11 : Nat) (wash1091 : Bool) : Loss → Nat
  | .denied loss => if wash1091 then gain else gain - min loss allocableWouldOffset1or11
  | _ => gain
def matchDay (linksAtClose : List Link) (employeeOwnerPSC payeeCash : Bool) (normal : Nat) (included : Option Nat) :=
  if payeeCash && (employeeOwnerPSC || linksAtClose.any (covered false)) then included.map (max normal)
  else some normal

def lossBetween : Article "US:267" :=
  ⟨checked (fun _ => true) exempt ordinary (fun _ => .otherRules) lossRule (fun _ _ => rfl)⟩

theorem no_two_offsets (gain allocable loss : Nat) :
    subsequentGain gain allocable true (.denied loss) = gain ∧
    subsequentGain gain allocable false (.deferred loss) = gain := ⟨rfl,rfl⟩

theorem liquidation (t : Transfer) :
    lossRule {t with liquidation := true} = .otherRules ∧
    lossRule {t with section1041a := true} = .otherRules := by simp [lossRule,exempt]

end TaxLaw.Related
