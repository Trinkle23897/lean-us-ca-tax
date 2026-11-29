import TaxLaw.PassiveNet

namespace TaxLaw.Passive
open Lean

structure Former where
  useLossHere : Nat
  previousLossPassive : Nat
  taxableNonpassive : Int
  useCreditHere : Nat
  previousCreditPassive : Nat
  deriving DecidableEq, Repr, ToJson

def former (now : Int) (previousLoss regularTaxHereAfterLoss previousCredit : Nat) : Former :=
  let used := min now.toNat previousLoss
  let allowed := min regularTaxHereAfterLoss previousCredit
  ⟨used,previousLoss-used,now-used,allowed,previousCredit-allowed⟩

theorem former_income_first (now : Int) (old tax cr : Nat) :
    let r := former now old tax cr
    r.taxableNonpassive+r.useLossHere = now ∧ r.useLossHere+r.previousLossPassive = old ∧
      (now ≤ 0 → r.previousLossPassive = old) ∧
      r.useCreditHere+r.previousCreditPassive = cr := by simp only [former]; omega

def nonpassiveWorking (unlimitedLiability everNonpassiveLossOnPropertyOrPredecessor : Bool)
    (netResult : Int) :=
  unlimitedLiability || (everNonpassiveLossOnPropertyOrPredecessor && netResult > 0)

def laterOilCredit (onceActiveLoss : Bool) (eligibleCoincident liabilityHere : Nat) :=
  if onceActiveLoss then min eligibleCoincident liabilityHere else 0

/-- §469(k). On a continuing public partnership all losses
    including prior carry are offset ONLY against income from that
    PTP. Net positive excess is nonpassive, and in special MAGI. -/
def ptpPool (allIncome currentAndOldLoss : Nat) :=
  (allIncome-currentAndOldLoss,currentAndOldLoss-allIncome)

theorem one_issuer (income loss : Nat) :
    let p := ptpPool income loss
    (p.1:Int)-p.2 = (income:Int)-loss ∧ (p.1 = 0 ∨ p.2 = 0) := by
  simp only [ptpPool]; omega

inductive Mode where
  | taxable (allGainLossRecognized : Bool) (related267or707 : Bool) (laterQualifyingUnrelatedSale : Bool)
  | installment (unrelated : Bool) (totalGrossProfit knownBefore yearRecognized : Nat)
  | death (successorBasis : Nat)
  | gift
  | trustEstateDistribution
  deriving Repr, ToJson, FromJson

structure Exit where
  mode : Mode
  /-- Passive or formerly passive. No ordinary release on partial
      dispositions or on a single property inside a retained PTP. -/
  passiveNowOrEarlier : Bool
  entireInterest : Bool
  publiclyTraded : Bool
  entirePartnershipInterest : Bool
  adjustedBasisBeforeTransfer : Nat
  /-- For gifts and distributions: suspended loss allocable to
      exactly the transferred interest. No current loss is included.
      For installments: remaining overall loss under Pub. 925, already
      net of disposition results and prior use. -/
  currentPlusCarriedLoss : Nat
  dispositionNet : Int
  otherPassiveNet : Int
  priorIncomeRequiredByAntiavoidance : Nat
  unusedBasisReducingCredit : Nat
  electIncreaseForCredit : Bool
  deriving Repr, ToJson, FromJson

def wholeInterest (x : Exit) :=
  x.entireInterest && (!x.publiclyTraded || x.entirePartnershipInterest)

def restoration (x : Exit) := if x.electIncreaseForCredit then x.unusedBasisReducingCredit else 0

structure Release where
  nonpassiveExcess : Nat
  inPassiveNetting : Nat
  deferredForLaterInstallments : Nat
  neverDeductLoss : Nat
  increaseBasis : Nat
  neverUseCredit : Nat
  deriving DecidableEq, Repr, ToJson

/-- For §469(g)(1) the US amount uses the net loss of THIS
    activity, including disposition. State law enumerates activity
    loss plus disposition loss and nets gains of all activities
    without those losses. Anti-avoidance adjustments are inputs. -/
def divest (ca : Bool) (x : Exit) (loss : Nat) (saleNet : Int) :=
  let others := if x.publiclyTraded then 0 else x.otherPassiveNet
  let previous := x.priorIncomeRequiredByAntiavoidance
  let losses := loss+(-saleNet).toNat
  let passiveGains := if ca then (others+saleNet.toNat+previous).toNat
                      else (others+previous).toNat+saleNet.toNat
  (losses-passiveGains,min losses passiveGains)

def sold (ca : Bool) (x : Exit) (eligible keep lost basis credit : Nat) (netGain : Int) : Release :=
  let (a,b) := divest ca x eligible netGain
  ⟨a,b,keep,lost,basis,credit⟩

/-- None means no supported §469(g) release. It never means the
    underlying loss vanishes. 'inPassiveNetting' is an offset
    against passive gains, not an additional nonpassive loss. -/
def transfer (ca : Bool) (x : Exit) : Option Release :=
  if !x.passiveNowOrEarlier then none else
  let loss := x.currentPlusCarriedLoss
  match x.mode with
  | .gift | .trustEstateDistribution => some ⟨0,0,0,loss,loss,0⟩
  | .taxable recognized related later =>
    if !(wholeInterest x && recognized && (!related || later)) then none
    else
      let raised := restoration x
      some (sold ca x loss 0 0 raised raised (x.dispositionNet-raised))
  | .death successor =>
    if !wholeInterest x then none else
    let lost := min loss (successor-x.adjustedBasisBeforeTransfer)
    some (sold ca x (loss-lost) 0 lost 0 0 0)
  | .installment unrelated total earlier recognized =>
    -- Pub. 925 uses losses still unallowed and profit still
    -- unrecognized at the beginning of the year.
    let gross := total-earlier
    if !wholeInterest x || !unrelated || gross == 0 || gross < recognized ||
       x.dispositionNet != 0 || x.otherPassiveNet != 0 || restoration x != 0 then none else
    let portion := min loss ((loss*recognized+gross/2)/gross)
    some (sold ca x portion (loss-portion) 0 0 0 x.dispositionNet)

theorem unavailable_to_related (ca : Bool) (x : Exit) :
    transfer ca {x with mode := .taxable true true false} = none ∧
    transfer ca {x with mode := .taxable true false false,publiclyTraded := true,
                        entirePartnershipInterest := false} = none := by simp [transfer,wholeInterest]

theorem gift_basis_only (ca : Bool) (x : Exit) (applies : x.passiveNowOrEarlier) :
    transfer ca {x with mode := .gift} =
      some ⟨0,0,0,x.currentPlusCarriedLoss,x.currentPlusCarriedLoss,0⟩ := by simp [transfer,applies]

theorem death_offset (ca : Bool) (x : Exit) (next : Nat)
    (enough : x.adjustedBasisBeforeTransfer+x.currentPlusCarriedLoss ≤ next)
    (applies : x.passiveNowOrEarlier) (full : wholeInterest x) :
    transfer ca {x with mode := .death next} =
      some ⟨0,0,0,x.currentPlusCarriedLoss,0,0⟩ := by
  have all : min x.currentPlusCarriedLoss (next-x.adjustedBasisBeforeTransfer) = x.currentPlusCarriedLoss := by omega
  simp [transfer,applies,all,sold,divest]
  exact full

structure BothExit where
  us : Option Release
  state : Option Release
  deriving DecidableEq, Repr, ToJson

def compareExit (p : Exit) : BothExit := ⟨transfer false p,transfer true p⟩

def caseExit (how : Mode) : Exit :=
  ⟨how,true,true,false,false,40000,30000,0,5000,0,0,false⟩

def installment (second : Bool) : Exit :=
  {caseExit (.installment true 10000 (if second then 2000 else 0) 2000) with
    currentPlusCarriedLoss := if second then 24000 else 30000, otherPassiveNet := 0}

theorem installment_remainder :
    transfer false (installment false) = some ⟨6000,0,24000,0,0,0⟩ ∧
    transfer false (installment true) = some ⟨6000,0,18000,0,0,0⟩ := by decide +kernel

end TaxLaw.Passive
