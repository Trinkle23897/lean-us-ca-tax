import TaxLaw.SmallNonlifeElection

namespace TaxLaw.CorporateEarningsLaw
open Lean (ToJson FromJson)

-- A homogeneous premium ledger. Title reserves are present values
-- under the statutory recognition patterns for the years of receipt.
inductive EarnedBasis where
  | ordinary | life816b1b | eligibleSecuritiesOverFive | health833
  | reciprocalNet (costOpen costClose : Nat)
  | title (pvOpenCents pvCloseCents : Nat)
  | mutualRefundable (returnedOrCredited : Nat)
  | perpetualMutualFire (excludedSingleDeposits : Nat)
  deriving Repr, DecidableEq, ToJson, FromJson
def earningPct : EarnedBasis → Nat
  | .health833 | .life816b1b => 100
  | .eligibleSecuritiesOverFive => 90
  | .title .. => 0
  | _ => 80
def pvTitle : EarnedBasis → Option (Nat × Nat)
  | .title a b => some (a,b)
  | _ => none
def mutualRefund : EarnedBasis → Option Nat
  | .mutualRefundable a => some a
  | _ => none
def reciprocalAcquisition : EarnedBasis → Option (Nat × Nat)
  | .reciprocalNet a b => some (a,b)
  | _ => none
def singleDeposits : EarnedBasis → Option Nat
  | .perpetualMutualFire a => some a
  | _ => none
def earnedNonlife (p : Insurers.PropertyBook) (method : EarnedBasis) :=
  let (openCost,closeCost) := (reciprocalAcquisition method).getD (0,0)
  let fallback := (earningPct method*(p.unearnedOpen+openCost),earningPct method*(p.unearnedClose+closeCost))
  let (op,cl) := (pvTitle method).getD fallback
  100*(Insurers.written p:Int) + op - cl
def extraFireInclusion (method : EarnedBasis) (earnedCents : Nat) :=
  ((mutualRefund method).map (fun back => (2*(earnedCents-100*back)+50)/100)).getD 0

def additionalPremiumRows (ok : Bool) (p : Insurers.PropertyBook) (method : EarnedBasis)
    (delayedFirstRegular : Option (Nat × Nat)) : List Finding :=
  let life := ok && method == .life816b1b
  let defaultDebt := ok && method == .eligibleSecuritiesOverFive
  let late := ok && delayedFirstRegular.isSome
  let recCosts := reciprocalAcquisition method
  let recp := ok && recCosts.isSome
  let title := ok && (pvTitle method).isSome
  let t := instructionIf title
  let history := instructionIf late
  let (start,amount) := delayedFirstRegular.getD (1987,0)
  let (op,cl) := (pvTitle method).getD (0,0)
  [ratioIf life 100 100,
   instructionIf defaultDebt "Principal or interest default insurance on §165(g)(2)(C) securities maturing after five years.",
   ratioIf defaultDebt 90 100,ratioIf (defaultDebt && late) 1 60,
   instructionIf ok "Accelerate remaining transition items before historic cessation, except §381(c)(22).",
   instructionIf ok "Omit transition for qualifying previously untaxed companies.",
   instructionIf ok "Former §821(c) years qualify.",instructionIf ok "Exempt §501(c) years qualify.",
   history "Deferred §832(b)(4)(C) applies.",
   history "First post-1986 year under §831(b) or §501 exemption.",
   history "A pre-1987 year was taxed under former §821(a) or §831(a).",
   countIf late start ++ centsIf late amount,
   instructionIf recp "State law requires net unearned reserves.",
   amountIf recp ((recCosts.getD (0,0)).1) ++ amountIf recp ((recCosts.getD (0,0)).2),
   instructionIf (recp && late) "Reflect the reserve difference in the certified transition amount.",
   instructionIf (recp && late) "Start with historical reserve as reported.",
   instructionIf (recp && late) "Compare with 80% of reserve plus acquisition costs.",
   t "Title insurance.",centsIf title op ++ centsIf title cl,t "Omit §832(b)(4)(C).",
   centsIf title cl,amountIf title p.unearnedClose,t "Apply the interest rate for the year of receipt.",
   t "Use the statutory recognition pattern.",t "Value by receipt year.",
   amountIf title p.unearnedClose,t "Determine the annual rate under §846(c)(2).",
   t "Apply the statutory pattern.",t "Use the pattern in force in the receipt year.",
   t "Use the pattern applicable to this taxpayer.",t "Assume mid-year receipt."]

theorem ordinary_premium_formula (p : Insurers.PropertyBook) :
    earnedNonlife p .ordinary = Insurers.premiumEarned p false ∧
    earnedNonlife p .health833 = Insurers.premiumEarned p true := by
  simp [earnedNonlife,earningPct,pvTitle,reciprocalAcquisition,Insurers.premiumEarned]
  omega
end TaxLaw.CorporateEarningsLaw
