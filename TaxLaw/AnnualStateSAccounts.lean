import TaxLaw.StateSElections

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open SubSLaw

/-- All deductions in changes exclude the one rental loss in realty and the
    S-period loss carry. The latter is supplied after statutory suspension. -/
structure SStateBasis where
  changes : Changes
  realty : RentalFilter
  losses : Carry
  ordinary : OrdinaryS
  inventory : StockGoods
  deriving Repr, ToJson, FromJson

def sRentalLoss (x : SStateBasis) :=
  rental { x.realty with modifiedIncome := (changeIncome x.changes).2.toNat }

def fromStateSBooks (x : SStateBasis) :=
  let net := (changeIncome x.changes).1 - (sRentalLoss x).deducted
  ordinaryS true { x.ordinary with income := net - x.losses.priorSAllowedHere }

def ordinarySRows (x : SStateBasis) : List Finding :=
  let p := x.ordinary
  let rateTax := fromStateSBooks x
  let i := installments true x.inventory
  let loss := sRentalLoss x
  let carry := lossesInS true x.losses
  let liable := rateTax.1 > 0
  [instructionIf true "Omit §1363(a) for the state entity tax.",
   amountIf true rateTax.2.2,
   ratioIf liable 150 10000,
   ratioIf (liable && p.financial) rateTax.1 10000,
   balanceIf (p.status == .franchise) (California.Enterprise.minimum p.status),
   amountIf liable carry.2.1,
   amountIf (x.losses.priorC > 0) carry.1,
   instructionIf true "Determine §1366 items independently of entity loss carryovers.",
   amountIf true carry.2.2.2.1 ++ instructionIf true "Apply §17276(b) to the entire owner loss.",
   amountIf liable (p.deductionWhenBIGTaxImposed + p.deductionWhenExcessTaxImposed),
   amountIf liable rateTax.2.1,
   amountIf liable x.changes.depreciationAmortizationPart10,
   amountIf liable (loss.riskDeferred + x.changes.afterIndividualRiskTestDeferred),
   amountIf liable loss.passiveDeferred ++ amountIf liable loss.deducted ++
     instructionIf liable "Use individual passive restrictions with §469(h) closely held and personal service participation.",
   balanceIf liable (changeIncome x.changes).2,
   amountIf liable x.changes.badDebtReserve24348a2 ++ instructionIf liable "Add back the reserve deduction.",
   reviewIf i.isNone "Verify recapture and three unextended dates." ++
     centsIf i.isSome ((i.map (·.eachCents)).getD 0) ++
     instructionIf (i.any (·.interestUnder == 19101)) "Use §19101 for interest.",
   instructionIf (i.any (·.excludedFromStateEstimates)) "Exclude LIFO recapture tax under §§19023 and 19142."]

def stateSRentalTrial (financial : Bool) : SStateBasis :=
  ⟨⟨129000,8000,5000,5000,5000,3000,0⟩, ⟨28000,24000,true,true,0⟩,
   ⟨60000,2500,0,0,false⟩, ⟨financial,.franchise,true,0,0,0⟩, SubSLaw.closingStock⟩

theorem active_s_rental_changes_entity_tax :
    (sRentalLoss (stateSRentalTrial false)).deducted = 2500 ∧
    fromStateSBooks (stateSRentalTrial false) = (150,135000,2025) ∧
    fromStateSBooks (stateSRentalTrial true) = (350,135000,4725) := by decide +kernel

abbrev StateKOneItem := ReportItem × SmallFirm.Basis × Deferred
def sKOneRows (x : StateKOneItem) : List Finding :=
  let m := move x.2.1
  let w := inLaterYear x.2.2
  [countIf x.1.earlierFinalYearByDeathOrTrustEstateTermination.isSome (onOwner x.1).year,
   reviewIf m.isNone "Check principal and debt basis." ++
     optionalAmount (m.map (fun r => x.2.1.distribution.money - r.dividend - r.distributionCapitalGain)) ++
     optionalAmount (m.map (·.closingStock)) ++ optionalAmount (m.map (·.basisAllowed)),
   amountIf x.2.2.endOfEligibleWindow w.asOfWindowEnd ++
     amountIf x.2.2.endOfEligibleWindow w.riskWindowCeiling]

def stateOwnerItems : StateKOneItem := (finalReport, SmallFirm.creditNote 2000 false, formerS)

abbrev CreditAndSpecialS := CompanyCredit × SpecialItem
def stateSThirds (p : CreditAndSpecialS) : List Finding :=
  let q := p.1
  let v := third q
  let f := fun (project : Portions → Nat) => shareIf v.isSome ((v.map project).getD 0) 3
  let i := shareSpecial true p.2
  let part := fun b => shareIf (i.any (·.1 == b)) ((i.map (·.2.2.1)).getD 0)
    ((i.map (·.2.2.2)).getD 1)
  [f (·.appliedThirds) ++ reviewIf v.isNone "Verify deductions for risk and passive activities.",
   shareIf v.isSome (notYetReduced q) 3,
   f (·.remainingThirds) ++ instructionIf v.isSome "Carry the allowable unused portion forward only.",
   f (·.disallowedThirds),
   amountIf v.isSome q.priorCTotalInFirstSYear ++ instructionIf v.isSome "Apply the one-third reduction once, including C credits in the first S year.",
   amountIf v.isSome (q.removedForRisk + q.removedForPassive),
   optionalAmount (v.map (·.sentCompanyCredit)),
   optionalAmount (v.map (·.separatelyComputedIndividual)),
   amountIf i.isSome (memberCharge true p.2) ++ reviewIf i.isNone "Verify the amounts giving rise to tax.",
   part true ++ instructionIf (i.any (·.1)) s!"Built-in gain tax creates a loss of character {p.2.sameCharacter}.",
   part false ++ instructionIf (i.any (!·.1)) s!"Excess tax reduces {p.2.sameCharacter} income."]

def creditWhenS (builtIn : Bool) : CreditAndSpecialS := (newCredits,taxByKind builtIn)
end TaxLaw.CorporateEarningsLaw
