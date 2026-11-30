import TaxLaw.IssuerTaxWithPayments

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (clause)

inductive DepositPeriod where
  | first | second | third | fourth
  deriving Repr, FromJson, ToJson, DecidableEq
def DepositPeriod.n : DepositPeriod → Fin 4
  | .first => 0 | .second => 1 | .third => 2 | .fourth => 3
def optionalCents (c : Option Nat) := centsIf c.isSome (c.getD 0)
def exactIncome (t : Option (Int × Nat)) : Finding :=
  let r := t.getD (0,1)
  shareIf (t.isSome && r.1 ≥ 0) r.1.toNat r.2 ++
    instructionIf (t.isSome && r.1 < 0) s!"Signed income ${r.1}/{r.2}."
def ratioFinding (a : Option (Int × Nat)) : Finding :=
  let r := a.getD (0,1)
  instructionIf a.isSome s!"Base-period proportion {r.1}/{r.2}."
def chargedDates (x : Option InstallmentCost) : Finding :=
  optionalDate (x.map (·.statutory)) ++ ((x.map (·.charged)).getD []).flatMap (fun a =>
    centsIf true a.principalCents ++ dateIf true a.throughDay ++ [clause True False (.days a.days)])
def seasonBasisRows (p : Option SeasonalTax) : List Finding :=
  [balanceIf p.isSome ((p.map (·.currentIncomeBefore)).getD 0),
   exactIncome (p.map (·.annualizedTaxable)) ++ ratioFinding (p.map (·.monthsBefore)),
   optionalAmount (p.map (·.annualRegular)),
   ratioFinding (p.map (·.throughMonth)) ++ optionalCents (p.map (·.cumulativeTargetCents)),
   instructionIf p.isSome "Use the base-period percentages.",
   instructionIf p.isSome "Average the corresponding shares of each of the three preceding years.",
   instructionIf p.isSome s!"Filing month {((p.map (·.filingMonth)).getD 0)}."]
def sixMonthsFinding (x : Option SeasonalMethod) : Finding :=
  let share := x.bind (fun h => strongestSeason h.history)
  ratioFinding (share.map exactFraction) ++
    instructionIf (share.any (fun n => 10*n ≥ 7)) "At least 70% in six consecutive months." ++
    instructionIf (share.any (fun n => 10*n < 7)) "Seasonal method unavailable." ++
    reviewIf (x.isSome && share.isNone) "Check three full positive historical years and any special history rules."
def monthsIf (valid : Bool) (n : Nat) :=
  instructionIf valid s!"Use the first {n} months."
def standardProjectionRows (regime : EstimateRegime) (method : Option AnnualIncomeMethod) :
    List Finding :=
  let used := fun (k : Fin 4) n => method.any (fun x =>
    choiceFor x k != .first && allowedAnnualMonths regime x k == some n)
  [monthsIf (used 0 3) 3,monthsIf (used 1 3) 3,monthsIf (used 2 6) 6,monthsIf (used 3 9) 9]
def alternativeProjectionRows (regime : EstimateRegime) (method : Option AnnualIncomeMethod) :
    List Finding :=
  let useFirst := fun (i : Fin 4) => method.any (fun x => choiceFor x i == .first &&
      (allowedAnnualMonths regime x i).isSome)
  let second := method.any (fun x => x.choice == .second && (allowedAnnualMonths regime x 0).isSome)
  let separate := method.any (fun x => !x.charityFirstOptionInstallments.isEmpty)
  let elect := !separate && (quarterNumbers.any useFirst || second)
  [instructionIf (quarterNumbers.any useFirst) "Apply first elected option.",
   monthsIf (useFirst 0) 2,monthsIf (useFirst 1) 4,monthsIf (useFirst 2) 7,monthsIf (useFirst 3) 10,
   instructionIf second "Apply second elected option.",monthsIf second 5,monthsIf second 8,monthsIf second 11,
   dateIf elect (timelyThrough regime.ca regime.kind 0) ++
     instructionIf (separate && quarterNumbers.any useFirst) "Verify the separate timely first-option elections." ++
     reviewIf (method.any (fun x => (allowedAnnualMonths regime x 0).isNone))
       "Verify entity, timely election and permitted period choices."]
def reitTimingRows (p : Option AnnualIncomeSlice) : List Finding :=
  let firms := (p.map (·.reits)).getD []
  let qualified := firms.filter partnershipTiming
  [amountIf (!qualified.isEmpty) ((qualified.map reitAmount).sum) ++
    instructionIf (!qualified.isEmpty) "Use partnership timing for dividends to an attributed 10% owner.",
   instructionIf (firms.any (fun i => eitherShare i.upToFiveOwners ≥ 5000))
     "Five or fewer own at least half by attributed vote or value."]
end TaxLaw.CorporateEarningsLaw
