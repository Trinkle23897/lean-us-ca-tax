import TaxLaw.CompanyBusinessTests
import TaxLaw.FinancialInstitutions

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
-- Opening balances of a continuing calendar-year institution, or the
-- balances on exit for an unaccelerated six-year §481 adjustment.
structure ReserveHistory where
  reserve1987 : Nat
  reserve1995 : Nat
  loans1987 : Nat
  loans1995 : Nat
  smallBank1996 : Bool
  balanceUnderExperienceMethod : Nat
  post1987ChargesToProtected : Nat
  supplementalLeft : Nat
  firstYearOutside581 : Option Nat := none
  convertedToExemptCreditUnion : Bool := false
  disqualificationYearOpeningReserve : Option Nat := none
  verifiedMethodChangeAndSuccession : Bool
  deriving Repr, ToJson, FromJson
def protectedThrift (h : ReserveHistory) :=
  if h.loans1995 < h.loans1987 then h.reserve1987*h.loans1995/h.loans1987 else h.reserve1987
def adjustedOpening1996 (h : ReserveHistory) :=
  max (protectedThrift h) (if h.smallBank1996 then h.balanceUnderExperienceMethod else 0)
def remainingThrift (h : ReserveHistory) := protectedThrift h-h.post1987ChargesToProtected
def exitPool (h : ReserveHistory) :=
  adjustedOpening1996 h-h.post1987ChargesToProtected+h.supplementalLeft
def sixthOfReserve (pool year : Nat) :=
  if year < 6 then pool*(year+1)/6-pool*year/6 else 0
def currentExitIncome (h : ReserveHistory) :=
  (h.firstYearOutside581.map (fun y => sixthOfReserve (exitPool h) (2025-y))).getD 0
def reserveHistoryOK (h : ReserveHistory) :=
  h.verifiedMethodChangeAndSuccession && h.loans1987 > 0 &&
    h.firstYearOutside581.all (fun y => 1996 ≤ y && y ≤ 2025) &&
    (!h.convertedToExemptCreditUnion || h.firstYearOutside581.isSome)

structure ThriftEvent where
  history : ReserveHistory
  amount : Nat
  availablePost1951EPAndAAA : Nat
  redemptionOrLiquidation : Bool := false
  deductible591 : Bool := false
  transaction381 : Bool := false
  agencyRedemptionOfAssistanceInterest : Bool := false
  qualifyingDistributionOfAllBankStock : Bool := false
  -- For complex marginal taxation supply the independently determined
  -- tax attributable to the gross charge (net of credits and NOL).
  attributableFederalTax : Option Nat := none
  ordinaryCFlat21WithoutCreditsOrLosses : Bool := false
  deriving Repr, ToJson, FromJson
def reserveEventExcluded (x : ThriftEvent) :=
  x.deductible591 || x.transaction381 || x.agencyRedemptionOfAssistanceInterest ||
    x.qualifyingDistributionOfAllBankStock || x.history.firstYearOutside581.isSome
def reservePayout (x : ThriftEvent) : Financial.Distribution :=
  ⟨x.amount,remainingThrift x.history,x.history.supplementalLeft,x.availablePost1951EPAndAAA,
    x.redemptionOrLiquidation,reserveEventExcluded x⟩
structure ChargedAccounts where
  shareholderFromReserves : Nat
  includedInGross : Nat
  baseCharged : Nat
  supplementalCharged : Nat
  outOfEarnings : Nat
  fromOtherAccounts : Nat
  attributableTax : Nat
  deriving Repr, DecidableEq, ToJson
def chargeThrift (x : ThriftEvent) : Option ChargedAccounts := do
  let p := reservePayout x
  guard (reserveHistoryOK x.history && !reserveEventExcluded x && p.baseReserve > 0)
  let cap := p.baseReserve+p.supplemental
  let cash := Financial.reachesReserve p
  let extra ← if cash == 0 then some 0
    else if x.ordinaryCFlat21WithoutCreditsOrLosses then
      let before := min cap ((cash*100+39)/79)
      some ((before*21+50)/100)
    else x.attributableFederalTax
  guard (extra ≤ cap && x.attributableFederalTax.all (· == extra))
  let gross := min cap (cash+extra)
  let net := gross-extra
  let ep := min (x.amount-net) x.availablePost1951EPAndAAA
  return ⟨net,gross,min p.baseReserve gross,gross-p.baseReserve,ep,x.amount-net-ep,extra⟩

def savingsHistory : ReserveHistory :=
  {reserve1987 := 125000,reserve1995 := 198000,loans1987 := 5000000,loans1995 := 4000000,
   smallBank1996 := true,balanceUnderExperienceMethod := 120000,post1987ChargesToProtected := 10000,
   supplementalLeft := 10000,verifiedMethodChangeAndSuccession := true}
def savingsPayout (redeems : Bool) : ThriftEvent :=
  {history := savingsHistory,amount := 79000,availablePost1951EPAndAAA := 71100,redemptionOrLiquidation := redeems,
   ordinaryCFlat21WithoutCreditsOrLosses := true}
def savingsConversion : ThriftEvent :=
  let x := savingsPayout false
  {x with amount := 0,history := {x.history with firstYearOutside581 := some 2024,convertedToExemptCreditUnion := true}}
theorem ordered_thrift_gross_up :
    chargeThrift (savingsPayout false) = some ⟨7900,10000,10000,0,71100,0,2100⟩ ∧
    chargeThrift (savingsPayout true) = some ⟨79000,100000,90000,10000,0,0,21000⟩ ∧
    currentExitIncome savingsConversion.history = 20000 := by
  refine ⟨?_,?_,?_⟩ <;> decide +kernel
theorem six_year_charges_total (n : Nat) :
    sixthOfReserve n 0 + sixthOfReserve n 1 + sixthOfReserve n 2 +
      sixthOfReserve n 3 + sixthOfReserve n 4 + sixthOfReserve n 5 = n := by
  simp [sixthOfReserve]; omega
end TaxLaw.CorporateEarningsLaw
