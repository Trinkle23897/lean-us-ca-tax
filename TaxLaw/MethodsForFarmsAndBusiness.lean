import TaxLaw.CompanyBusinessTests
import TaxLaw.ReceiptsAndAccounting
import TaxLaw.AgriculturalAndCardTiming
import TaxLaw.EffectiveChangesOfMethod

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open EntityIncomeLaw AnnualTaxLaw

def regularBookRules (ca : Bool) (x : KeepingBooks) : List Finding :=
  let b := x.books
  let m := businessMethod x
  let ok := m.methodPermissible
  let independent := m.lackOfConsentCannotPreventOrDiminishPenalty
  [instructionIf (!m.agencyDeterminesMethod) "Use the regular book method.",
   instructionIf m.agencyDeterminesMethod
     (if ca then "FTB determines the method clearly reflecting income." else "Secretary determines the method clearly reflecting income."),
   instructionIf ok
     (if ca then "Allow the selected method subject to §24654." else "Allow the selected method subject to statutory restrictions."),
   instructionIf (ok && b.sought == .cash) "Cash receipts and disbursements.",
   instructionIf (ok && b.sought == .accrual) "Accrual.",
   instructionIf (ok && b.sought == .other) "Use the authorized alternative.",
   instructionIf (ok && b.sought == .hybrid) "Use the authorized combination.",
   instructionIf m.separateMethodsPossible "Apply the tests to each separate trade.",
   instructionIf (b.previous != some b.sought && !b.separateAuthority && !m.agencyDeterminesMethod)
     "Obtain consent before computing under the changed method.",
   instructionIf independent "Disregard missing consent if no change request was filed.",
   instructionIf independent "The omission cannot prevent a penalty or tax addition.",
   instructionIf independent "The omission cannot reduce its amount."]

def methodChoiceRows := regularBookRules true

structure BusinessMethodYear where
  timing : BookChange
  agriculture : Accounts.Agriculture
  cash : Interest.Method
  barredBy24652_5 : Bool
  deriving Repr, ToJson, FromJson

def changeForBook (k : BookMethod) (p : BusinessMethodYear) :=
  changedBooks (some k) p.timing

def bookChangeDates (k : BookMethod) (x : BusinessMethodYear) : List Finding :=
  let d := x.timing.taxYearStarts
  let m := changeForBook k x
  let yes := m.any (·.amendmentApplies)
  [instructionIf (yes && d ≥ 20190101) "Apply TCJA §13102(a).",
   instructionIf (m.any (·.taxpayerInitiatedWithFTBConsent)) "Taxpayer-initiated change with FTB consent for §24721.",
   instructionIf m.isSome "Omit TCJA §13102(e)(1).",
   instructionIf (yes && d < 20190101) "Early election effective for 2018."]

def accrualHere (x : BusinessMethodYear) : List Finding :=
  let reported := (changeForBook .farming x).isSome && x.timing.taxYearStarts/10000 == 2025
  let b := accrual447 x.agriculture
  [reviewIf (!reported || b.isNone) "Verify §447 version and receipts for each corporate partner." ++
   instructionIf (reported && b == some .accrual) "Require accrual under §447." ++
   instructionIf (reported && b == some .annualAllowed) "Annual accrual permitted." ++
   instructionIf (reported && b == some .no447) "Outside the farm accrual mandate."] ++ bookChangeDates .farming x

def cashHere (x : BusinessMethodYear) : List Finding :=
  let reported := (changeForBook .cash x).isSome && x.timing.taxYearStarts/10000 == 2025
  let v := cashTest x.cash
  [reviewIf (!reported || v.isNone) "Verify §448 version and aggregated gross receipts." ++
   instructionIf (reported && v.any (·.2)) "Cash method barred." ++
   instructionIf (reported && v.any (!·.2)) "Outside the §448 prohibition.",
   instructionIf (x.timing.taxYearStarts ≥ 19870101) "Apply the amended 1986 Act §801(d)(2), (3) and (5)."] ++
    bookChangeDates .cash x

def reservedFarmBalances (x : BusinessMethodYear) : List Finding :=
  let timing := x.timing
  let m := (changeForBook .suspense x).filter (fun _ => !x.barredBy24652_5)
  let applicable := m.any (·.amendmentApplies)
  [instructionIf (applicable && timing.accountExistedJuly2019 && timing.taxYearStarts ≥ 20190101)
     "Preserve existing suspense rules." ++ instructionIf x.barredBy24652_5 "Former §24652.5 bars this account.",
   instructionIf (m.any (·.taxpayerInitiatedWithFTBConsent)) "Taxpayer-initiated §24721 change with FTB consent.",
   instructionIf applicable "Omit the general TCJA transition.",
   instructionIf (applicable && timing.priorAccountElection && timing.accountEstablished.any (· < 20190701))
     "Election for an earlier account."]

def earlierFarmAccount (p : Accounts.Suspense × Bool) : List Finding :=
  let x := p.1
  let current := x.firstDate < 19980101 && x.endDate ≥ 19971231
  let v := farmSuspense x
  let reduce := v.isSome && x.firstDate > 19970608
  let d := leftPeriods x
  let part := x.balanceBefore - d*x.reducedOtherwise
  let amount := shareIf reduce ((v.map (·.1)).getD 0) ((v.map (·.2)).getD 1)
  [instructionIf current "Omit §447(i)(3) contraction." ++ reviewIf (current && v.isNone) "Check balance, dates and prior reductions.",
   instructionIf current "Omit §447(i)(4) inclusions.",
   instructionIf (current && p.2 && x.endDate > 19970608) "A compelled method change cannot create a new suspense account.",
   amount,shareIf reduce part d,shareIf reduce (incomeCapDoubled x) 2,
   balanceIf reduce x.netOrLoss,
   amountIf reduce x.reducedOtherwise,
   amount ++ instructionIf reduce "Include this reduction in gross income.",
   shareIf (reduce && x.yearCountingFromOne ≤ 20) x.balanceBefore d,
   amountIf (reduce && x.yearCountingFromOne > 20) x.balanceBefore,
   instructionIf (x.endDate ≥ 19971231) "Meets the first-year end test.",
   instructionIf (x.firstDate ≥ 19980101) "Special rule expired."]

def productionFlexRows (co : Bool) (q : Accounts.Flex) : List Finding :=
  let p := Accounts.flex co q
  [countIf p.1.isSome (p.1.getD 0) ++ instructionIf p.1.isSome "Disregard either §112(d) option under this snapshot.",
   instructionIf (q.taxEnd > 19951231) "Apply from year ends after 1995.",
   countIf p.2.isSome (p.2.getD 0) ++ instructionIf p.2.isSome "Disregard the acceleration option under this snapshot."]

def stateMethodAt (k : BookMethod) (n : Nat) : BusinessMethodYear :=
  ⟨{ dateChange (some k) with taxYearStarts := 20250101, took2018Election := false },
   farmGroup n,method2025 n,false⟩

def farmPayment : Accounts.Flex := ⟨20021231,20020101,true,true⟩

theorem distinct_october_snapshots :
    (Accounts.flex true farmPayment).1 = some 19981012 ∧
    (Accounts.flex false farmPayment).1 = some 19981021 ∧
    (Accounts.flex true farmPayment).2 = some 19991217 := by decide +kernel

theorem extra_receipt_changes_method :
    cashTest (stateMethodAt .cash 0).cash = some (true,false) ∧
    cashTest (stateMethodAt .cash 1).cash = some (false,true) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
