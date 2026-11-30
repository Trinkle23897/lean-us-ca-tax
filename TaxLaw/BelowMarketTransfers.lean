import TaxLaw.MarketEntries
import TaxLaw.FamilyInterest
import TaxLaw.TribalPurposeAndCatch

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
inductive Concession where
  | gift | employee | independent | shareholder | avoidance | regulated | care | ordinary
  deriving Repr, DecidableEq, ToJson, FromJson

structure LoanMarket where
  reason : Concession
  principal : Nat
  dateMade : California.Date := ⟨2025,1,1⟩
  betweenIndividuals : Bool := false
  interestUnits : Nat := 0
  marketUnits : Nat := 0
  fullYearUnchanged2025 : Bool := false
  allPaymentsPresentValue : Nat := 0
  otherBalanceWithSpouses : Nat := 0
  otherGiftTransferUnits : Nat := 0
  demand : Bool := false
  substantiallyServiceContingent : Bool := false
  subject483or643or1274 : Bool := false
  exemptByRegulation : Bool := false
  avoidance : Bool := false
  producing : Bool := false
  termAlreadyCovered : Bool := false
  investmentIncome : Int := 0
  deferredInclusion : Nat := 0
  ageOrSpouseAtYearEnd : Nat := 0
  qualifyingCareContract : Bool := false
  qualifyingCareYearEnd : Bool := false
  traditionalNursingHome : Bool := false
  employerResidence217Contract : Option California.Date := none
  giftLender : Option Personal.Input := none
  verifiedSingleGiftBothLaws : Bool := false
  deriving Repr,ToJson,FromJson

def giftNeedsIncomeLimit (x : LoanMarket) := x.reason == .gift && x.betweenIndividuals
def demandTreatment (x : LoanMarket) := x.demand || x.substantiallyServiceContingent
def interestRequired (x : LoanMarket) :=
  if x.demand && x.fullYearUnchanged2025 then Examination.year2025BP*x.principal else x.marketUnits
def belowMarket (x : LoanMarket) : Bool :=
  if demandTreatment x then interestRequired x > x.interestUnits else x.principal > x.allPaymentsPresentValue
def careFree2025 (x : LoanMarket) :=
  x.qualifyingCareContract && x.qualifyingCareYearEnd && !x.traditionalNursingHome && x.ageOrSpouseAtYearEnd ≥ 62
def concessionAvoids (x : LoanMarket) := x.avoidance || x.reason == .avoidance
def exceptSmall (x : LoanMarket) :=
  x.principal+x.otherBalanceWithSpouses ≤ 10000 &&
    ((giftNeedsIncomeLimit x && !x.producing) ||
      ([Concession.employee,.independent,.shareholder].contains x.reason && !concessionAvoids x))
def actionableLoan (x : LoanMarket) (forGift : Bool) :=
  let keep := !demandTreatment x && x.termAlreadyCovered && (x.reason != .gift || forGift)
  belowMarket x && (x.reason != .ordinary || concessionAvoids x) && !x.subject483or643or1274 &&
    !x.exemptByRegulation && !careFree2025 x && (keep || !exceptSmall x)
def incomeCeilingApplies (x : LoanMarket) :=
  giftNeedsIncomeLimit x && !concessionAvoids x && x.principal+x.otherBalanceWithSpouses ≤ 100000
def lenderSummary (x : LoanMarket) : Option (Int × Int) := do
  guard (giftNeedsIncomeLimit x && x.demand && x.fullYearUnchanged2025 && x.verifiedSingleGiftBothLaws &&
    x.interestUnits == 0 && x.otherBalanceWithSpouses == 0 && x.otherGiftTransferUnits == 0 &&
    !concessionAvoids x && !careFree2025 x && !x.subject483or643or1274 && !x.exemptByRegulation)
  let p ← x.giftLender
  let loan : Examination.FamilyLoan :=
    ⟨x.principal,x.producing,x.investmentIncome+x.deferredInclusion,true,true⟩
  let v ← (Examination.familyReturn ⟨p,loan,true⟩).toOption
  return portfolioTaxes v.personal

structure ImputedTransfers where
  annualTransferUnits : Nat
  incomeRetransferUnits : Nat
  discountAtIssue : Nat
  chapter12GiftUnits : Nat
  termRateReference : Option California.Date
  personalTax : Option (Int × Int)
  deriving Repr,DecidableEq,ToJson

def imputation (x : LoanMarket) : ImputedTransfers :=
  let annual := demandTreatment x || x.reason == .gift
  let applied := actionableLoan x false
  let transfer := if applied && annual then interestRequired x-x.interestUnits else 0
  let income := Examination.capacity (x.investmentIncome+x.deferredInclusion)
  let interest := if incomeCeilingApplies x then
    min transfer (10000*income*transfer/(transfer+x.otherGiftTransferUnits)) else transfer
  let difference := x.principal-x.allPaymentsPresentValue
  let gift := if x.reason != .gift || !actionableLoan x true then 0
    else if demandTreatment x then transfer else 10000*difference
  let reference := if x.demand then none else some
    (if x.reason == .employee then x.employerResidence217Contract.getD x.dateMade else x.dateMade)
  ⟨transfer,interest,if applied && !annual then difference else 0,gift,reference,lenderSummary x⟩

def loanToSibling (n : Nat) : LoanMarket :=
  {reason := .gift,principal := n,betweenIndividuals := true,demand := true,
   fullYearUnchanged2025 := true,investmentIncome := 1000}
def familyDemandLoan : LoanMarket :=
  {loanToSibling 100000 with
    investmentIncome := 3000, verifiedSingleGiftBothLaws := true
    giftLender := some Cases.baseline}
theorem imputation_income_cutoff :
    (imputation (loanToSibling 100000)).incomeRetransferUnits = 0 ∧
    (imputation (loanToSibling 100001)).incomeRetransferUnits = 42200422 := by decide +kernel

def testConcession (x : LoanMarket) : Option ImputedTransfers := do
  guard (x.dateMade.valid && x.dateMade.year ≤ 2025 && x.principal > 0 &&
    x.employerResidence217Contract.all (fun d => d.valid && d.stamp ≤ x.dateMade.stamp))
  return imputation x

def concessionLoanRows (x : LoanMarket) : TradeRows :=
  let v := imputation x
  let ok (b : Bool) := traceIf b "Applicable"
  let val (b : Bool) (n : Nat) := valueIf b n
  let day (t : Option California.Date) := dateIf t.isSome (t.getD ⟨2025,1,1⟩)
  let b := actionableLoan x false
  let gift := x.reason == .gift
  let demand := demandTreatment x
  let a := b && (gift || demand)
  let t := b && !a
  let units (n : Nat) := ratioIf a n 10000
  let income := x.investmentIncome+x.deferredInclusion
  let care := x.reason == .care
  let base := giftNeedsIncomeLimit x
  let cap := incomeCeilingApplies x

  List.flatten
    [[[units v.annualTransferUnits],
      [units v.annualTransferUnits],
      [units v.incomeRetransferUnits],
      [dateIf a ⟨2025,12,31⟩],
      [val t v.discountAtIssue],
      [val t x.principal],
      [val t x.allPaymentsPresentValue]],
     List.replicate 3 [val t v.discountAtIssue],
     [[ok b],
      [ok gift],
      [ok (x.reason == .employee || x.reason == .independent)],
      [ok (x.reason == .employee)],
      [ok (x.reason == .independent)],
      [ok (x.reason == .shareholder)],
      [ok (concessionAvoids x)],
      [ok (x.reason == .regulated)],
      [ok care],
      [ok (base && exceptSmall x)],
      [ok (base && x.producing)],
      [ok cap],
      [ok (!gift && exceptSmall x)],
      [ok (concessionAvoids x)],
      [ok cap],
      [ok (concessionAvoids x)],
      [ratioIf (cap && x.otherGiftTransferUnits > 0) v.incomeRetransferUnits 10000],
      [val (base && !cap) (x.principal+x.otherBalanceWithSpouses)],
      [valueIf base income],
      [valueIf base income],
      [val cap (Examination.capacity income)],
      [val base x.deferredInclusion],
      [val base x.deferredInclusion],
      [ratioIf (gift && !demand) v.chapter12GiftUnits 10000],
      [ok (belowMarket x)],
      [ok (belowMarket x)],
      [ok (demand && belowMarket x)],
      [ok (!demand && belowMarket x)],
      [units v.annualTransferUnits],
      [units (interestRequired x)],
      [units x.interestUnits],
      [val (!demand) x.allPaymentsPresentValue],
      [val (!demand) x.allPaymentsPresentValue],
      [dateIf (!demand) x.dateMade],
      [val (!demand) x.allPaymentsPresentValue],
      [day v.termRateReference],
      [countIf (x.demand && x.fullYearUnchanged2025) Examination.year2025BP],
      [ok gift],
      [val true x.principal],
      [ok demand],
      [ok (!demand)],
      [val true (x.principal+x.otherBalanceWithSpouses)],
      [ok x.subject483or643or1274],
      [val b 0],
      [val a 0],
      [val t 0],
      [ok (x.termAlreadyCovered && !demand)],
      [day x.employerResidence217Contract],
      [day x.employerResidence217Contract]],
     List.replicate 20 [traceIf care "Prior §7872(g) subject to (g)(6), use (h) for 2025"],
     [[ok (careFree2025 x)]],
     List.replicate 7 [ok x.qualifyingCareContract],
     List.replicate 4 [ok x.qualifyingCareYearEnd],
     [[ok x.traditionalNursingHome]],
     List.replicate 3 [checkIf b "Confirm market and actual period interest terms for both parties"],
     [[ok x.exemptByRegulation],
      [ratioIf (gift && !demand) v.chapter12GiftUnits 10000]]]

def concessionsLawCalcRule (k : String) (x : LoanMarket) : Option (Resolution ImputedTransfers) := do
  guard (["US:7872"].contains k)
  let r ← testConcession x
  return .onlyWhen true r r

theorem concessionsLawCalc_exact (k : String) (x : LoanMarket) (r : ImputedTransfers) :
    resolve (concessionsLawCalcRule k) x = some r ↔ permits (concessionsLawCalcRule k) x r :=
  prescribed_effect _ _ _

inductive ConcessionsLawQuestion where
  | concessionLoan (facts : LoanMarket)
  deriving Repr, ToJson, FromJson

def concessionsLawPlan : ConcessionsLawQuestion → Plan TradeEffect
  | .concessionLoan x => ⟨"US:7872",concessionLoanRows x⟩

abbrev concessionsLawRule := readPlan concessionsLawPlan
theorem concessionsLaw_cases (k : String) (x : ConcessionsLawQuestion) (v : Judgments TradeEffect) :
    resolve (concessionsLawRule k) x = some v ↔ permits (concessionsLawRule k) x v :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
