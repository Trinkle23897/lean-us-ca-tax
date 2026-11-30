import TaxLaw.AnnualStateSAccounts

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open SubSLaw

structure SpecialSaleYear where
  beginStamp : Nat
  endStamp : Nat
  pool : SpecialPool
  deriving Repr, ToJson, FromJson

def builtInHere (q : SpecialSaleYear) : List Finding :=
  let x := q.pool
  let a := (corporateGains true x).filter
    (fun _ => q.beginStamp ≤ x.sold.stamp && x.sold.stamp ≤ q.endStamp)
  let old := oldYears (q.beginStamp,q.endStamp)
  [reviewIf a.isNone "Verify the dates, entry values, state source and restrictions." ++
     optionalAmount (a.map (·.usedNOL)) ++ optionalAmount (a.map (·.taxable)) ++
     optionalAmount (a.map (·.imposed)),
   ratioIf a.isSome 884 10000,
   ratioIf (a.isSome && x.financial) (SmallFirm.cRate true true) 10000,
   instructionIf (a.any (·.withinPeriod)) "Disallow credits against built-in gain tax.",
   instructionIf old.1 "Omit the former §1201(a) coordination rule.",
   dateIf (a.isSome && x.becameSBy2002Chapter35) x.latestUS,
   instructionIf x.becameSBy2002Chapter35 "Apply the pre-2002 federal-S and state-C transition.",
   dateIf a.isSome (starts true x) ++ dateIf a.isSome (untilDay true x) ++
     instructionIf a.isSome "Ten years beginning on the first date through the day before the second.",
   instructionIf old.2 "Apply the 2004 amendments to years starting from 2002."]

def stateSixthYear : SpecialSaleYear := ⟨20250101,20251231,windowFrom none⟩

theorem state_tax_outlasts_federal_big_period :
    (corporateGains false stateSixthYear.pool).map (·.imposed) = some 0 ∧
    (corporateGains true stateSixthYear.pool).map (·.imposed) = some 7514 := by decide +kernel

structure ConsentAndAssessment where
  consent : Consent
  tax : InvestmentTax
  deriving Repr, ToJson, FromJson

def passiveAfterClaim (p : ConsentAndAssessment) : Option ExtraIncomeTax := do
  let c := p.consent
  let v ← stateClaim c
  guard (p.tax.thisYear.applicableEP == c.epHere)
  investmentDue true {p.tax with thisYear := {p.tax.thisYear with applicableEP := c.epHere-v.1}}

def earningsForConsent (x : ConsentAndAssessment) : List Finding :=
  let c := x.consent
  let y := stateClaim c
  let a := passiveAfterClaim x
  let filed := y.any (·.1 > 0)
  [reviewIf a.isNone "Match state E&P before the consent dividend and verify receipts and chronology." ++
     optionalAmount (a.map (·.net)),
   amountIf (!x.tax.federalExcessEstablished) 0,
   ratioIf a.isSome 884 10000,
   ratioIf (a.isSome && x.tax.financial) (SmallFirm.cRate true true) 10000,
   instructionIf (a.any (·.imposed)) "State credits cannot offset this tax.",
   optionalAmount (y.map (fun r => c.epHere-r.1)),
   optionalAmount (y.map (·.1)),
   amountIf (canClaim c) (c.epHere-c.epUS) ++
     instructionIf (canClaim c) "Pay within 90 days of the agreement or final assessment and elect §1368(e)(3).",
   instructionIf filed "FTB claim timely within 120 days.",
   instructionIf (y.any (·.2.1)) "Stay collection.",
   countIf filed 2 ++ instructionIf filed "Toll assessment and collection from the determination."]

def passiveExample (day : Nat) : ConsentAndAssessment :=
  let p := onIncome true
  ⟨timelyDividend day,{p with thisYear := {p.thisYear with applicableEP := 24000}}⟩

theorem consent_reduces_but_does_not_clear_ep :
    stateClaim (passiveExample 120).consent = some (16000,true,2) ∧
    stateClaim (passiveExample 121).consent = some (0,false,0) ∧
    (passiveAfterClaim (passiveExample 120)).map (·.net) = some 1326 := by decide +kernel
end TaxLaw.CorporateEarningsLaw
