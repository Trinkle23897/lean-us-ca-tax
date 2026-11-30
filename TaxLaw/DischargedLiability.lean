import TaxLaw.DischargedHome
import TaxLaw.ServiceIncomeReport

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

structure StateAttributes where
  credits : Cancellation.Attributes
  afterInsolvency : Cancellation.Attributes
  farmBasis : Nat
  excluded : Nat
  realBusinessDebt : Bool
  election108c : Bool
  reacquisition108i : Bool
  deriving Repr, ToJson, FromJson

def creditReductions (x : StateAttributes) :=
  let used := Cancellation.creditUsed (Cancellation.reduce true x.excluded x.credits)
  Cancellation.proRata used x.credits.business

def liabilityRows (x : StateAttributes) : List EstimateLine :=
  let n := creditReductions x
  [baseLine true x.credits.business.sum,taxLine true "Omit foreign credit carryovers",
   [clause True False (.rate 111 1000)] ++
      n.numerators.map (fun a => clause True False (.fractionalDollars a n.commonDenominator)),
   baseLine true (Cancellation.farmLimit true x.afterInsolvency x.farmBasis),
   taxLine (x.realBusinessDebt && x.election108c) "Federal business real property election binds",
   taxLine (x.realBusinessDebt && !x.election108c) "Separate California election unavailable",
   taxLine x.reacquisition108i "No deferral under 108(i)"]

def separateCredits : StateAttributes :=
  let a : Cancellation.Attributes := {nol := [100],business := [400,600]}
  ⟨a,a,750,1100,true,false,false⟩

theorem credit_conservation (x : StateAttributes) :
    (creditReductions x).numerators.sum =
      Cancellation.creditUsed (Cancellation.reduce true x.excluded x.credits) * x.credits.business.sum :=
  Cancellation.proportional _ _

def mortgageRows (q : ExclusionLaw.Discharge) : List EstimateLine :=
  let year := q.dischargeYear
  let v := ExclusionLaw.residenceRelief true q
  let f := v.getD ⟨0,0,false⟩
  let years := year≥2007 && year<2014
  let after := year≥2014
  let waiver := taxLine (v.isSome && f.protectedFromPenaltiesAndInterestUnder17144_5 && year == 2013)
  [baseLine v.isSome f.amount ++ missingEstimate v.isNone "Check cancellation, acquisition debt and mortgage amounts",
   taxLine years "Operative for 2007–2013 per FTB and Chapter 152" ++
    taxLine (after && year == 2014) "Read 2015 cutoff with subdivision (e). FTB reports no 2014 extension",
   baseLine years (if q.marriedSeparate then 400000 else 800000),
   taxLine ([2007,2009].contains year && f.protectedFromPenaltiesAndInterestUnder17144_5)
     "No penalty or interest, irrespective of reporting",
   taxLine (year == 2013) "Apply Public Law 112-240 section 202",
   waiver "No penalty or interest for 2013"]

def principalRelief (y : Nat) (separate : Bool) : ExclusionLaw.Discharge :=
  ⟨⟨400000,400000,true,false,false,280000⟩,y,separate,350000⟩

theorem mortgage_caps_by_year :
    let f := fun y sep => (ExclusionLaw.residenceRelief true (principalRelief y sep)).map (·.amount)
    f 2008 false = some 250000 ∧ f 2009 false = some 350000 ∧
    f 2008 true = some 125000 ∧ f 2009 true = some 250000 ∧
    f 2014 false = some 0 := by decide +kernel

structure CanceledEducation where
  terms : ExclusionLaw.TuitionFacts
  discharged : Nat
  portions : List Nat
  report : Option ExclusionLaw.ReportFacts
  deriving Repr, ToJson, FromJson

def loanTermsRows (x : CanceledEducation) : List EstimateLine :=
  let ok := ExclusionLaw.periodException true x.terms == some true
  let fresh := x.terms.year ≥ 2019
  let expanded := x.terms.year≥2021 && x.terms.year<2026
  let report := x.report.bind ExclusionLaw.debtReport
  [baseLine (ok && !expanded) x.discharged, taxLine (fresh && !expanded) "California death or disability window",
   baseLine (ok && expanded) x.discharged,taxLine expanded "Section 41 objectives",
   taxLine expanded "Student loan discharge relief",numbers expanded x.portions.length ++ baseLine expanded x.portions.sum,
   quarterDate true ⟨2026,10,1⟩ ++ taxLine (report == some true) "Required legislature report satisfied" ++
     taxLine (report == some false) "Report date or required contents unmet"]

end TaxLaw.IncomeDeductionsLaw
