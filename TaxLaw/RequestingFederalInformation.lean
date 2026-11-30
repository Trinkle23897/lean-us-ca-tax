import TaxLaw.ReportingUseAndCommunityIncome
import TaxLaw.MonthsWithoutCompliance
import TaxLaw.DuplicateReturns

namespace TaxLaw.IncomeDeductionsLaw
open Lean CodeConstructionLaw

deriving instance Repr,ToJson,FromJson for ReturnsData.Copies

structure FederalInformation where
  copy : ReturnsData.Copies
  directInterestInCARealty : Bool
  transferorMustNotifyUnder6050Kc : Bool
  filedCashReturnWithFTB : Bool
  exParteFelonyShowingAndCourtOrder : Bool
  districtAttorneyWrittenFelonyReasonsAndRegulationComplied : Bool
  obtainedByAGOrDA : Bool
  deriving Repr,ToJson,FromJson

def eligibleCopy (x : FederalInformation) :=
  ReturnsData.incorporated {x.copy with ftbInstructsCopy := true} &&
    (x.copy.federalSection != "6039C" || x.directInterestInCARealty)

def informationCopy (x : FederalInformation) : List EstimateLine :=
  let q := x.copy
  let may := eligibleCopy x
  let must := may && q.ftbInstructsCopy
  let copyOf := fun number => taxLine (may && q.federalSection == number) "FTB may require copy"
  let court := may && q.federalSection=="6050I" && x.filedCashReturnWithFTB && x.exParteFelonyShowingAndCourtOrder
  [taxLine q.nontaxableInterest "Interest outside article",taxLine must "File copy as FTB instructs",
   taxLine may "Information return under subdivision (c)",
   copyOf "6034A",copyOf "6039",copyOf "6039C",copyOf "6041",copyOf "6041A",copyOf "6042",
   copyOf "6045",copyOf "6049",copyOf "6050H",copyOf "6050I",
   taxLine court "Provide to Attorney General" ++
     taxLine (court && x.districtAttorneyWrittenFelonyReasonsAndRegulationComplied) "May share with district attorney",
   taxLine (q.federalSection=="6050I" && x.obtainedByAGOrDA) "Confidential, investigation or prosecution only",
   copyOf "6050J",copyOf "6050K",taxLine (q.federalSection=="6050K" && x.transferorMustNotifyUnder6050Kc)
     "Transferor must also notify partnership",copyOf "6050L",copyOf "6050N",copyOf "6050P",copyOf "6050Q",
   copyOf "6050R",copyOf "6050S",copyOf "6052",copyOf "6034(a)",copyOf "6039I",copyOf "6039J",
   copyOf "6050V",copyOf "6050W",taxLine (may && q.newPartIIIFrom2009) "Copy under post-2008 public law",
   taxLine (must && q.federalRequiresRecipientStatement) "Furnish statements to named persons"]

def realtyInformation (here : Bool) : FederalInformation :=
  ⟨⟨"6039C",true,false,false,false,true,true⟩,here,false,false,false,false,false⟩

theorem direct_interest_needed (q : FederalInformation) (k : q.copy.federalSection = "6039C")
    (h : eligibleCopy q) : q.directInterestInCARealty := by
  simp [eligibleCopy,k] at h
  exact h.2

def ownerFiledOnRequest (x : Bool × AnnualTaxLaw.RequestedRecord) : List EstimateLine :=
  let p := x.2
  let rights := AnnualTaxLaw.demand p
  let requested := x.1 && (p.ownerOrTransferor || p.owner) && p.realPropertyOrMobilehome
  let a := x.1 && rights.mustFileIdentification
  let exempt := p.homeownersExemption || !p.assessedByCounty
  let cause := p.reasonableCauseEstablished && !p.willfulNeglect
  [taxUnless requested exempt "File identification number, property description and requested information",
   taxLine (requested && exempt) "Exempt from request",taxLine p.homeownersExemption "Homeowner exemption",
   taxLine (!p.assessedByCounty) "No California county assessment",
   taxUnless (a && p.daysLateBeforeFilingOrAsOf>0) cause "Apply section 19183",
   taxUnless (a && p.owner && p.daysLateBeforeFilingOrAsOf>60) cause "Apply section 17299.9",
   taxLine a "Mail notice to each owner and transferor" ++ missingEstimate (a && !rights.daysNoticeSufficient)
     "Notice short of required 60 days",
   taxLine a "Identify number required",taxLine a "State due date",
   taxLine a "Describe consequences of failing to respond",taxLine a "Number for tax administration only"]

theorem one_day_two_sanctions :
    (AnnualTaxLaw.demand (AnnualTaxLaw.requested 60)).invokes19183 ∧
    ¬(AnnualTaxLaw.demand (AnnualTaxLaw.requested 60)).invokes17299_9 ∧
    (AnnualTaxLaw.demand (AnnualTaxLaw.requested 61)).invokes17299_9 := by decide

end TaxLaw.IncomeDeductionsLaw
