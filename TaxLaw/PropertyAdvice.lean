import TaxLaw.MobileHomes
namespace TaxLaw.SpecialAssets
open SourceReading Procedure Merchants Lean
structure Request where
 specificRequestWritten : Bool
 allMaterialFacts : Bool
 writtenSpecificReply : Bool
 reasonableDirectCause : Bool
 missedReportingOrPayment : Bool
 lateTax : Nat
 relatedCharges : Nat
 unrelatedCharges : Nat
 deriving Repr,FromJson,ToJson
def entitled (r : Request) :=
 r.specificRequestWritten && r.allMaterialFacts && r.writtenSpecificReply &&
  r.reasonableDirectCause && r.missedReportingOrPayment && r.lateTax>0
structure Advice where
 bindsAsToPrincipal : Bool
 eligibleForChargeRelief : Bool
 abated : Nat
 owed : Nat
 deriving Repr,ToJson,DecidableEq
def relief (r : Request) : Advice :=
 let remove := if entitled r then r.relatedCharges else 0
 ⟨false,entitled r,remove,r.lateTax+r.unrelatedCharges+(r.relatedCharges-remove)⟩
theorem principal_safe (r : Request) :
 r.lateTax+r.unrelatedCharges≤(relief r).owed ∧
 (relief r).owed+(relief r).abated=r.lateTax+r.relatedCharges+r.unrelatedCharges := by
 simp only [relief]; split <;> omega
theorem incomplete_facts (r : Request) (h : r.allMaterialFacts=false) :
 (relief r).abated=0 := by simp [relief,entitled,h]
def rightsTitle : Article "CA:5900" :=
  ⟨CivicProperty.institution "The Morgan Property Taxpayers’ Bill of Rights."⟩
def rightsPurpose : Article "CA:5901" :=
  ⟨CivicProperty.institution "Legislative finding supporting clear taxpayer information and fair administration."⟩
def administer : Article "CA:5902" :=
  ⟨CivicProperty.institution "The board administers this part."⟩
def definedAdvocate : Article "CA:5903" :=
  ⟨onFacts (fun appointed5904 : Bool => appointed5904)⟩
def annualReview : Article "CA:5904" :=
  ⟨CivicProperty.institution "Designate an advocate to review information and prompt resolution, reporting directly to the executive officer at least annually."⟩
def informationReview : Article "CA:5905" :=
  ⟨CivicProperty.institution "Periodically review and report on the adequacy of education and written information."⟩
def periodically : Article "CA:5906" :=
  ⟨onFacts (fun duplicative : Bool => (!duplicative,true))⟩
def appraiser : Article "CA:5907" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (solelyDollars,methodology) := q
    (!solelyDollars,methodology))⟩
def training : Article "CA:5908" :=
  ⟨onFacts (fun requested : Bool => requested)⟩
def advice : Article "CA:5909" :=
  ⟨onFacts relief⟩
def historicReport : Article "CA:5910" :=
  ⟨onFacts (fun date : Date => decide (date.stamp≤19940101))⟩
def intent : Article "CA:5911" :=
  ⟨CivicProperty.institution "Provide understandable explanations of rights and duties and an independent, nonduplicative advocate."⟩
def oralOrWritten (written : Bool) : Request :=
 ⟨true,true,written,true,true,300000,43000,1500⟩
end TaxLaw.SpecialAssets
