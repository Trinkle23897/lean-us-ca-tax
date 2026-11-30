import TaxLaw.TimingStatePayments
import TaxLaw.LateActions
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
open California.Statute (plusDays)

structure DemandAndResponse where
  taxYear : Nat
  sent : Date
  writtenByFTB : Bool
  warnedOfPenalty : Bool
  responseDue : Date
  responded : Option Date
  inPrescribedManner : Bool
  proposed19087a : Option Date
  deriving Repr, ToJson, FromJson
def missedFTBDemand (d : DemandAndResponse) (asOf : Date) :=
  d.sent.valid && d.responseDue.valid && asOf.valid && d.responded.all Date.valid &&
    d.sent.stamp ≤ d.responseDue.stamp && d.responseDue.stamp < asOf.stamp &&
    !(d.inPrescribedManner && d.responded.any (fun p => p.stamp ≤ d.responseDue.stamp))
def priorDemandYear (taxYear : Nat) (day : Date) (r : DemandAndResponse) :=
  r.taxYear < taxYear && taxYear ≤ r.taxYear + 4 && r.writtenByFTB &&
    r.proposed19087a.any (fun n => n.stamp ≤ day.stamp && missedFTBDemand r n)
inductive DemandBasis where
  | determined19087 (taxCents : Nat)
  | assessedDeficiency (deficiencyCents : Nat)
  | unrelatedAssessment
  deriving Repr, ToJson, FromJson
def demandTax : DemandBasis → Nat
  | .determined19087 tax | .assessedDeficiency tax => tax
  | .unrelatedAssessment => 0
structure IncomeDemandPenalty where
  taxpayerIndividualPart10 : Bool
  demand : DemandAndResponse
  demandForRequiredReturn : Bool
  informationRequested : Bool
  asOf : Date
  basis : DemandBasis
  earlierRequestsOrDemands : List DemandAndResponse
  reasonableCause : Bool
  willfulNeglect : Bool
  imposed : Option Date
  deriving Repr, ToJson, FromJson
def assessmentForDemand (x : IncomeDemandPenalty) :=
  (x.imposed.filter (fun d => d.valid && d.stamp ≤ x.asOf.stamp)).getD x.asOf
-- Cal. Code Regs., tit. 18, §19133(b), (c), (e) governs nonfilers.
-- Earlier requests need not themselves have warned of a penalty.
def demandGate (x : IncomeDemandPenalty) : Option Bool := do
  let d := x.demand
  let day := assessmentForDemand x
  guard (x.asOf.valid && x.imposed.all Date.valid && d.sent.valid && d.responseDue.valid &&
    d.sent.stamp ≤ d.responseDue.stamp && d.responded.all Date.valid)
  if !missedFTBDemand d day || (x.reasonableCause && !x.willfulNeglect) then return false
  if x.informationRequested && d.writtenByFTB then return true
  if !x.demandForRequiredReturn then return false
  if !x.taxpayerIndividualPart10 then return true
  guard (day.year ≥ 2020)
  return d.writtenByFTB && d.warnedOfPenalty &&
    x.earlierRequestsOrDemands.any (priorDemandYear d.taxYear day)
def demandCharge (x : IncomeDemandPenalty) :=
  (demandGate x).map (fun allowed => if allowed then (demandTax x.basis+2)/4 else 0)
def demandFiledCharge (x : IncomeDemandPenalty) :=
  if !x.imposed.all Date.valid then none
  else if x.demandForRequiredReturn && x.imposed.any (fun d => d.stamp ≤ x.asOf.stamp)
  then demandCharge {x with informationRequested := false} else some 0
def demandPenaltyRows (src : String) (x : IncomeDemandPenalty) : Plan Effect :=
  let amount := demandCharge x
  ⟨src,[[clause (amount.any (· > 0)) False
        (.instruction "FTB may add 25% of the §19087 tax determined or related deficiency assessed."),
    clause amount.isSome False (.cents (amount.getD 0)),
    clause amount.isNone False (.review "Check dates and the nonfiler regulation in force for this assessment."),
    clause (x.taxpayerIndividualPart10 && x.demandForRequiredReturn && (assessmentForDemand x).year ≥ 2020) False
      (.instruction "For nonfiling require a current warned demand and a §19087(a) proposal for a missed request or demand for one of the four preceding taxable years.")]]⟩

inductive DefaultingEntity where
  | corporation | llc | other
  deriving Repr, DecidableEq, ToJson, FromJson
structure EntityFilingDefault where
  typeOfEntity : DefaultingEntity
  domestic : Bool
  qualifiedToDoBusiness : Bool
  privilegesForfeited : Bool
  suspended : Bool
  doingBusiness23101 : Bool
  requiredReturn : Bool
  noticeAndDemandSent : Option Date
  filed : Option Date
  closures : Option (List Date)
  reasonableCause : Bool
  willfulNeglect : Bool
  today : Date
  deriving Repr, ToJson, FromJson
def forfeitedEntity (x : EntityFilingDefault) :=
  x.typeOfEntity != .other && !x.domestic && (!x.qualifiedToDoBusiness || x.privilegesForfeited)
def suspendedEntity (x : EntityFilingDefault) :=
  x.typeOfEntity != .other && x.domestic && x.suspended
def entityDemandLastDay (x : EntityFilingDefault) : Option Date := do
  let first ← x.noticeAndDemandSent
  guard (first.valid && first.year ≥ 2013 && x.today.valid && x.filed.all Date.valid)
  withClosures (plusDays 60 first) x.closures
def chargeEntityYear (x : EntityFilingDefault) :=
  (forfeitedEntity x || suspendedEntity x) && x.doingBusiness23101 && x.requiredReturn &&
    !(x.reasonableCause && !x.willfulNeglect) && (entityDemandLastDay x).any (fun d =>
      d.stamp < x.today.stamp && x.filed.all (fun f => d.stamp < f.stamp))
def suspendedBusinessRows (src : String) (x : EntityFilingDefault) : Plan Effect :=
  let last := entityDemandLastDay x
  let assess := chargeEntityYear x
  ⟨src,[
    [clause last.isSome False (.deadline (last.getD x.today)),
     clause assess False (.cents 200000),
     clause (x.noticeAndDemandSent.isSome && last.isNone) False (.review "Check service, filing and the statutory version for this demand.")],
    directRow (forfeitedEntity x) "Foreign corporation or LLC unqualified or with powers, rights and privileges forfeited.",
    directRow (suspendedEntity x) "Suspended domestic corporation or LLC.",
    directRow assess "Impose for this taxable year in addition to any other penalty."]⟩
def repeatedNonfiling : IncomeDemandPenalty :=
  let d : DemandAndResponse := ⟨2024,⟨2026,2,1⟩,true,true,⟨2026,3,1⟩,none,false,some ⟨2026,4,1⟩⟩
  let earlier : DemandAndResponse :=
    ⟨2020,⟨2022,2,1⟩,true,false,⟨2022,3,1⟩,none,false,some ⟨2022,4,1⟩⟩
  ⟨true,d,true,false,⟨2026,4,15⟩,.determined19087 100000,[earlier],false,false,some ⟨2026,4,1⟩⟩
theorem repeated_nonfiling_uses_tax_year :
    let q := repeatedNonfiling
    let older := q.earlierRequestsOrDemands.map (fun r => {r with taxYear := 2019})
    demandFiledCharge q = some 25000 ∧
    demandFiledCharge {q with earlierRequestsOrDemands := older} = some 0 ∧
    demandFiledCharge {q with imposed := none} = some 0 := by decide +kernel
def forfeitedFiler : EntityFilingDefault :=
  ⟨.llc,false,false,false,false,true,true,some ⟨2025,1,2⟩,none,none,false,false,⟨2025,3,4⟩⟩
theorem default_after_day_sixty :
    chargeEntityYear forfeitedFiler ∧
    !chargeEntityYear {forfeitedFiler with filed := some ⟨2025,3,3⟩} ∧
    !chargeEntityYear {forfeitedFiler with domestic := true} := by decide +kernel
end TaxLaw.StateProcedureLaw
