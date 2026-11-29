import TaxLaw.PortAssessment
namespace TaxLaw.Environmental
open SourceReading Procedure Merchants Lean
def fiscalStart (d : Date) := d.year-(if d.month<7 then 1 else 0)
structure Operator where
 dateInFiscalYear : Date
 is7320Operator : Bool
 caAttributedGrossCents : Nat
 netProfitCents : Int
 validityAndAmountConfirmed : Bool
 deriving Repr,ToJson,FromJson
structure Annual where
 fiscalYearBeginning : Nat
 applies : Bool
 quarterCents : Nat
 fileBy : Option Date
 deriving Repr,DecidableEq,ToJson
def forYear (start caGross : Nat) (regulated : Bool) : Annual :=
 let taxed := start≥2028 && regulated
 ⟨start,taxed,if taxed then caGross else 0,
    if taxed then some ⟨start+1,7,31⟩ else none⟩
def operator (x : Operator) : Except String Annual := do
 if !x.dateInFiscalYear.valid || !x.validityAndAmountConfirmed then
  throw "Conditional simulation. Verify operation of this version, operator and California gross income for the full fiscal year."
 return forYear (fiscalStart x.dateInFiscalYear) x.caAttributedGrossCents x.is7320Operator
theorem not_in_2025 (d : Date) (p : Bool) (n : Nat) (h : d.year=2025) :
 (forYear (fiscalStart d) n p).applies=false ∧ (forYear (fiscalStart d) n p).quarterCents=0 := by
 have a : ¬fiscalStart d≥2028 := by unfold fiscalStart; omega
 simp [forYear,a]
theorem not_profit (x : Operator) (n : Int) : operator {x with netProfitCents:=n}=operator x := rfl
def beginning (year month day : Nat) : Operator := ⟨⟨year,month,day⟩,true,12000000,-500000,true⟩
def gainSanction (commercialKnowledge coveredPossession defenseCorporation : Bool) (n : Nat) :=
 if commercialKnowledge && coveredPossession && !defenseCorporation then
   some (if n≤3 then 5000 else 10000) else none
theorem protective_exception (known active : Bool) (n : Nat) :
 gainSanction known active true n=none := by simp [gainSanction]
def name_53000 : Article "CA:53000" :=
  ⟨CivicProperty.institution "Private Detention Facility Tax Law."⟩
def attribution_53001 : Article "CA:53001" :=
  ⟨onFacts (fun q : Date × Bool × Nat =>
    let (date,gov7320,caGross17071Or24271) := q
    (fiscalStart date,gov7320,caGross17071Or24271))⟩
def operator_53002 : Article "CA:53002" :=
  ⟨onFacts operator⟩
def procedure_53003 : Article "CA:53003" :=
  ⟨CivicProperty.institution "CDTFA administers under Fee Collection Procedures Law."⟩
def rules_53004 : Article "CA:53004" :=
  ⟨ResourceFee.regulate_47080.rule⟩
def fund_53005 : Article "CA:53005" :=
  ⟨onFacts (fun q : Nat × Nat × Nat × Option Bool × Bool × Bool =>
    let (gross,refunds,administration,ab2465Enacted,appropriated,immigrationRelatedServices) := q
    (gross-refunds-administration,ab2465Enacted.map (fun (b : Bool) => if b then "GOV 7300.3" else "RTC 53005"),appropriated && immigrationRelatedServices))⟩
def calendar_53006 : Article "CA:53006" :=
  ⟨onFacts (fun q : Nat × Bool =>
    let (fiscalStartYear,operatorCovered) := q
    (forYear fiscalStartYear 0 operatorCovered).fileBy)⟩
def enroll_53007 : Article "CA:53007" :=
  ⟨onFacts (fun operatorSubjectToPart : Bool => operatorSubjectToPart)⟩
def name_55001 : Article "CA:55001" :=
  ⟨CivicProperty.institution "Fee Collection Procedures Law."⟩
def included_55002 : Article "CA:55002" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (designatedPrivateGovernmentInterstate,us,permitted) := q
    designatedPrivateGovernmentInterstate || (us && permitted))⟩
def department_55003 : Article "CA:55003" :=
  ⟨authority_43007.rule⟩
def liable_55004 : Article "CA:55004" :=
  ⟨onFacts (fun owesCoveredFee : Bool => owesCoveredFee)⟩
def liable_55021 : Article "CA:55021" :=
  ⟨liable_55004.rule⟩
def secured_55022 : Article "CA:55022" :=
  ⟨security_43102.rule⟩
def examine_55302 : Article "CA:55302" :=
  ⟨examine_43502.rule⟩
def privacy_55305 : Article "CA:55305" :=
  ⟨Stamped.preparer_30455_5.rule⟩
def refusal_55361 : Article "CA:55361" :=
  ⟨omissions_43602.rule⟩
def records_55362 : Article "CA:55362" :=
  ⟨records_43603.rule⟩
def intent_55363 : Article "CA:55363" :=
  ⟨onFacts (fun willfulEvasionOrAttempt : Bool => if willfulEvasionOrAttempt then some (5000,[16,24,36]) else none)⟩
def tampering_55363_5 : Article "CA:55363.5" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Nat =>
    let (intentionalOffense,commercialKnowing,coveredSubjectAction,corporateProtectionOnly,amount) := q
    (intentionalOffense,gainSanction commercialKnowing coveredSubjectAction corporateProtectionOnly amount))⟩
def residual_55364 : Article "CA:55364" :=
  ⟨ordinary_43605.rule⟩
def period_55365 : Article "CA:55365" :=
  ⟨prosecute_45956.rule⟩
def disclosure_55381 : Article "CA:55381" :=
  ⟨onFacts (fun q : Bool × Bool × Bool × Bool × Bool =>
    let (associatedAgency,relevantFeeData,directlyInterestedListedPersonOrMarineAgent,unpaidAssessedDetails,otherDisclosureAuthorized) := q
    (associatedAgency && relevantFeeData,otherDisclosureAuthorized || (directlyInterestedListedPersonOrMarineAgent && unpaidAssessedDetails)))⟩
end TaxLaw.Environmental
