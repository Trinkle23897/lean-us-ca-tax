import TaxLaw.DifferentLiens
namespace TaxLaw.ExciseSecurity
open SourceReading Procedure Merchants Lean
structure StatutoryBasis where
 basis : LienDate
 unpaidIncludingCosts : Nat
 due : Date
 finalDay : Date
 wasteFollowingDay45151 : Option Date
inductive Kind where
 | usual | surcharge | waste | oil | tank
 deriving DecidableEq
def startWhen (p : Kind) (x : StatutoryBasis) : Option Date :=
 if p = .tank then some x.due else
 match x.basis with
 | .disclosed r d =>
   if r.stamp<d.stamp then some (if p = .waste ∨ p = .oil then x.due else d)
   else if p = .waste then x.wasteFollowingDay45151.map (fun w => later r (some w))
   else some r
 | .jeopardyMailedOrIssued d => some (if p = .surcharge then x.finalDay else d)
 | .otherFinal d => some d
def statutoryLien (p : Kind) (x : StatutoryBasis) : Except String (Option (Date × Nat)) :=
 if x.unpaidIncludingCosts=0 then .ok none else
 match startWhen p x with
 | none => .error "Resolve the year following the section 45151 fee due date."
 | some d => .ok (some (d,x.unpaidIncludingCosts))
theorem paid_cannot_attach (p : Kind) (x : StatutoryBasis) (h : x.unpaidIncludingCosts = 0) :
 statutoryLien p x = .ok none := by simp [statutoryLien,h]
def debtAction (limit : Nat) (due late today : Date) (applicableNoticeLien : Bool) :=
 withinMonths due limit today || withinMonths late limit today || applicableNoticeLien
def collectionDuty (necessaryDeficiencySuit requested : Bool) :=
 (necessaryDeficiencySuit,necessaryDeficiencySuit && requested)
structure EntryDates where
 judgmentDay : Date
 recordedDay : Date
 timber : Bool
 countyRealty : Bool
 discharged : Bool
 deriving ToJson,FromJson,Repr
structure Duration where
 attached : Date
 originalExpiry : Date
 deriving ToJson,Repr,DecidableEq
def clock (timber : Bool) (judgment recorded : Date) :=
 months (if timber then judgment else recorded) 120
theorem timber_starts_at_judgment (judgment first second : Date) :
 clock true judgment first = clock true judgment second := by rfl
theorem alcohol_starts_at_recording (first second recorded : Date) :
 clock false first recorded = clock false second recorded := by rfl
def spanLien (s : EntryDates) : Except String (Option Duration) := do
 let endAt := clock s.timber s.judgmentDay s.recordedDay
 if !s.judgmentDay.valid || !s.recordedDay.valid || s.recordedDay.stamp < s.judgmentDay.stamp then
   throw "Confirm judgment and recording dates."
 return if !s.countyRealty || s.discharged || s.recordedDay.stamp > endAt.stamp then none
   else some ⟨s.recordedDay,endAt⟩
def sampleEntry (timber : Bool) : EntryDates :=
 ⟨⟨2024,5,14⟩,⟨2025,10,1⟩,timber,true,false⟩
def perfected_30322 : Article "CA:30322" :=
  ⟨onFacts (statutoryLien .usual)⟩
def perfected_32363 : Article "CA:32363" :=
  ⟨perfected_30322.rule⟩
def perfected_40158 : Article "CA:40158" :=
  ⟨onFacts (statutoryLien .surcharge)⟩
def perfected_41124_1 : Article "CA:41124.1" :=
  ⟨perfected_40158.rule⟩
def perfected_43413 : Article "CA:43413" :=
  ⟨perfected_30322.rule⟩
def perfected_45451 : Article "CA:45451" :=
  ⟨onFacts (statutoryLien .waste)⟩
def perfected_46421 : Article "CA:46421" :=
  ⟨onFacts (statutoryLien .oil)⟩
def perfected_55141 : Article "CA:55141" :=
  ⟨perfected_30322.rule⟩
def perfected_60445 : Article "CA:60445" :=
  ⟨perfected_30322.rule⟩
def perfected_7872 : Article "CA:7872" :=
  ⟨perfected_30322.rule⟩
def perfected_8996 : Article "CA:8996" :=
  ⟨perfected_30322.rule⟩
def perfected_38532 : Article "CA:38532" :=
  ⟨perfected_30322.rule⟩
def perfected_50123 : Article "CA:50123" :=
  ⟨onFacts (statutoryLien .tank)⟩
def bring_11471 : Article "CA:11471" :=
  ⟨onFacts (fun q : Date × Date × Date × Bool =>
    let (due,delinquent,today,qualifyingLien) := q
    debtAction 48 due delinquent today qualifyingLien)⟩
def bring_38511 : Article "CA:38511" :=
  ⟨onFacts (fun q : Date × Date × Date × Bool =>
    let (due,delinquent,today,qualifyingLien) := q
    debtAction 36 due delinquent today qualifyingLien)⟩
def bring_60421 : Article "CA:60421" :=
  ⟨bring_38511.rule⟩
def bring_8971 : Article "CA:8971" :=
  ⟨bring_38511.rule⟩
def afterDetermined_40141 : Article "CA:40141" :=
  ⟨onFacts (fun q : Date × Date × Option Date =>
    let (due,today,article3to5Due) := q
    withinMonths due 120 today || article3to5Due.any (fun d : Date => d.stamp ≤ today.stamp))⟩
def afterDetermined_41115 : Article "CA:41115" :=
  ⟨afterDetermined_40141.rule⟩
def transmit_30301 : Article "CA:30301" :=
  ⟨onFacts (fun q : Date × Option Date × Date × Bool =>
    let (due,lastRecorded7171,today,sent) := q
    let authorized := withinMonths due 36 today || lastRecorded7171.any (fun d => withinMonths d 120 today); (authorized,authorized && sent))⟩
def duty_32351 : Article "CA:32351" :=
  ⟨onFacts (fun q : Bool × Bool =>
    let (deficiency,request) := q
    collectionDuty deficiency request)⟩
def duty_43401 : Article "CA:43401" :=
  ⟨duty_32351.rule⟩
def duty_45401 : Article "CA:45401" :=
  ⟨duty_32351.rule⟩
def duty_50121 : Article "CA:50121" :=
  ⟨duty_32351.rule⟩
def duty_46411 : Article "CA:46411" :=
  ⟨duty_32351.rule⟩
def duty_55121 : Article "CA:55121" :=
  ⟨duty_32351.rule⟩
def service_11475 : Article "CA:11475" :=
  ⟨onFacts (fun q : Bool × Bool × Bool =>
    let (ordinary,clerkOrAgent,registeredToOffice) := q
    ordinary || clerkOrAgent && registeredToOffice)⟩
def service_38515 : Article "CA:38515" :=
  ⟨serveUse.rule⟩
def service_40145 : Article "CA:40145" :=
  ⟨onFacts (fun ordinaryService : Bool => ordinaryService)⟩
def service_41119 : Article "CA:41119" :=
  ⟨serveUse.rule⟩
def attachWithoutBond_38513 : Article "CA:38513" :=
  ⟨direct (fun inAction : Bool => inAction) (fun _ => "Attachment may issue without prior bond or affidavit")⟩
def attachWithoutBond_40143 : Article "CA:40143" :=
  ⟨attachWithoutBond_38513.rule⟩
def attachWithoutBond_41117 : Article "CA:41117" :=
  ⟨attachWithoutBond_38513.rule⟩
def primaFacie_11474 : Article "CA:11474" :=
  ⟨onFacts (fun q : Bool × Amounts =>
    let (boardCertificateOfDelinquency,a) := q
    if boardCertificateOfDelinquency then some (full a,"Prima facie levy or determination, delinquency and compliance") else none)⟩
def primaFacie_30303 : Article "CA:30303" :=
  ⟨primaFacie_11474.rule⟩
def primaFacie_41118 : Article "CA:41118" :=
  ⟨primaFacie_11474.rule⟩
def primaFacie_60423 : Article "CA:60423" :=
  ⟨primaFacie_11474.rule⟩
def primaFacie_8973 : Article "CA:8973" :=
  ⟨primaFacie_11474.rule⟩
def primaFacie_32352 : Article "CA:32352" :=
  ⟨primaFacie_11474.rule⟩
def primaFacie_43402 : Article "CA:43402" :=
  ⟨primaFacie_11474.rule⟩
def primaFacie_46412 : Article "CA:46412" :=
  ⟨primaFacie_11474.rule⟩
def primaFacie_55122 : Article "CA:55122" :=
  ⟨primaFacie_11474.rule⟩
def primaFacie_45402 : Article "CA:45402" :=
  ⟨primaFacie_11474.rule⟩
def primaFacie_50122 : Article "CA:50122" :=
  ⟨onFacts (fun q : Bool × Amounts =>
    let (boardCertificateOfDelinquency,a) := q
    if boardCertificateOfDelinquency then some (a.tax + a.penalty,"Prima facie levy or determination, delinquency and compliance") else none)⟩
def fileJudgment_32361 : Article "CA:32361" :=
  ⟨onFacts (fun x : Claim => if combined x > 0 && x.completeCertificateFiled then some (combined x,x.filingDay) else none)⟩
def abstract_32362 : Article "CA:32362" :=
  ⟨onFacts (fun x : EntryDates => spanLien {x with timber := false})⟩
def abstract_38523 : Article "CA:38523" :=
  ⟨onFacts (fun x : EntryDates => spanLien {x with timber := true})⟩
def fileTimber_38521 : Article "CA:38521" :=
  ⟨onFacts (fun q : Bool × Date × Date =>
    let (unpaid,due,today) := q
    unpaid && withinMonths due 36 today)⟩
def judgment_38522 : Article "CA:38522" :=
  ⟨clerkEnters.rule⟩
def execute_38524 : Article "CA:38524" :=
  ⟨Merchants.execution.rule⟩
def mayRequest_7861 : Article "CA:7861" :=
  ⟨onFacts (fun q : Amounts × Nat =>
    let (a,costs) := q
    full a + costs)⟩
def sacramento_7862 : Article "CA:7862" :=
  ⟨direct (fun controllerWrittenRequest : Bool => controllerWrittenRequest) (fun _ => "AG must sue for amounts and costs in Sacramento County")⟩
def additional_7863 : Article "CA:7863" :=
  ⟨onFacts (fun q : Nat × Nat =>
    let (owed,accepted) := q
    owed - accepted)⟩
def supplier_7865 : Article "CA:7865" :=
  ⟨onFacts (fun q : Bool × Amounts × Nat =>
    let (certificate,a,costs) := q
    if certificate then some (full a + costs,full a,"Prima facie delinquency, debt and compliance") else none)⟩
end TaxLaw.ExciseSecurity
