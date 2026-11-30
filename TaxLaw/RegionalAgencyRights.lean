import TaxLaw.DistrictOrdinance
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

inductive AllocatingAgency where
  | city | county | cityAndCounty | redevelopment | district | other
  deriving Repr, DecidableEq, ToJson, FromJson
def cityOrCountyAgency (k : AllocatingAgency) :=
  k == .city || k == .county || k == .cityAndCounty
def burnsAgency (k : AllocatingAgency) := cityOrCountyAgency k || k == .redevelopment
inductive RegionalEffect where
  | instruction (rule : String)
  | review (issue : String)
  | cents (amount : Int)
  | fractionalCents (numerator : Int) (denominator : Nat)
  | percent (numerator denominator : Nat)
  | deadline (date : Date)
  | begins (date : Date)
  | quarters (number : Nat)
  deriving Repr, ToJson, DecidableEq
def regionalMoney (a : Rat) : RegionalEffect :=
  if a.den == 1 then .cents a.num else .fractionalCents a.num a.den
def regionalRow (b : Bool) (s : String) : List (Norm RegionalEffect) :=
  [clause b False (.instruction s)]
def regionalAmount (b : Bool) (n : Nat) : List (Norm RegionalEffect) :=
  [clause b False (.cents n)]
structure LocalJurisdiction where
  agency : AllocatingAgency
  supervisorsActed : Bool
  authorizedUnderPartOrInConformity : Bool
  leviesUnderPart : Bool
  taxLeviedInConformity : Bool
  agreementForStateAdministration : Bool
  inquiryInWriting : Bool
  collectedOnBehalfCents : Nat
  charges7204_3Cents : Nat
  rightsServicesCostCents : Nat
  deriving Repr, ToJson, FromJson
def rightsServiceNet (x : LocalJurisdiction) : Int :=
  (x.collectedOnBehalfCents : Int) - x.charges7204_3Cents - x.rightsServicesCostCents
def localRightsRows (key : String) (x : LocalJurisdiction) : Plan RegionalEffect :=
  let authorized := x.authorizedUnderPartOrInConformity
  let administered := x.agreementForStateAdministration
  let tax := (authorized && x.leviesUnderPart) || x.taxLeviedInConformity
  match key with
  | "7200" => ⟨key,[regionalRow true "Bradley-Burns Uniform Local Sales and Use Tax Law."]⟩
  | "7201" => ⟨key,[regionalRow
      ((x.agency == .county || x.agency == .cityAndCounty) && x.supervisorsActed)
      "County may adopt a sales and use tax in accordance with this part."]⟩
  | "7207" => ⟨key,[regionalRow (cityOrCountyAgency x.agency)
      "The local government retains discretion whether to levy or increase a sales or use tax."]⟩
  | "7221" => ⟨key,[regionalRow true "Bradley-Burns Bill of Rights."]⟩
  | "7222" => ⟨key,[regionalRow true "Definitions for the Bradley-Burns Bill of Rights.",
       regionalRow administered "State administration agreement is a contract.",
       regionalRow authorized "Agency is a local jurisdiction.",
       regionalRow tax "The levy is a local tax."]⟩
  | "7223" => ⟨key,[regionalRow true "Legislative findings on services and oversight.",
       regionalRow (authorized && administered)
         "Jurisdiction can depend on informative and responsive services from Board staff.",
       regionalRow authorized "Provide open, uniform and consistent administration for local audit oversight and accountability."]⟩
  | "7224" => ⟨key,[regionalRow authorized "Right to uniform administration."]⟩
  | "7225" => ⟨key,[regionalRow authorized "May rely on Board written information and answers. Right to prompt and accurate responses." ++
       regionalRow (authorized && x.inquiryInWriting) "Provide a written reply and resolution."]⟩
  | _ => ⟨key,[[clause authorized False (.cents x.rightsServicesCostCents),
       clause authorized False (.cents (rightsServiceNet x)),
       clause authorized False (.instruction "Deduct service costs from collected revenues in addition to §7204.3 charges.")]]⟩
def supervisorsExample : LocalJurisdiction :=
  ⟨.county,true,true,true,true,true,true,45000000,120000,10000⟩

structure TransmittalPeriod where
  agency : AllocatingAgency
  contract : Bool
  quarterContaining : Date
  transmittedOn : List Date
  asPromptlyAsFeasible : Bool
  incorrectlyDistributedOn : Date
  discoveredOn : Date
  wrongRecipient : Bool
  taxCents : Nat
  penaltyCents : Nat
  interestCents : Nat
  deriving Repr, ToJson, FromJson
def periodicTransfers (t : TransmittalPeriod) :=
  (t.transmittedOn.filter (fun d => d.valid && quarterNumber d == quarterNumber t.quarterContaining)).length
def correctRecipient (t : TransmittalPeriod) :=
  t.wrongRecipient && t.incorrectlyDistributedOn.valid && t.discoveredOn.valid &&
    Local.redistribute t.incorrectlyDistributedOn t.discoveredOn
def periodicTransferRows (key : String) (t : TransmittalPeriod) : Plan RegionalEffect :=
  let subject := if key == "7271" then t.agency == .district else burnsAgency t.agency
  let due := subject && t.contract
  let met := t.quarterContaining.valid && periodicTransfers t ≥ 2 && t.asPromptlyAsFeasible
  ⟨key,[[clause due False (.instruction "Periodically transmit all taxes collected under contract as promptly as feasible, at least twice each calendar quarter."),
    clause (due && met) False (.instruction "Timing and quarterly frequency requirements satisfied."),
    clause (due && !met) False (.review "Check timely, twice-quarterly transmittals to this agency.")]]⟩
def redistributionRows (key : String) (t : TransmittalPeriod) : Plan RegionalEffect :=
  let subject := if key == "7269" then t.agency == .district else cityOrCountyAgency t.agency
  let timely := subject && correctRecipient t
  ⟨key,[[clause timely False (.cents (t.taxCents+t.penaltyCents+t.interestCents)),
    clause timely False (.instruction "Board may redistribute these misdirected amounts to the entitled agency."),
    clause (subject && t.discoveredOn.valid && t.wrongRecipient) False
      (.begins (quarterStart (quarterNumber t.discoveredOn-2)))]]⟩
def regionalTransferExample (district : Bool) : TransmittalPeriod :=
  ⟨if district then .district else .city,true,⟨2025,10,1⟩,[⟨2025,10,10⟩,⟨2025,12,8⟩],
    true,⟨2025,4,1⟩,⟨2025,12,18⟩,true,100000,2000,320⟩
theorem two_quarters_and_services :
    correctRecipient (regionalTransferExample true) ∧
    ¬correctRecipient {regionalTransferExample false with incorrectlyDistributedOn := ⟨2025,3,31⟩} ∧
    periodicTransfers (regionalTransferExample false) = 2 ∧
    rightsServiceNet supervisorsExample = 44870000 := by decide +kernel
end TaxLaw.StateProcedureLaw
