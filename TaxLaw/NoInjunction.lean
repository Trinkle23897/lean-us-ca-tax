import TaxLaw.PostJudgmentRate
namespace TaxLaw.LiteralLaw
open Lean
inductive PreventLaw where
  | propertyAssess | insurance | sales | soughtTax | lower | officeTax | officeFee | local | diesel | motorTax | useExcise
  deriving DecidableEq,Repr,ToJson,FromJson
def PreventLaw.intro : PreventLaw → String
  | .propertyAssess | .sales | .soughtTax | .useExcise => ", or proceeding in any court against this State or against any officer of the State"
  | .insurance => " or proceeding in any court against this State or against any officer of the State"
  | .lower | .diesel | .motorTax => ", or proceeding in any court against this state or against any officer of the state"
  | .officeTax | .officeFee => ", or proceeding in any court against this state or against any office of the state"
  | .local => ", or proceeding in any court against any county, municipality, or district, or any officer thereof,"
def PreventLaw.prohibition : PreventLaw → String
  | .propertyAssess => "under this part the assessment of property or the collection of any amount required to be collected."
  | .insurance => "the assessment or collection under this part of any tax or any amount of tax required to be collected."
  | .sales | .lower => "the collection under this part of any tax or any amount of tax required to be collected."
  | .soughtTax | .officeTax => "the collection of any tax sought to be collected."
  | .officeFee => "the collection of any fee sought to be collected."
  | .local => "the collection of property taxes sought to be collected. In the case of a collection of taxes pursuant to a bankruptcy proceeding, the county may request a reasonable amount of attorney’s fees."
  | .diesel => "the collection under this part of any tax or other amounts required to be collected or to prevent or enjoin the revocation of any permit issued under this part or any other action whereby it is sought to enforce the payment of any tax or other amounts required to be paid."
  | .motorTax => "the collection under this part of any tax determined by the board."
  | .useExcise => "the collection under this part of any excise tax or other amounts required to be collected or to prevent or enjoin the revocation of any permit issued under this part or any other action whereby it is sought to enforce the payment of any excise tax or other amounts required to be paid."
def PreventLaw.text (w : PreventLaw) := [
  "No injunction or writ of mandate or other legal or equitable process shall issue in any suit, action" ++ w.intro ++ " to prevent or enjoin " ++ w.prohibition]

inductive Named where
  | state | stateOfficer | stateOffice | countyMunicipalityDistrictOrOfficer | other
  deriving DecidableEq,Repr,ToJson,FromJson
inductive Phase where | assess | collect | revokePermit | enforcePayment | other
  deriving DecidableEq,Repr,ToJson,FromJson
inductive Object where | propertyTax | otherTax | excise | requiredTaxAmount | requiredOtherAmount | fee | other
  deriving DecidableEq,Repr,ToJson,FromJson
def Object.tax (o : Object) := [Object.propertyTax,.otherTax,.excise].contains o
def Object.amount (o : Object) := o == .requiredOtherAmount || o == .requiredTaxAmount
structure Process where
  asksCourtToPrevent : Bool
  against : Named
  which : Phase
  object : Object
  fallsUnderPart : Bool
  amountRequiredForCollection : Bool
  taxDeterminedByBoard : Bool
  collectionOfTaxesPursuantToBankruptcy : Bool
  deriving Repr,ToJson,FromJson

-- Some printed provisions say office, some say officer. Resolve
-- a disputed status before assigning a Named category.
def namedParty (w : PreventLaw) (d : Named) :=
  if w == .local then d == .countyMunicipalityDistrictOrOfficer else
  d == .state || (if w == .officeTax || w == .officeFee then d == .stateOffice else d == .stateOfficer)
def prevents (w : PreventLaw) (x : Process) : Bool :=
  let collect := x.which == .collect
  let o := x.object
  let taxAmount := o.tax || o == .requiredTaxAmount
  match w with
  | .propertyAssess => x.fallsUnderPart && ((x.which == .assess && o == .propertyTax) ||
      (collect && x.amountRequiredForCollection))
  | .insurance => x.fallsUnderPart && (collect || x.which == .assess) && taxAmount
  | .lower | .sales => x.fallsUnderPart && collect && taxAmount
  | .officeTax | .soughtTax => collect && o.tax
  | .officeFee => collect && o == .fee
  | .motorTax => x.fallsUnderPart && collect && o.tax && x.taxDeterminedByBoard
  | .diesel | .useExcise => x.fallsUnderPart && (x.which == .revokePermit ||
      ((collect || x.which == .enforcePayment) && (o.amount || (if w == .diesel then o.tax else o == .excise))))
  | .local => collect && o == .propertyTax
structure ReliefBar where
  processForbidden : Bool
  countyMayRequestReasonableAttorneyFees : Bool
  deriving Repr,DecidableEq,ToJson
def prevent (w : PreventLaw) (x : Process) : ReliefBar :=
  ⟨x.asksCourtToPrevent && namedParty w x.against && prevents w x,
    w == .local && x.collectionOfTaxesPursuantToBankruptcy⟩
def PreventBasis (w : PreventLaw) (x : Process) (y : ReliefBar) :=
  (y.processForbidden ↔ x.asksCourtToPrevent ∧ namedParty w x.against ∧ prevents w x) ∧
  (y.countyMayRequestReasonableAttorneyFees ↔ w = .local ∧ x.collectionOfTaxesPursuantToBankruptcy)
theorem proceedings (w : PreventLaw) (x : Process) (y : ReliefBar) :
    prevent w x = y ↔ PreventBasis w x y := by
  cases y; simp [prevent,PreventBasis];grind
theorem sales_process (x : Process) :
    (prevent .sales x).processForbidden ↔ x.asksCourtToPrevent ∧
       (x.against = .state ∨ x.against = .stateOfficer) ∧ x.fallsUnderPart ∧
          x.which = .collect ∧ (x.object.tax ∨ x.object = .requiredTaxAmount) := by
  simp [prevent,prevents,namedParty,and_assoc]
def preventReading (w : PreventLaw) : Reading Process ReliefBar :=
  ⟨w.text,fun x => some (prevent w x),PreventBasis w,by simp [proceedings]⟩
end TaxLaw.LiteralLaw
