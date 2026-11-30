import TaxLaw.IncomeFromRestrictedProperty
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure ExpiringProperty where
  annual : IncomeCapitalization
  notice : RestrictedLand.Notice
  servedPerStatute : Bool
  rescinded : Bool
  hearing50285 : Bool
  yearsToExpiry : Nat
  newlyRestrictedValue : Option Nat
  subject110_1AtExpiry : Bool
  deriving Repr, ToJson, FromJson
def nonrenewalPending (x : ExpiringProperty) :=
  x.servedPerStatute && x.notice != .renewing && x.yearsToExpiry>0 && !x.rescinded
def applyNonrenewal (x : ExpiringProperty) :=
  let p := x.annual
  nonrenewalPending x && ((historicalUnit p && x.hearing50285) ||
    (openIncomeUnit p && usualRestriction p.title && RestrictedLand.startAg x.notice x.yearsToExpiry))
def valueAtExpiry (x : ExpiringProperty) :=
  x.newlyRestrictedValue.getD (if x.subject110_1AtExpiry then x.annual.unrestricted110_1 else x.annual.unrestricted110)
def expirationValue (x : ExpiringProperty) : Option Rat := do
  guard (applyNonrenewal x)
  let v ← incomeUnderRestriction x.annual
  let i ← interestAtLien x.annual
  let result := RestrictedLand.discount ⟨v.num.natAbs,v.den⟩ (valueAtExpiry x) i x.yearsToExpiry
  return (result.top : Rat)/result.bottom
def endingContractRows (src : String) (x : ExpiringProperty) : Plan RegionalEffect :=
  let historic := src == "439.3"
  let category := if historic then historicalUnit x.annual else openIncomeUnit x.annual && usualRestriction x.annual.title
  let notified := category && nonrenewalPending x
  let active := notified && applyNonrenewal x
  let released := valueAtExpiry x
  let initial := incomeUnderRestriction x.annual
  let finalValue := expirationValue x
  let discount := finalValue.bind (fun v => initial.map (v-·))
  ⟨src,[regionalRow notified "Apply special nonrenewal schedule when triggered.",
    regionalRow (notified && !active) (if historic then "Await 50285 hearing." else "Protested public notice waits until less than six years remain.") ++
      parcelTest active,regionalRow active "Recompute annually until expiry." ++ seek (active && finalValue.isNone) "Verify capitalization inputs.",
    regionalAmount active released,optionPrice active initial,
    optionPrice active (initial.map fun v => (released : Rat)-v),
    optionPrice active discount,optionPrice active finalValue,
    optionPrice active (finalValue.map (assessmentPortion x.annual))]⟩
def expiringFarm : ExpiringProperty := ⟨orchardCash,.byPublicOrNonprofit true,true,false,false,1,some 110300000,true⟩
theorem protested_six_year_term :
    expirationValue expiringFarm = some 110000000 ∧
    applyNonrenewal {expiringFarm with yearsToExpiry := 6} = false ∧
    applyNonrenewal {expiringFarm with yearsToExpiry := 5} = true ∧
    applyNonrenewal {expiringFarm with annual := restoredHall} = false := by decide +kernel
end TaxLaw.StateProcedureLaw
