import TaxLaw.FireClaims
import TaxLaw.CompanyBusinessTests
import TaxLaw.CompanyChecks

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Disaster (Incident Route)
structure FireInState where
  records : ExclusionLaw.ProofRequest
  refundBarredAtEnactment : Bool
  overpaidSolelyFromThisExclusion : Nat
  refundFiled : Option California.Date
  deriving Repr, ToJson, FromJson
def fireProof (co : Bool) (route : Route) (x : FireInState) : Finding :=
  let p := x.records
  let v := ExclusionLaw.requestsMet co route p
  let conflict := co && route == .edison && p.payment.incident == .woolsey2018
  instructionIf (!conflict && p.ftbSeeksEntityRecords && v.isSome)
    (if route == .trust then "Provide annual list of names, addresses, dates and amounts." else "Supply payment records as FTB requests.") ++
    instructionIf (route == .general && p.taxpayerSeeksEntityRecords && v.isSome) "Supply payment records to the qualified claimant." ++
    reviewIf (v == some false) "A requested entity or claimant response is outstanding." ++
    reviewIf (conflict && p.ftbSeeksEntityRecords) "Corporate payer definition references Thomas Fire subparagraphs only. Review Woolsey records duty."
def fireRefund (co : Bool) (r : Route) (f : FireInState) : Option Nat := do
  let date ← f.refundFiled
  ExclusionLaw.overcomeBar co r ⟨f.records.payment,f.refundBarredAtEnactment,f.overpaidSolelyFromThisExclusion,date⟩
def fireConditions (co : Bool) (r : Route) (f : FireInState) : List Finding :=
  let x := f.records.payment
  let ok := Disaster.qualifies co r x
  let n := amountIf ok x.amount
  let yes := instructionIf ok
  let record := fireProof co r f
  let house := amountIf (ok && x.ownershipOfRealProperty) x.amount
  let home := amountIf (ok && x.residence && !co) x.amount
  let store := amountIf (ok && x.placeOfBusiness) x.amount
  let location := fun (i : Incident) (business : Bool) =>
    let payment := fun b => amountIf (ok && x.incident == i && b) x.amount
    [payment x.ownershipOfRealProperty] ++ (if co then [] else [payment x.residence]) ++
      (if business then [payment x.placeOfBusiness] else [])
  let old := [record,yes "Prior taxable periods also eligible.",optionalAmount (fireRefund co r f)]
  let common := [n,yes "Test statutory payer, place, loss and receipt.",n,
                 yes (if r == .trust || r == .edison then "Expenses incurred and paid." else "Expenses incurred or paid.")]
  common ++ match r with
    | .trust => location .butte2015 false ++ location .northBay2017 false ++ location .camp2018 false ++
        old ++ [dateIf true ⟨2028,1,1⟩]
    | .edison => location .thomas2017 true ++ location .woolsey2018 true ++
        [instructionIf (ok && (!co || x.incident == .thomas2017)) "Settlement entity within paragraph (3)."] ++
        old ++ [dateIf true ⟨2027,12,1⟩]
    | .kincade | .zogg =>
        [house,store,yes "Settlement paid by PG&E or a subsidiary.",record,dateIf true ⟨2028,12,1⟩]
    | .general => (if co then [house,store] else [house,home,store]) ++
        [yes "California wildfire under Governor or Stafford declaration.",yes "Settlement entity.",record,
         instructionIf (ok && f.records.taxpayerAskedForNecessaryInfo) "Provide necessary information as prescribed.",
         dateIf true ⟨2030,12,1⟩]
def stateFireFile (r : Route) : FireInState := ⟨ExclusionLaw.requested r,false,0,none⟩
def reopenedFire (day : Nat) : FireInState :=
  let p := ExclusionLaw.claimDate .trust day
  let r := {ExclusionLaw.requested .trust with payment := p.claim}
  ⟨r,true,p.overpaymentFromApplyingThisSection,some p.filed⟩
theorem old_fire_claim_window :
    fireRefund true .trust (reopenedFire 28) = some 800 ∧
    fireRefund false .trust (reopenedFire 29) = some 0 ∧
    ExclusionLaw.requestsMet true .edison (stateFireFile .edison).records = none :=
  by decide +kernel
structure TaxableBusinessAward where
  company : Corp.Corporation2025
  payment : Disaster.Claim
  otherwiseOrdinaryBusinessEarningsAndNoDuplicatedExpenses : Bool
  taxAndApportionmentFactsReflectThisReceipt : Bool
  deriving Repr, ToJson, FromJson
structure BusinessAwardTaxes where
  claimedExclusion : Nat
  applicable : List Route
  taxes : CompanyTaxes
  deriving Repr, DecidableEq, ToJson
def awardOnCompanyReturn (x : TaxableBusinessAward) : Option BusinessAwardTaxes := do
  let p := x.payment
  guard (x.otherwiseOrdinaryBusinessEarningsAndNoDuplicatedExpenses &&
         x.taxAndApportionmentFactsReflectThisReceipt && p.taxYear == 2025 && p.relatesToCAFire)
  let excluded := Disaster.excludedCA true p
  let base := {x.company with
    operatingProfit := x.company.operatingProfit+p.amount,
    stateAdjustmentBeforeSourcing := x.company.stateAdjustmentBeforeSourcing-excluded}
  let r ← (Corp.calculate base).toOption
  return ⟨excluded,Disaster.routes true p,companyTaxLines r⟩
def corporateRouteCode : Route → String
  | .trust => "24309.3"
  | .edison => "24309.1"
  | .general => "24309.2"
  | .kincade => "24309.6"
  | .zogg => "24309.7"
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)
def taxableFireRule (k : String) (x : TaxableBusinessAward) : Option (Resolution BusinessAwardTaxes) := do
  let v ← awardOnCompanyReturn x
  guard (["US:11","23151"].contains k || (v.applicable.map corporateRouteCode).contains k)
  return .onlyWhen true v v
theorem taxableFire_cases (k : String) (x : TaxableBusinessAward) (v : BusinessAwardTaxes) :
    resolve (taxableFireRule k) x = some v ↔ permits (taxableFireRule k) x v := prescribed_effect _ _ _
def shopRecovery (paid : Bool) : TaxableBusinessAward :=
  let p := {ExclusionLaw.incidentFacts .trust with expensesPaid := paid}
  ⟨Cases.company,p,true,true⟩
def recoveryAmounts (paid : Bool) :=
  (awardOnCompanyReturn (shopRecovery paid)).map (fun r =>
     (r.applicable,r.claimedExclusion,r.taxes.californiaTax,r.taxes.federalTax))
set_option maxRecDepth 50000 in
theorem fire_trust_overlap_excluded_once :
    recoveryAmounts true = some ([.trust,.general],30000,8840,25444) ∧
    recoveryAmounts false = some ([.general],30000,8840,25444) :=
  by constructor <;> decide +kernel
end TaxLaw.CorporateEarningsLaw
