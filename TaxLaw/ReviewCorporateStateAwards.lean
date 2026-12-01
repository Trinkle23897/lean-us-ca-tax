import TaxLaw.ReviewEvidence
import TaxLaw.CaliforniaProgramGrants
import TaxLaw.FireClaims

namespace TaxLaw.ReviewCorporate
open CodeConstructionLaw ReviewEvidence
open Lean (FromJson ToJson)

open CorporateEarningsLaw (BusinessRelief businessReliefApplies preservationSupported rolloverGrant)

/-- Enter only expenses otherwise allowable under the relevant taxing part.
    Separately allocate the share traceable to the excluded venue grant. -/
structure VenueExpenses where
  basis : BusinessRelief
  allocatedToExemptGrantDollars : Option Nat
  deriving Repr, ToJson, FromJson

def venueCosts (x : VenueExpenses) : Option Nat := do
  let total := x.basis.deductionsVerifiedOtherwiseAllowable
  if preservationSupported x.basis then return total
  let assigned ← x.allocatedToExemptGrantDollars
  guard (assigned <= total)
  return total - assigned

def venueDeductions (company : Bool) (x : VenueExpenses) : List (Norm Effect) :=
  let valid := businessReliefApplies company [.venue9009a] x.basis
  let ordinary := preservationSupported x.basis
  let allowed := venueCosts x
  [clause valid False (.units "excluded venue grant dollars" x.basis.grant.amount),
   clause valid (!ordinary) (.right "Preserve otherwise allowable expenses, basis and tax attributes. Apply pass-through treatment."),
   clause (valid && !ordinary) False (.reference (if company then "CA:24425" else "CA:17280")),
   clause (valid && !ordinary) False (.barred "CAA section 278(d)(2) expense and basis protection and (d)(3) pass-through rule."),
   clause (valid && allowed.isNone) False (.missing "Amount of otherwise allowable expense allocated to the exempt grant."),
   clause (valid && allowed.isSome) False (.units "deductible dollars" (allowed.getD 0)),
   clause (valid && allowed.isSome) False
     (.units "disallowed dollars" (x.basis.deductionsVerifiedOtherwiseAllowable - allowed.getD 0 : Nat))]

def venueSupplement (company : Bool) : Rule :=
  rule (venueDeductions company) ⟨rolloverGrant .venue9009a 7501, some 5000⟩

theorem separate_expenses_at_twenty_five_percent :
    venueCosts ⟨rolloverGrant .venue9009a 7501, some 5000⟩ = some 700 ∧
    venueCosts ⟨rolloverGrant .venue9009a 7500, some 5000⟩ = some 5700 ∧
    venueCosts ⟨rolloverGrant .venue9009a 7501, none⟩ = none ∧
    venueCosts ⟨rolloverGrant .venue9009a 7500, none⟩ = some 5700 := by decide +kernel

-- Reporting is separate from the exclusion. One request may be satisfied
-- while another response, owed by a different party, is outstanding.
def requestedRecord (asked fulfilled : Bool) (what : String) : List (Norm Effect) :=
  [clause asked False (.finding what fulfilled), clause asked fulfilled (.duty what)]

def generalFireProof (company : Bool) (p : ExclusionLaw.ProofRequest) : List (Norm Effect) :=
  let q := Disaster.qualifies company .general p.payment
  [clause q False (.units "excluded payment dollars" p.payment.amount)] ++
    requestedRecord (q && p.ftbSeeksEntityRecords) p.furnishedAsFTBRequests
      "Settlement entity supplies payment documentation as requested by FTB." ++
    requestedRecord (q && p.taxpayerSeeksEntityRecords) p.furnishedAsTaxpayerRequests
      "Settlement entity supplies payment documentation as requested by qualified claimant." ++
    requestedRecord (q && p.taxpayerAskedForNecessaryInfo) p.taxpayerProvidedAllPrescribedInformation
      "Claimant provides necessary information in FTB's prescribed form and manner."

def generalProofSupplement (company : Bool) : Rule :=
  rule (generalFireProof company) (ExclusionLaw.requested .general)

theorem duty_only_when_response_outstanding (asked fulfilled : Bool) (description : String) :
    .enacted (.duty description) ∈ (requestedRecord asked fulfilled description).map judge ↔
        asked ∧ ¬fulfilled := by
  cases asked <;> cases fulfilled <;> simp [requestedRecord,judge,clause]

def woolseyHasGeneralDuty (p : ExclusionLaw.ProofRequest) :=
  Disaster.qualifies true .general p.payment && p.ftbSeeksEntityRecords

def edisonProof (p : ExclusionLaw.ProofRequest) : List (Norm Effect) :=
  let old := Disaster.qualifies true .edison p.payment
  let thomas := old && p.payment.incident == .thomas2017
  let woolsey := old && p.payment.incident == .woolsey2018
  let general := Disaster.qualifies true .general p.payment
  [clause (old || general) False (.units "payment excluded once, dollars" p.payment.amount),
   clause (old && p.ftbSeeksEntityRecords) False
     (.finding "Payment described by the A/B cross-reference in RTC 24309.1(b)(3)." thomas),
   clause (woolsey && p.ftbSeeksEntityRecords) general
     (.conflict "Corporate text cites only Thomas (A) and (B). FTB's SB 1246 analysis describes both fires."),
   clause general False (.reference "CA:24309.2")] ++
    requestedRecord ((thomas && p.ftbSeeksEntityRecords) || woolseyHasGeneralDuty p)
      p.furnishedAsFTBRequests "Settlement entity supplies payment documents as FTB requests." ++
    requestedRecord (general && p.taxpayerSeeksEntityRecords) p.furnishedAsTaxpayerRequests
      "Settlement entity documents the payment for the qualified claimant." ++
    requestedRecord (general && p.taxpayerAskedForNecessaryInfo) p.taxpayerProvidedAllPrescribedInformation
      "Claimant provides necessary information prescribed by FTB."

def edisonSupplement : Rule := rule edisonProof (ExclusionLaw.requested .edison)

theorem edison_and_general_overlap :
    let p := ExclusionLaw.requested .edison
    let earlier := {p with payment := {p.payment with taxYear := 2020}}
    Disaster.qualifies true .edison p.payment = true ∧
    woolseyHasGeneralDuty p = true ∧
    Disaster.qualifies true .edison earlier.payment = true ∧
    woolseyHasGeneralDuty earlier = false ∧
    Disaster.excludedCA true p.payment = p.payment.amount := by decide +kernel
end TaxLaw.ReviewCorporate
