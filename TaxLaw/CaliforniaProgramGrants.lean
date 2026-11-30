import TaxLaw.PublicGrants
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open Aid (Grant Program)
structure BusinessRelief where
  grant : Grant
  -- §1109 loans have their own CAA §278(a) branch rather than §276(a).
  alternativeTreasuryLoan : Bool := false
  deductionsVerifiedOtherwiseAllowable : Nat := 0
  deriving Repr, ToJson, FromJson
def stateGrantApplies (co : Bool) (ps : List Program) (g : Grant) :=
  Aid.covers co ps g && g.received.stamp < (ISO.afterMonths g.start 12).stamp
def businessReliefApplies (co : Bool) (ps : List Program) (x : BusinessRelief) :=
  stateGrantApplies co ps x.grant && (!x.alternativeTreasuryLoan || x.grant.program == .pppCover7A)
def preservationSupported (x : BusinessRelief) :=
  (Aid.additional x.grant == .preserveOrdinaryDeductionsBasisAttributes)
def carryExemptProgramCosts (eligible co : Bool) (x : BusinessRelief) : Finding :=
  let allow := eligible && preservationSupported x
  amountIf allow x.deductionsVerifiedOtherwiseAllowable ++
    instructionIf allow (if co then "Preserve deductible costs, basis increases and attributes despite §24425."
                               else "Preserve deductible costs, basis increases and attributes despite §17280.") ++
    reviewIf (eligible && !allow) "Automatic preservation unavailable. Check separately permitted deductions."
def checkingExcludedBorrower (ok : Bool) (g : Grant) : List Finding :=
  let traded := instructionIf (ok && g.publiclyTraded) "CAA §342 publicly traded entity."
  [instructionIf (ok && !Aid.benefit g) "Ineligible for the conditional expense and basis rules.",
   traded,instructionIf (ok && !g.validComparisons.any Aid.down) "No qualifying drop of 25% in gross receipts.",traded]
def exemptGuidance (ok : Bool) := instructionIf ok "FTB implementing guidance is exempt from the Administrative Procedure Act."
def pandemicAidRows (co : Bool) (x : BusinessRelief) : List Finding :=
  let g := x.grant
  let loans := businessReliefApplies co [.pppCover7A,.pppSecondDraw] x
  let grant := businessReliefApplies co [.eidlGrant,.targetedEIDL] x
  let ok := loans || grant
  let n := fun y => amountIf y g.amount
  let first := loans && !x.alternativeTreasuryLoan && g.program == .pppCover7A
  let second := loans && g.program == .pppSecondDraw
  let alternative := loans && x.alternativeTreasuryLoan
  let scope := fun y => instructionIf y (if co then "Apply to Part 11." else "Apply to Part 10.")
  let use := fun y => carryExemptProgramCosts y co x
  [n loans,n grant,n first,scope first,use first,
   instructionIf first "Disregard Division N §276(a)(2). Use the state start date.",
   n second,scope second,use second,
   n alternative,scope alternative,use alternative,
   n grant ++ use grant,scope grant,
   instructionIf loans "Use additional eligible costs authorized under Division N §304(a).",
   instructionIf ok "Verify federal authority and receipts.",n loans,n grant] ++
   checkingExcludedBorrower loans g ++
  [exemptGuidance ok,dateIf ok ⟨2019,1,1⟩,dateIf ok ⟨2019,1,1⟩]
def venueAidRows (co : Bool) (x : BusinessRelief) : List Finding :=
  let g := x.grant
  let ok := businessReliefApplies co [.venue9009a] x
  [amountIf ok g.amount,instructionIf ok "Apply Division N §278(d).",
   instructionIf ok "Substitute the California taxing part.",carryExemptProgramCosts ok co x,
   instructionIf ok "Test the publicly traded and receipts requirements."] ++
   checkingExcludedBorrower ok g ++ [dateIf ok ⟨2019,1,1⟩]
def restaurantAidRows (co : Bool) (x : BusinessRelief) : List Finding :=
  let ok := businessReliefApplies co [.restaurant9009c] x
  [amountIf ok x.grant.amount,carryExemptProgramCosts ok co x,
   instructionIf ok "ARPA §9673(2) applies to the exclusion under this section.",
   exemptGuidance ok,dateIf ok ⟨2020,1,1⟩]
def billPaymentRows (co : Bool) (p : Program) (g : Grant) : List Finding :=
  let ok := stateGrantApplies co [p] g
  [amountIf ok g.amount,dateIf true ⟨if p == .arrearage2022 then 2027 else 2026,12,1⟩]
def groundsRebateRows (co : Bool) (g : Grant) : List Finding :=
  let ok := stateGrantApplies co [.publicWaterOrGovernmentTurf] g
  [amountIf ok g.amount,instructionIf ok "Turf program sponsored by an HSC §116275 public water system or government.",
   dateIf true ⟨2027,12,1⟩]
def exemptMeasures (ok : Bool) := instructionIf ok "The §41 evaluation requirement is inapplicable."
def companyMicroGrant (co : Bool) (g : Grant) : List Finding :=
  let ok := stateGrantApplies co [.osbaMicro] g
  [amountIf ok g.amount ++ instructionIf (g.start.year ≥ 2025) "The exclusion ended before this tax year.",
   exemptMeasures ok]
def separateSmallBusinessGrants (co : Bool) (g : Grant) : List Finding :=
  let ok := stateGrantApplies co [.osbaExec182,.osba1210083,.osbaVenues,.osbaSickLeave] g
  let n := fun p => amountIf (ok && g.program == p) g.amount
  [amountIf ok g.amount,n .osbaExec182,n .osba1210083,n .osbaVenues,n .osbaSickLeave,
   exemptMeasures ok,instructionIf ok "FTB may audit the grant.",instructionIf ok "FTB may issue implementing regulations.",
   exemptGuidance ok,dateIf true ⟨2030,12,1⟩]
def applicableCreditPayment (g : Grant) : List Finding :=
  let a := stateGrantApplies true [.elective6417] g
  let b := stateGrantApplies true [.transfer6418] g
  [amountIf a g.amount ++ instructionIf a "§6417(c)(1)(C) and (D) assign tax-exempt income and partner shares." ++
     instructionIf (g.start.year < 2026) "State exclusion first applies to 2026 taxable years.",
   amountIf b g.amount,instructionIf b "§6418(c)(1)(A) and (B) apply to partner shares and exempt income.",
   amountIf b g.considerationPaid6418 ++ instructionIf b "Disallow a deduction of consideration paid.",
   instructionIf b "Payment includes value of credit received by a transferee.",dateIf true ⟨2031,12,1⟩]
def grantInYear (p : Program) (yr : Nat) : Grant :=
  {program := p,evidence := true,start := ⟨yr,1,1⟩,received := ⟨yr,11,20⟩,amount := 8000}
def rolloverGrant (p : Program) (later : Nat) : BusinessRelief :=
  ⟨{grantInYear p 2021 with validComparisons := [⟨10000,later⟩]},false,5700⟩
theorem reduction_does_not_govern_eidl :
    preservationSupported (rolloverGrant .pppCover7A 7500) = true ∧
    preservationSupported (rolloverGrant .pppCover7A 7501) = false ∧
    preservationSupported (rolloverGrant .eidlGrant 7501) = true ∧
    preservationSupported (rolloverGrant .venue9009a 7501) = false ∧
    businessReliefApplies true [.pppCover7A] (rolloverGrant .pppCover7A 7501) = true := by decide +kernel
theorem different_first_program_periods :
    Aid.period false (grantInYear .osbaMicro 2020) = true ∧
    Aid.period true (grantInYear .osbaMicro 2020) = false ∧
    stateGrantApplies true [.transfer6418] (grantInYear .transfer6418 2025) = false ∧
    stateGrantApplies true [.transfer6418] (grantInYear .transfer6418 2026) = true := by decide +kernel
end TaxLaw.CorporateEarningsLaw
