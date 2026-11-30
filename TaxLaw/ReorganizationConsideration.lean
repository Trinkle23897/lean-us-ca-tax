import TaxLaw.CreditorAndCorporateDistributions

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def holderRows354 (x : ReorganizedOwner) : List Finding :=
  let route := !separating x.process && allowedRoute x
  let ready := route && ownerDeterminate x
  let s := asSecurities x
  let eligible := ready && Reorg.eligibleExchange s
  let excess := ready && x.process != .railroad1173 && x.debtPrincipalReceived > x.debtPrincipalSurrendered
  let family := route && x.process == .reorganization .recapE && changedPreference x
  let period := x.family.bind assessmentThrough
  let dg := restrictedDG x.process && x.partyAndPlanOrQualifiedDistribution
  [[clause eligible (Reorg.extra s ≠ 0) (.dollars 0),
    clause (route ∧ ¬ownerDeterminate x) False (.review "Verify interest, preference status, party instruments and matched lots.")],
   instructionIf excess "Apply the principal restrictions.",
   amountIf excess (x.debtPrincipalReceived-x.debtPrincipalSurrendered),
   amountIf (excess && x.debtPrincipalSurrendered == 0) x.debtPrincipalReceived,
   amountIf ready x.accruedSinceAcquisition,
   [clause (ready ∧ changedPreference x) s.familyRecapExempt (.dollars s.preferredChangeFairValue)],
   amountIf (family && s.familyRecapExempt) s.preferredChangeFairValue,
   [clause (family ∧ s.familyRecapExempt) False (.instruction "Family qualification throughout the required eight-year period."),
    clause (family ∧ (familyExemption x).isNone) False (.review "Determine continuous ownership, including the three years after recapitalization.")],
   [clause (family ∧ period.isSome) False (.date (period.getD ⟨0,0,0⟩)),
    clause (family ∧ familyExemption x = some false ∧ period.isNone) False
      (.review "Establish the notice date for the special assessment period.")],
   amountIf (eligible && Reorg.extra s > 0) (Reorg.extra s),amountIf ready s.accruedInterestNotIncluded,
   [clause dg (allowedRoute x) (.instruction "D or G plan fails the asset and distribution requirements.")],
   instructionIf (dg && x.substantiallyAllAssets) "Transferee acquired substantially all assets.",
   instructionIf (dg && x.allPropertyDistributedUnderPlan) "Distribute all property as required by the plan.",
   instructionIf dg "Consider §355 for a qualifying distribution.",
   instructionIf (route && x.process == .railroad1173) "Apply the confirmed public-interest railroad rule."]

def holderRows356 (x : ReorganizedOwner) : List Finding :=
  let s := asSecurities x
  let other := Reorg.extra s
  let ready := ownerDeterminate x && allowedRoute x
  let mixed := ownerEligible356 x && other > 0
  let exchange := mixed && !handled301 x
  let split := mixed && x.process == .separationDistribution
  let revenue := exchangeIncome x
  let debt := ready && x.debtPrincipalReceived > 0
  let excess := debt && x.debtPrincipalReceived > x.debtPrincipalSurrendered
  let reorg := !separating x.process && x.process != .railroad1173
  let preferred := ready && x.preferredOrRight.any (fun p => badPreference p.1)
  let bad := preferred && changedPreference x && !s.familyRecapExempt
  [[clause exchange False (.instruction "Apply the additional-consideration exchange rule."),
    clause (allowedRoute x ∧ ¬ownerDeterminate x) False (.review "Resolve the matched-block, interest and preferred stock treatment.")],
   amountIf exchange (Reorg.permitted s),amountIf exchange other,amountIf exchange (revenue.1+revenue.2),
   [clause exchange False (.dollars revenue.1),clause exchange False (.dollars revenue.2)],
   instructionIf split "Apply the additional-consideration distribution rule.",
   amountIf split (Reorg.permitted s),amountIf split other,amountIf split (amount301 x),
   instructionIf mixed "Test the loss restriction.",
   amountIf mixed (Reorg.permitted s),amountIf mixed other,amountIf mixed 0,
   instructionIf debt "Distinguish qualifying securities and additional property.",
   amountIf debt x.debtMarketValue,amountIf ready (x.debtMarketValue-securityBoot x+x.eligibleRightsWithoutPrincipal),
   instructionIf (debt && reorg) "Test excess principal for a §354 exchange.",
   amountIf (debt && reorg) x.debtPrincipalSurrendered,
   amountIf (excess && reorg) (x.debtPrincipalReceived-x.debtPrincipalSurrendered),
   amountIf (excess && reorg) (securityBoot x),
   amountIf (excess && separating x.process) (securityBoot x),
   instructionIf preferred "Apply §351(g) and the acquisition-right rules.",
   amountIf bad s.preferredChangeFairValue,amountIf (preferred && !bad) ((x.preferredOrRight.map Prod.snd).getD 0),
   amountIf (mixed && x.inExchangeFor306Stock) (amount301 x),
   instructionIf ready "Check additional gift and compensation consequences.",
   instructionIf (ready && x.gift) "Consider §2501 and following.",
   instructionIf (ready && x.compensation) "Apply §61(a)(1)."]

inductive PlanReceiptQuestion where
  | shareholder354 (owner : ReorganizedOwner)
  | extra356 (owner : ReorganizedOwner)
  | corporation361 (issuer : ReorganizingIssuer)
  deriving Repr, FromJson, ToJson
def mixedReceiptPlan : PlanReceiptQuestion → Plan Effect
  | .shareholder354 x => ⟨"US:354",holderRows354 x⟩
  | .extra356 x => ⟨"US:356",holderRows356 x⟩
  | .corporation361 x => ⟨"US:361",corporationRows361 x⟩
abbrev reorganizationReceiptsRule := readPlan mixedReceiptPlan
theorem reorganizationReceipts_cases (k : String) (q : PlanReceiptQuestion) (v : Judgments Effect) :
    resolve (reorganizationReceiptsRule k) q = some v ↔ permits (reorganizationReceiptsRule k) q v :=
  prescribed_effect _ _ _
end TaxLaw.CorporateEarningsLaw
