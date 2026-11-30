import TaxLaw.CorporateTransferRoutes

namespace TaxLaw.CorporateEarningsLaw
open Lean
open CodeConstructionLaw (Plan Judgments clause readPlan)
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

def formFinding (t : TransferStructure) (k : Reorg.Kind) : Finding :=
  let yes := route368 t k
  [clause (yes = some true) False (.instruction "Qualifies for this party and purpose."),
   clause (yes = some false) False (.instruction "Fails this form for this party and purpose."),
   clause yes.isNone False (.review "Resolve value, issuer group, look-through, obligations and control.")]

def acquisitionRows368 (t : TransferStructure) (k : Reorg.Kind) : List Finding :=
  let p := plan368 t k false
  let ok := (route368 t k).isSome
  let forward := ok && t.parent.reliesOn == .forward && t.parent.controllingPartyAtRequiredTime
  let reverse := ok && t.parent.reliesOn == .reverse && t.parent.controllingPartyAtRequiredTime
  let mixed := ok && p.substantiallyAllAssetsAcquired && t.price.otherValue > 0
  let allowed := route368 {t with test := .downstream} k == some true
  let drop := [.mergerA,.stockB,.assetsC].contains k ||
    (k == .courtG && p.substantiallyAllAssetsAcquired && p.distributesAll)
  [formFinding t k,
   formFinding t .mergerA,formFinding t .stockB,formFinding t .assetsC,formFinding t .controlledD,
   formFinding t .recapE,formFinding t .changeF,formFinding t .courtG,
   instructionIf (ok && Reorg.classC p && Reorg.classD p)
     "D governs the C/D overlap except in testing (a)(2)(C). Apply any overriding F or G rule.",
   instructionIf mixed "Test voting consideration against all target property.",
   amountIf (ok && p.substantiallyAllAssetsAcquired) t.price.targetProperties,
   amountIf mixed t.price.otherValue,
   amountIf mixed p.valueForVotingStockCountingAssumptionsAsMoney ++
     shareIf mixed (4*t.price.targetProperties) 5,
   amountIf mixed (nonvotingCost t.price) ++ instructionIf (mixed && Reorg.classC p)
     "Mixed consideration meets the C-form threshold with liabilities counted as cash.",
   instructionIf (allowed && drop && t.downstreamToControlled) "Preserve this form on the controlled drop-down.",
   instructionIf (forward && p.substantiallyAllAssetsAcquired) "Test forward parent-stock relief for A or G.",
   instructionIf (forward && !t.parent.usesAcquirerStock) "Acquirer stock absent.",
   instructionIf (forward && t.parent.statutoryIfMergedIntoController) "Direct merger into parent would qualify.",
   instructionIf reverse "Test reverse parent-stock relief for A.",
   instructionIf (reverse && t.parent.survivorKeepsBothSubstantiallyAllExceptParentStockDistributed)
     "Survivor retains substantially all of both asset sets.",
   instructionIf (reverse && (CompanyGroupLaw.control368 t.parent.exchangedSurvivorForParentVotes == some true ||
      debtForParent t.court)) "Controlling block exchanged or (a)(3)(E) satisfied."]

def investmentRows368 (t : TransferStructure) (k : Reorg.Kind) : List Finding :=
  let s := t.portfolio
  let screen := partyTotals s k false
  let concentration := partyTotals s k true
  let test := k != .recapE && s.otherInvestmentCompany && !s.sameOwnersAndProportions
  let excluded := losesReorganization s k == some true
  let wouldPass := route368 {t with portfolio := {classifiedBeforeTransaction := true}} k == some true
  let deemed := excluded && wouldPass && t.queriedCompanyAcquires
  let ok := test && s.classifiedBeforeTransaction
  let p := plan368 t k false
  [instructionIf (test && s.ricOrReit) "Regulated investment company or REIT is excepted." ++
     instructionIf (excluded && wouldPass) "Deny nonrecognition for this company and its holders.",
   amountIf ok concentration.singleLargestIssuer ++ amountIf ok concentration.fiveLargest ++
     instructionIf (ok && CompanyGroupLaw.ratedAssets concentration &&
       CompanyGroupLaw.diversifiedAssets concentration) "Both issuer concentration ceilings met after group and fund attribution.",
   amountIf ok screen.securities ++ amountIf ok screen.heldToInvest ++
     instructionIf (ok && CompanyGroupLaw.investmentCompany screen)
       "Investment company. Replace 50% vote or value subsidiaries with ratable assets.",
   amountIf ok screen.totalAssets ++ amountIf ok concentration.totalAssets,
   instructionIf s.sameOwnersAndProportions "Substantially identical owners and proportions remove the investment screen.",
   instructionIf (deemed && t.assetTransfer) "Under §1001 deem this acquirer's assets acquired by the other party." ++
     instructionIf (deemed && k == .stockB) "Treat shareholders as exchanging all stock at post-exchange market value.",
   instructionIf ok "Include state and local obligations, commodity futures, fund shares and Investment Company Act securities.",
   instructionIf false "Repealed.",
   instructionIf p.distributesAll "All consideration and remaining property distributed under the plan, including liquidation transfers to creditors.",
   instructionIf t.effectiveDistributionWaiver "Secretary waived the C distribution requirement on satisfied terms.",
   instructionIf p.assetTransferAndQualifyingDistribution "Test transferor and present or former shareholder control together.",
   instructionIf (p.assetTransferAndQualifyingDistribution && p.substantiallyAllAssetsAcquired && p.distributesAll)
     "Apply §304(c) constructive vote or value control.",
   instructionIf t.retainedIgnoring355DispositionsAndIssues.isSome "Ignore later dispositions and issues in the §355 or corresponding §356 test."]

def courtRows368 (t : TransferStructure) (k : Reorg.Kind) : List Finding :=
  let c := t.court
  let forum := c.forum != .none
  let yes := route368 t k == some true
  let g := route368 t .courtG == some true
  let other := t.concurrent332or351 || [.mergerA,.stockB,.assetsC,.controlledD,.recapE,.changeF].any
    (fun r => route368 {t with test := .excessDebt} r == some true)
  let through := route368 {t with test := .downstream} k == some true
  let dropped := t.downstreamToControlled && through &&
    ([.mergerA,.stockB,.assetsC].contains k ||
      (k == .courtG && t.substantiallyAllAcquired && t.distributedAllIncludingPermittedLiquidatingCreditorTransfers))
  let parent := ([.stockB,.assetsC].contains k && t.price.parentIssuesVotingStock) ||
    ([.mergerA,.courtG].contains k && t.parent.reliesOn != .direct)
  [instructionIf forum "Title 11 or similar case.",
   instructionIf (c.forum == .title11) "Bankruptcy.",
   instructionIf (c.forum == .similarJudicial) "Federal or state receivership, foreclosure or similar court case.",
   instructionIf (courtApproved c) "Transfer qualifies as court-supervised.",
   instructionIf (forum && c.jurisdictionOfParty) "Party under jurisdiction.",
   instructionIf (forum && c.pursuantToApprovedPlan) "Transfer under an approved plan.",
   instructionIf (g && other) "Overlapping qualifications.",
   instructionIf g "Qualifies as G.",
   instructionIf (g && other) "Other form, §332 or §351 otherwise available.",
   [clause (g && other) (t.test = .excessDebt) (.instruction "G takes priority across subchapter C.")],
   instructionIf (c.forum == .similarAgency581or591) "Treat the federal or state agency as a court.",
   instructionIf (debtForParent c) "Deem the reverse merger voting exchange requirement satisfied.",
   instructionIf (forum && c.noFormerShareholderReceivesForStock) "No former shareholder receives consideration for stock.",
   amountIf forum c.debtExchangedForParentVotes ++ shareIf (forum && c.totalDebtValue > 0) (4*c.totalDebtValue) 5,
   instructionIf yes "Identify parties for part III.",
   instructionIf yes "Include the resulting corporation.",
   instructionIf (yes && (t.stockAcquisition || t.assetTransfer || t.otherwiseStatutoryMerger))
     "Include both acquiring and target corporations.",
   instructionIf (yes && parent) "Include the controlling stock issuer." ++
     instructionIf dropped "Include the controller of the downstream recipient.",
   instructionIf true "Use 80% total voting power and 80% of each nonvoting class where §368(c) governs." ++
     instructionIf (CompanyGroupLaw.control368 (retainedClasses t) == some true) "Transferor group meets §368(c)."]

inductive TransferRouteCase where
  | liens357 (x : EncumberedAssets)
  | forms368 (x : TransferStructure) (role : Reorg.Kind)
  | borrowed23251 (x : TransferStructure) (role : Reorg.Kind)
  deriving Repr, ToJson, FromJson
def mergerDefinitionPlan : TransferRouteCase → Plan Effect
  | .liens357 x => ⟨"US:357",claimRows357 x⟩
  | .forms368 t k => ⟨"US:368",acquisitionRows368 t k ++ investmentRows368 t k ++ courtRows368 t k⟩
  | .borrowed23251 t k => ⟨"23251",[formFinding t k]⟩
abbrev mergerDefinitionsRule := readPlan mergerDefinitionPlan
theorem mergerDefinitions_cases (k : String) (q : TransferRouteCase) (r : Judgments Effect) :
    resolve (mergerDefinitionsRule k) q = some r ↔ permits (mergerDefinitionsRule k) q r :=
  prescribed_effect _ _ _
theorem uses_same_reorganization (t : TransferStructure) (k : Reorg.Kind) :
    (mergerDefinitionPlan (.forms368 t k)).rows.head? =
      (mergerDefinitionPlan (.borrowed23251 t k)).rows.head? := rfl
end TaxLaw.CorporateEarningsLaw
