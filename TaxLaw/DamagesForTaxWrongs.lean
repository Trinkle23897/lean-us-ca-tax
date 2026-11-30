import TaxLaw.MarketEntries
import TaxLaw.ReturnConfidentiality
import TaxLaw.CollectionDamages

namespace TaxLaw.BusinessCreditsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (Resolution resolve permits prescribed_effect)

deriving instance Repr, ToJson, FromJson for TraderRights.Exchange
deriving instance Repr, ToJson, FromJson for Proceedings.FraudulentReturn
inductive RecordSource where
  | ordinary | backup3406 | credit6311
  deriving Repr, DecidableEq, ToJson, FromJson

inductive IndictmentClass where
  | disclosure | inspection | digital
  deriving Repr, DecidableEq, ToJson, FromJson

structure PrivacyAction where
  breach : Proceedings.Incident
  source : RecordSource
  unauthorizedUse : Bool
  charge : Option IndictmentClass
  deriving Repr, ToJson, FromJson
def civilDisclosure (x : PrivacyAction) : Proceedings.Incident :=
  let q := x.breach.federal
  let expanded := q.violation6103 || (x.source != .ordinary && x.unauthorizedUse)
  { x.breach with federal := {q with
    violation6103 := expanded,
    criminalIndictmentOrInformation7431e := x.charge.isSome || q.criminalIndictmentOrInformation7431e} }
structure FraudAction where
  report : Proceedings.FraudulentReturn
  commenced : California.Date
  liabilityProven : Bool
  deriving Repr, ToJson, FromJson
def latestFraud (x : FraudAction) :=
  Remedy.laterDate (Procedure.months x.report.filed 72) (Procedure.months x.report.reasonableDiscovery 12)
def fraudulentAward (x : FraudAction) :=
  let q := x.report
  if x.liabilityProven && q.willfulFraudInformationPurportedPaymentToOther &&
    q.filed.stamp ≤ x.commenced.stamp && x.commenced.stamp ≤ (latestFraud x).stamp
    then max 5000 (q.proximateLoss+q.courtCosts+q.discretionaryFees) else 0
def harmedByContractor (x : TraderRights.Harm) :=
  x.basis == .irsCollectionNegligent || x.basis == .irsCollectionRecklessOrIntentional
def contractorLiability (x : TraderRights.Harm) :=
  if harmedByContractor x then
    (TraderRights.damagesCheck {x with courtFindsExhaustion := true}).toOption else none
def enticementAward (x : TraderRights.Exchange) :=
  if TraderRights.enticed true x && x.liabilityFound then
    min 50000000 (x.directProximateDamagesWithoutPenaltiesOrSanctionLosses+x.actionCosts) else 0
inductive CivilClaimResult where
  | breach (awards : Option Proceedings.IncidentResult)
  | government (award : Option TraderRights.Judgment)
  | contractor (award : Option TraderRights.Judgment)
  | information (byDay : California.Date) (dollars : Nat)
  | enticement (byDay : California.Date) (stay : Bool) (cents : Nat)
  deriving Repr, DecidableEq, ToJson
def improperBackup : PrivacyAction :=
  ⟨Proceedings.breachCase .negligence false true,.backup3406,true,some .disclosure⟩
def qualifiedContractCase : TraderRights.Harm :=
  {TraderRights.damagesCase .irsCollectionNegligent with courtFindsExhaustion := false}
def fraudulentWageReport : FraudAction :=
  ⟨⟨true,⟨2018,3,20⟩,⟨2024,10,1⟩,2800,200,1800⟩,⟨2025,10,1⟩,true⟩
def improperExchange : TraderRights.Exchange :=
  ⟨true,true,false,false,false,⟨2025,4,1⟩,⟨2025,10,9⟩,true,false,true,60000000,0⟩

def damagesForDisclosureValue (x : PrivacyAction) : CivilClaimResult :=
  .breach (Proceedings.breach (civilDisclosure x)).toOption

def unreleasedLienDamagesValue (x : TraderRights.Harm) : CivilClaimResult :=
  .government (if x.basis == TraderRights.CivilGround.lien6325KnowingOrNegligent then (TraderRights.damagesCheck x).toOption else none)

def damagesAgainstIRSValue (x : TraderRights.Harm) : CivilClaimResult :=
  .government (if harmedByContractor x || x.basis == .willfulBankruptcyCollection362or524 then (TraderRights.damagesCheck x).toOption else none)

def fraudInformationCaseValue (x : FraudAction) : CivilClaimResult :=
  .information (latestFraud x) (fraudulentAward x)

def improperTradeValue (x : TraderRights.Exchange) : CivilClaimResult :=
  .enticement (Procedure.months x.discoverableWithReasonableCare 24)
    (TraderRights.enticed true x && (x.certifiedInvestigation || x.certifiedChargesOrProsecution)) (enticementAward x)

def damagesAgainstContractorValue (x : TraderRights.Harm) : CivilClaimResult :=
  .contractor (contractorLiability x)


theorem contractor_omits_exhaustion :
    ((contractorLiability qualifiedContractCase).map (·.awardCents)) = some 10000000 ∧
    (TraderRights.judgment qualifiedContractCase).awardCents = 0 := by decide +kernel
theorem discovery_can_extend_six_years :
    fraudulentAward fraudulentWageReport = 5000 ∧
    fraudulentAward {fraudulentWageReport with commenced := ⟨2025,10,2⟩} = 0 := by decide +kernel

def damagesForDisclosureRows (x : PrivacyAction) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let q := (civilDisclosure x).federal
  let z := Proceedings.disclosure q
  let covered := Proceedings.civil q

  [[ok (covered && q.employeeOrOfficerUS)],
   [ok (covered && !q.employeeOrOfficerUS)],
   [ok (!covered)],
   [ok q.goodFaithErroneous6103Interpretation],
   [ok q.requestedByTaxpayer],
   [valueIf covered (z.civilDamagesHereIfProven.getD 0 : Nat)],
   [valueIf covered (max (1000*q.actsFoundLiableIfCovered) (q.actualDamage+Proceedings.punitive q))],
   [valueIf covered (1000*q.actsFoundLiableIfCovered)],
   [valueIf covered (q.actualDamage+Proceedings.punitive q)],
   [valueIf covered q.actualDamage],
   [valueIf covered (Proceedings.punitive q)],
   [valueIf covered q.costs],
   [valueIf covered (Proceedings.fee q)],
   [dateIf true z.nominalLimit],
   [ok q.criminalIndictmentOrInformation7431e],
   [ok (x.charge == some .disclosure)],
   [ok (x.charge == some .inspection)],
   [ok (x.charge == some .digital)],
   [traceIf z.notifyTaxpayer "Prompt notice with date and rights"],
   [checkIf true "§6103(b)"],
   [ok (x.source == .backup3406)],
   [ok (x.source == .backup3406)],
   [ok (x.source == .backup3406 && x.unauthorizedUse)],
   [ok (x.source == .backup3406 && q.goodFaithErroneous6103Interpretation)],
   [ok (x.source == .credit6311)]]

def unreleasedLienDamagesRows (x : TraderRights.Harm) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let amt (b : Bool) (n : Nat) := ratioIf b n 100
  let valid := x.basis == TraderRights.CivilGround.lien6325KnowingOrNegligent
  let v := TraderRights.judgment x

  [[ok valid],
   [amt valid v.awardCents],
   [amt valid x.actualDirectEconomicCents],
   [amt valid x.courtAllowedCostCents],
   [checkIf valid "31 USC §1304"],
   [ok (valid && x.courtFindsExhaustion)],
   [amt valid x.mitigatableOrCaliforniaJudicialReductionCents],
   [dateIf valid (Procedure.months x.accrues 24)],
   [checkIf valid "Procedure for notice of release failure"]]

def damagesAgainstIRSRows (x : TraderRights.Harm) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let amt (b : Bool) (n : Nat) := ratioIf b n 100
  let bankruptcy := x.basis == TraderRights.CivilGround.willfulBankruptcyCollection362or524
  let valid := harmedByContractor x || x.basis == .willfulBankruptcyCollection362or524
  let v := TraderRights.judgment x

  [[ok valid],
   [amt valid v.awardCents],
   [amt valid x.actualDirectEconomicCents],
   [amt valid x.courtAllowedCostCents],
   [checkIf valid "31 USC §1304"],
   [ok (valid && x.courtFindsExhaustion)],
   [amt valid x.mitigatableOrCaliforniaJudicialReductionCents],
   [dateIf valid (Procedure.months x.accrues 24)],
   [traceIf bankruptcy "Bankruptcy petition, exclusive damages remedy"],
   [traceIf bankruptcy "Bankruptcy petition, exclusive damages remedy"],
   [checkIf bankruptcy "Exception for 11 USC §362(h)"],
   [checkIf bankruptcy "§7430 only, administration costs from petition filing"],
   [checkIf bankruptcy "§7430 only, administration costs from petition filing"]]

def fraudInformationCaseRows (x : FraudAction) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let q := x.report
  let fraud := q.willfulFraudInformationPurportedPaymentToOther

  [[ok fraud],
   [valueIf fraud (fraudulentAward x)],
   [valueIf fraud q.proximateLoss],
   [valueIf fraud q.courtCosts],
   [valueIf fraud q.discretionaryFees],
   [dateIf fraud (latestFraud x)],
   [dateIf fraud (Procedure.months q.filed 72)],
   [dateIf fraud (Procedure.months q.reasonableDiscovery 12)],
   [traceIf fraud "Supply complaint to IRS when filed"],
   [traceIf (fraudulentAward x > 0) "Court finds correct amount to report"],
   [checkIf fraud "§6724(d)(1)(A)"]]

def improperTradeRows (x : TraderRights.Exchange) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let amt (b : Bool) (n : Nat) := ratioIf b n 100
  let improper := TraderRights.enticed true x

  [[ok improper],
   [amt improper (enticementAward x)],
   [amt improper x.directProximateDamagesWithoutPenaltiesOrSanctionLosses],
   [amt improper x.actionCosts],
   [traceIf improper "Exclude penalties and criminal sanctions"],
   [checkIf improper "31 USC §1304"],
   [dateIf true (Procedure.months x.discoverableWithReasonableCare 24)],
   [ok (improper && (x.certifiedInvestigation || x.certifiedChargesOrProsecution))],
   [ok x.purposePerpetrateFraudOrCrime]]

def damagesAgainstContractorRows (x : TraderRights.Harm) : TradeRows :=
  let ok (b : Bool) := traceIf b "Applies"
  let amt (b : Bool) (n : Nat) := ratioIf b n 100

  [[ok (harmedByContractor x)],
   [ok (harmedByContractor x)],
   [traceIf (harmedByContractor x) "Action against qualified contractor"],
   [amt true (((contractorLiability x).map (·.awardCents)).getD 0)],
   [traceIf (harmedByContractor x) "Nonexclusive"],
   [traceIf (harmedByContractor x) "Exclude government funds, exhaustion and bankruptcy action"]]

inductive TreasuryDamagesQuestion where
  | damagesForDisclosure (facts : PrivacyAction)
  | unreleasedLienDamages (facts : TraderRights.Harm)
  | damagesAgainstIRS (facts : TraderRights.Harm)
  | fraudInformationCase (facts : FraudAction)
  | improperTrade (facts : TraderRights.Exchange)
  | damagesAgainstContractor (facts : TraderRights.Harm)
  deriving Repr, ToJson, FromJson

def treasuryDamagesPlan : TreasuryDamagesQuestion → Plan TradeEffect
  | .damagesForDisclosure x => ⟨"US:7431",damagesForDisclosureRows x⟩
  | .unreleasedLienDamages x => ⟨"US:7432",unreleasedLienDamagesRows x⟩
  | .damagesAgainstIRS x => ⟨"US:7433",damagesAgainstIRSRows x⟩
  | .fraudInformationCase x => ⟨"US:7434",fraudInformationCaseRows x⟩
  | .improperTrade x => ⟨"US:7435",improperTradeRows x⟩
  | .damagesAgainstContractor x => ⟨"US:7433A",damagesAgainstContractorRows x⟩

abbrev treasuryDamagesRule := readPlan treasuryDamagesPlan
theorem treasuryDamages_cases (k : String) (x : TreasuryDamagesQuestion) (v : Judgments TradeEffect) :
    resolve (treasuryDamagesRule k) x = some v ↔ permits (treasuryDamagesRule k) x v :=
  prescribed_effect _ _ _

def treasuryDamagesAnswer (x : TreasuryDamagesQuestion) :=
  some (match x with
    | .damagesForDisclosure q => damagesForDisclosureValue q
    | .unreleasedLienDamages q => unreleasedLienDamagesValue q
    | .damagesAgainstIRS q => damagesAgainstIRSValue q
    | .fraudInformationCase q => fraudInformationCaseValue q
    | .improperTrade q => improperTradeValue q
    | .damagesAgainstContractor q => damagesAgainstContractorValue q)

def treasuryDamagesCalcRule (k : String) (x : TreasuryDamagesQuestion) : Option (Resolution CivilClaimResult) := do
  let ok : Bool := match x with
    | .damagesForDisclosure _ => k == "US:7431"
    | .unreleasedLienDamages _ => k == "US:7432"
    | .damagesAgainstIRS _ => k == "US:7433"
    | .fraudInformationCase _ => k == "US:7434"
    | .improperTrade _ => k == "US:7435"
    | .damagesAgainstContractor _ => k == "US:7433A"
  guard ok
  let r ← treasuryDamagesAnswer x
  return .onlyWhen true r r

theorem treasuryDamagesCalc_exact (k : String) (x : TreasuryDamagesQuestion) (r : CivilClaimResult) :
    resolve (treasuryDamagesCalcRule k) x = some r ↔ permits (treasuryDamagesCalcRule k) x r :=
  prescribed_effect _ _ _

end TaxLaw.BusinessCreditsLaw
