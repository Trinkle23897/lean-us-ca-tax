import TaxLaw.ThreeStateEvents
import TaxLaw.CompanyBusinessTests
import TaxLaw.Wildfire

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open California (Date)
def yearOfCanyonEvent (x : ProtectedLaw.CanyonFacts) : List Finding :=
  let year := x.year == x.received.year
  let ok := year && (ProtectedLaw.countyEvent x).isSome
  [amountIf ok x.amount ++ reviewIf (!year) "Check the taxable year covering receipt.",
   instructionIf ok "Chiquita Canyon event under the Los Angeles landfill.",
   dateIf x.from20220501ElevatedTemperatureEvent ⟨2022,5,1⟩,dateIf ok x.received ++ amountIf ok x.amount,
   amountIf (ok && x.source == .government) x.amount,amountIf (ok && x.source != .government) x.amount,
   instructionIf (ok && x.ftbRequest) "Payer supplies payment amount evidence in FTB-prescribed form.",
   dateIf true ⟨2029,12,1⟩]
structure KastSettlement where
  payment : Recovery.Carousel
  ftbRequestToPlanOrSettlementPayer : Bool
  periodBeforeAndBarredAsOfEffective : Bool
  overpaymentFromRelief : Nat
  claimFiled : Option Date
  deriving Repr, ToJson, FromJson
def kastAllowed (co : Bool) (x : KastSettlement) :=
  (ProtectedLaw.shellClaim co (x.payment,x.ftbRequestToPlanOrSettlementPayer)).map Prod.fst
def specialKastRefund (co : Bool) (x : KastSettlement) : Nat :=
  if (kastAllowed co x).any (· > 0) && x.periodBeforeAndBarredAsOfEffective &&
     x.claimFiled.any (fun d => d.valid && 20180928 ≤ d.stamp && d.stamp < 20190928)
    then x.overpaymentFromRelief else 0
def remediationRows (co : Bool) (x : KastSettlement) : List Finding :=
  let q := x.payment
  let a := kastAllowed co x
  let n := optionalAmount a
  let purpose := fun p => amountIf (a.isSome && q.purpose == p) q.amount
  let own := amountIf (a.isSome && q.currentOrFormerOwner) q.amount
  [n,instructionIf a.isSome "Qualifying claimant under Regional Water Board Order R4-2011-0046.",n,
   purpose .shellRemedialAccommodation,purpose .optionalRealEstate20140919,purpose .kastTankFarmSettlement,
   amountIf a.isSome q.recoveryOfDeductedCosts ++ reviewIf (q.recoveryOfDeductedCosts > q.amount) "Reconcile recovered costs."] ++
  (if co then [own] else [n,own,amountIf (a.isSome && q.currentOrFormerResident) q.amount]) ++
  [instructionIf (a.isSome && x.ftbRequestToPlanOrSettlementPayer) "Supply annual list of names, addresses, dates and amounts.",
   instructionIf a.isSome "Prior periods are covered.",amountIf x.claimFiled.isSome (specialKastRefund co x)]
def remediationExample (owned : Bool) : KastSettlement :=
  ⟨(ProtectedLaw.kast owned).1,true,true,3000,some ⟨2019,9,27⟩⟩
inductive ProtectionProgram where
  | financialAssistance8654 | resourceGrant91510 | other
  deriving Repr, ToJson, FromJson, DecidableEq
structure FireHardening where
  startYear : Nat
  program : ProtectionProgram
  ownsTargetStructure : Bool
  eligibleWorkToReduceRiskToResidenceOrContents : Bool
  assistance : Nat
  deriving Repr, ToJson, FromJson
def stateHardening (x : FireHardening) : Bool :=
  Disaster.supported ⟨x.startYear,x.ownsTargetStructure && x.eligibleWorkToReduceRiskToResidenceOrContents,
    x.program != .other,x.assistance⟩
def mitigationFirmRows (x : FireHardening) : List Finding :=
  let ok := stateHardening x
  let n := amountIf ok x.assistance
  [n,instructionIf ok "Qualified owner and wildfire loss mitigation assistance.",n,
   amountIf (ok && x.program == .financialAssistance8654) x.assistance,
   amountIf (ok && x.program == .resourceGrant91510) x.assistance,
   instructionIf x.ownsTargetStructure "Taxpayer owns the assisted structure.",
   instructionIf x.eligibleWorkToReduceRiskToResidenceOrContents "Eligible activity reduces risk to a residence or its contents.",
   dateIf true ⟨2031,12,1⟩ ++ instructionIf true "SB 195 (2026) extends the prior 2028 last year to 2030."]
theorem remediation_recovery_and_owner :
    kastAllowed true (remediationExample true) = some 27200 ∧
    kastAllowed true (remediationExample false) = none ∧
    specialKastRefund false (remediationExample false) = 3000 ∧
    specialKastRefund false {remediationExample false with claimFiled := some ⟨2019,9,28⟩} = 0 ∧
    stateHardening ⟨2025,.financialAssistance8654,true,true,6000⟩ = true := by decide +kernel
end TaxLaw.CorporateEarningsLaw
