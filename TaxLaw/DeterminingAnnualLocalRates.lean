import TaxLaw.LocalReimbursementClaims
import TaxLaw.VotedRatesAndTransfers
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive LocalFinanceBasisQuestion where
  | ca2209 (facts : StateDirective)
  | ca2227 (facts : AnnualPopulation)
  | ca2228x1 (facts : AnnualPopulation)
  | ca2228 (facts : DistrictChange)
  | ca2229 (facts : LocalLoss)
  | ca2230 (facts : LocalLoss)
  | ca2241 (facts : LocalLoss)
  | ca2233 (facts : DistrictClaims)
  | ca2237x2 (facts : ExcessReport)
  deriving Repr, ToJson, FromJson

def localFinanceBasisPlan : LocalFinanceBasisQuestion → Plan RegionalEffect
  | .ca2209 x => directiveRows "2209" x
  | .ca2227 x => populationRows "2227" x
  | .ca2228x1 x => populationRows "2228.1" x
  | .ca2228 x => districtEstimateRows "2228" x
  | .ca2229 x => localLossRows "2229" x
  | .ca2230 x => localLossRows "2230" x
  | .ca2241 x => localLossRows "2241" x
  | .ca2233 x => smallDistrictRows "2233" x
  | .ca2237x2 x => excessReportRows "2237.2" x

abbrev localFinanceBasisRule := readPlan localFinanceBasisPlan
theorem localFinanceBasis_cases (key : String) (x : LocalFinanceBasisQuestion) (v : Judgments RegionalEffect) :
    resolve (localFinanceBasisRule key) x = some v ↔ permits (localFinanceBasisRule key) x v :=
  prescribed_effect _ _ _

inductive LocalCeilingsQuestion where
  | ca2261x1 (facts : LocalMaximum)
  | ca2262 (facts : LocalMaximum)
  | ca2263x1 (facts : LocalMaximum)
  | ca2263 (facts : LocalMaximum)
  | ca2263x4 (facts : LocalMaximum)
  | ca2264 (facts : LocalMaximum)
  | ca2266 (facts : GrowthMaximum)
  | ca2266x5 (facts : GrowthMaximum)
  | ca2266x1 (facts : GrowthMaximum)
  | ca2271 (facts : MandatedLevy)
  | ca2271x1 (facts : MandatedLevy)
  | ca2273 (facts : HistoricContract)
  | ca2273x1 (facts : HistoricContract)
  | ca2274 (facts : EmergencyRate)
  | ca2280 (facts : LightingDistrict)
  deriving Repr, ToJson, FromJson

def localCeilingsPlan : LocalCeilingsQuestion → Plan RegionalEffect
  | .ca2261x1 x => localMaximumRows "2261.1" x
  | .ca2262 x => localMaximumRows "2262" x
  | .ca2263x1 x => localMaximumRows "2263.1" x
  | .ca2263 x => localMaximumRows "2263" x
  | .ca2263x4 x => localMaximumRows "2263.4" x
  | .ca2264 x => localMaximumRows "2264" x
  | .ca2266 x => growthMaximumRows "2266" x
  | .ca2266x5 x => growthMaximumRows "2266.5" x
  | .ca2266x1 x => growthMaximumRows "2266.1" x
  | .ca2271 x => mandatedRows "2271" x
  | .ca2271x1 x => mandatedRows "2271.1" x
  | .ca2273 x => historicContractRows "2273" x
  | .ca2273x1 x => historicContractRows "2273.1" x
  | .ca2274 x => emergencyRateRows "2274" x
  | .ca2280 x => lightingRows "2280" x

abbrev localCeilingsRule := readPlan localCeilingsPlan
theorem localCeilings_cases (key : String) (x : LocalCeilingsQuestion) (v : Judgments RegionalEffect) :
    resolve (localCeilingsRule key) x = some v ↔ permits (localCeilingsRule key) x v :=
  prescribed_effect _ _ _

inductive LocalMandateVotesQuestion where
  | ca2285 (facts : RateVoter)
  | ca2286 (facts : MaximumElection)
  | ca2280x01 (facts : MaximumElection)
  | ca2287x5 (facts : FormationPetition)
  | ca2288 (facts : RatePolling)
  | ca2307 (facts : TransferredService)
  | ca2308 (facts : TransferredService)
  deriving Repr, ToJson, FromJson

def localMandateVotesPlan : LocalMandateVotesQuestion → Plan RegionalEffect
  | .ca2285 x => rateVoterRows "2285" x
  | .ca2286 x => electionProposalRows "2286" x
  | .ca2280x01 x => electionProposalRows "2280.01" x
  | .ca2287x5 x => formationRateRows "2287.5" x
  | .ca2288 x => ratePollingRows "2288" x
  | .ca2307 x => transferredRateRows "2307" x
  | .ca2308 x => transferredRateRows "2308" x

abbrev localMandateVotesRule := readPlan localMandateVotesPlan
theorem localMandateVotes_cases (key : String) (x : LocalMandateVotesQuestion) (v : Judgments RegionalEffect) :
    resolve (localMandateVotesRule key) x = some v ↔ permits (localMandateVotesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
