import TaxLaw.SingleRuleBinding
import TaxLaw.DeedBill
import TaxLaw.LocalRate
import TaxLaw.LocalWheels
import TaxLaw.RateElections
import TaxLaw.SpecialRates
import TaxLaw.TransferInstruments

namespace TaxLaw.SingleDecisionsLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive RecordedLevyFrom2263_2Question where
  | newDistrictCA2263_2 («byVoters» : Bool) («maintenanceConsent» : Bool) («signed» : Nat) («total» : Nat)
  | replaceByVoteCA2265 («articleSixApproved» : Option Nat) («otherRate» : Nat)
  | timberDistributionCA2266_2 («otherRevenue» : Nat) («priorTimber» : Nat)
  | baseErrorCA2267 («wrong» : Bool) («year» : Nat) («correctRate» : Nat)
  | beyondCA2270 («approvedDebt» : Bool) («eligibleNote» : Bool) («refundListed» : Bool) («retirement» : Bool) («charterFund» : Bool) («mayDefer» : Bool)
  | laborCA2271_15 («levied» : Date) («flsa1974» : Bool) («recurring» : Bool) («changedAfterLevyOrDuty» : Bool)
  | obligatoryPurposeCA2272 («streets» : String) («government43240» : Bool) («utilitiesArticle» : Bool)
  | publicLeaseCA2273_2 («publicPayee» : Bool) («requiredLevy» : Bool) («entered» : Date) («replaces» : Bool) («oldReduction» : Nat) («newPayment» : Nat)
  | disasterNoteCA2275 («statutory» : Bool) («damage» : Bool) («eligibleCharges» : Nat)
  | incorrectRateDebtCA2276 («error2267» : Bool) («operatingSameFY» : Bool) («debt» : Nat)
  | rateElectionCA2277 («under2285» : Bool) («actual» : Nat)
  | organizationChargesCA2278 («condition2295» : Bool) («actual» : Nat)
  | interest54902CA2279_1 («govBorrowed» : Bool) («interest» : Nat) («redemption» : Nat)
  | municipalityCA2280_1 («isCity» : Bool) («compliance43073» : Bool)
  | combineVoteCA2289 («practicable» : Bool)
  | organizationCA2295 («formedOrDissolved» : Bool) («territorialAdjustment» : Bool)
  | boundaryCA2296 («adjusted» : Bool) («exception2263» : Bool)
  | carryOverCA2297 («boundaryChanged» : Bool) («newService» : Bool) («existing» : Nat)
  | exceedCA2298 («prior» : Nat) («wanted» : Nat)
  | impartialCA2299 («electionRequired» : Bool) («maximum» : Nat)
  | functionalTestCA2305 («tasks» : Bool) («levying» : Bool) («reorganization» : Bool)
  | articleEightCA2306 («affected» : Bool) («transferredService» : Bool) («transferredLevy» : Bool) («reorganization» : Bool)
  | singleResetCA2309 («firstFull» : Nat) («requestedYear» : Nat)
  | rateErrorCA2325_1 («found» : Bool) («year» : Nat) («refusal» : Bool)
  | localReportCA2325 («fixed» : Date)
  | missedFilingCA2326 («failedByOct15» : Bool) («required» : Nat)
  | countyCA11101 («expresswayPlan» : Bool) («financedFirstStage» : Bool) («countyHighwayBonds» : Nat)
  | operativeCA11104 («year» : Nat) («adopted» : Date) («delivered» : Date)
  | repealCA11105 («year» : Nat) («action» : Date)
  | transferCA11107 («fees» : Nat) («refunds» : Nat) («additionalDMVCost» : Nat)
  | residenceCA11108 («recorded» : String) («proven» : Option String)
  | payCountyCA11155 («netAfterRefund» : Nat) («dmvAdmin» : Nat)
  | countySitusCA11156 («naturalPerson» : Bool) («residence» : String) («principalGarage» : String)
  | countyCA11902 («county» : Bool) («cityAndCounty» : Bool)
  | numberCA11911_1 («requires» : Bool) («omittedOrErroneous» : Bool) («legalDescription» : String)
  | paysCA11912 («taxable» : Bool) («makes» : Bool) («signs» : Bool) («issues» : Bool) («beneficiary» : Bool)
  deriving Repr, ToJson, FromJson

def recordedLevyFrom2263_2Plan : RecordedLevyFrom2263_2Question → Plan Finding
  | .newDistrictCA2263_2 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := LevyAuthority.newDistrict.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2263.2",[[predicate d]]⟩
  | .replaceByVoteCA2265 a0 a1 =>
    let d : SourceReading.Decision Nat := LevyAuthority.replaceByVote.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2265",[[computed d]]⟩
  | .timberDistributionCA2266_2 a0 a1 =>
    let d : SourceReading.Decision Nat := LevyAuthority.timberDistribution.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2266.2",[[computed d]]⟩
  | .baseErrorCA2267 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := LevyAuthority.baseError.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2267",[[optional d]]⟩
  | .beyondCA2270 a0 a1 a2 a3 a4 a5 =>
    let d : SourceReading.Decision Bool := LevyAuthority.beyond.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5))
    ⟨"2270",[[predicate d]]⟩
  | .laborCA2271_15 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := LevyAuthority.labor.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2271.15",[[predicate d]]⟩
  | .obligatoryPurposeCA2272 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := LevyAuthority.obligatoryPurpose.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2272",[[predicate d]]⟩
  | .publicLeaseCA2273_2 a0 a1 a2 a3 a4 a5 =>
    let d : SourceReading.Decision Bool := LevyAuthority.publicLease.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4,a5))
    ⟨"2273.2",[[predicate d]]⟩
  | .disasterNoteCA2275 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := LevyAuthority.disasterNote.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2275",[alternative d (a0 && a1) (a2) (0) rfl]⟩
  | .incorrectRateDebtCA2276 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := LevyAuthority.incorrectRateDebt.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2276",[alternative d (a0 && a1) (a2) (0) rfl]⟩
  | .rateElectionCA2277 a0 a1 =>
    let d : SourceReading.Decision Nat := LevyAuthority.rateElection.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2277",[alternative d (a0) (a1) (0) rfl]⟩
  | .organizationChargesCA2278 a0 a1 =>
    let d : SourceReading.Decision Nat := LevyAuthority.organizationCharges.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2278",[alternative d (a0) (a1) (0) rfl]⟩
  | .interest54902CA2279_1 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := LevyAuthority.interest54902.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2279.1",[alternative d (a0) (a1+a2) (0) rfl]⟩
  | .municipalityCA2280_1 a0 a1 =>
    let d : SourceReading.Decision Bool := LevyAuthority.municipality.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2280.1",[[predicate d]]⟩
  | .combineVoteCA2289 a0 =>
    let d : SourceReading.Decision String := LevyAuthority.combineVote.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"2289",[[computed d]]⟩
  | .organizationCA2295 a0 a1 =>
    let d : SourceReading.Decision Bool := LevyAuthority.organization.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2295",[[predicate d]]⟩
  | .boundaryCA2296 a0 a1 =>
    let d : SourceReading.Decision Bool := LevyAuthority.boundary.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2296",[[qualified d (a0) a1 rfl]]⟩
  | .carryOverCA2297 a0 a1 a2 =>
    let d : SourceReading.Decision (Option Nat) := LevyAuthority.carryOver.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2297",[[optional d]]⟩
  | .exceedCA2298 a0 a1 =>
    let d : SourceReading.Decision Bool := LevyAuthority.exceed.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2298",[[predicate d]]⟩
  | .impartialCA2299 a0 a1 =>
    let d : SourceReading.Decision (Option Nat) := LevyAuthority.impartial.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2299",[[optional d]]⟩
  | .functionalTestCA2305 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := LevyAuthority.functionalTest.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2305",[[predicate d]]⟩
  | .articleEightCA2306 a0 a1 a2 a3 =>
    let d : SourceReading.Decision Bool := LevyAuthority.articleEight.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3))
    ⟨"2306",[[predicate d]]⟩
  | .singleResetCA2309 a0 a1 =>
    let d : SourceReading.Decision Bool := LevyAuthority.singleReset.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2309",[[predicate d]]⟩
  | .rateErrorCA2325_1 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × Option Nat × Bool) := LevyAuthority.rateError.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"2325.1",[[computed d]]⟩
  | .localReportCA2325 a0 =>
    let d : SourceReading.Decision Date := LevyAuthority.localReport.rule.run (SourceReading.Subject.mk (some true) a0)
    ⟨"2325",[[computed d]]⟩
  | .missedFilingCA2326 a0 a1 =>
    let d : SourceReading.Decision Nat := LevyAuthority.missedFiling.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"2326",[[computed d]]⟩
  | .countyCA11101 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := LocalLevies.county_11101.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11101",[[predicate d]]⟩
  | .operativeCA11104 a0 a1 a2 =>
    let d : SourceReading.Decision Bool := LocalLevies.operative_11104.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11104",[[predicate d]]⟩
  | .repealCA11105 a0 a1 =>
    let d : SourceReading.Decision Bool := LocalLevies.repeal_11105.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11105",[[predicate d]]⟩
  | .transferCA11107 a0 a1 a2 =>
    let d : SourceReading.Decision Nat := LocalLevies.transfer_11107.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11107",[[computed d]]⟩
  | .residenceCA11108 a0 a1 =>
    let d : SourceReading.Decision String := LocalLevies.residence_11108.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11108",[[computed d]]⟩
  | .payCountyCA11155 a0 a1 =>
    let d : SourceReading.Decision Nat := LocalLevies.payCounty_11155.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11155",[[computed d]]⟩
  | .countySitusCA11156 a0 a1 a2 =>
    let d : SourceReading.Decision String := LocalLevies.countySitus_11156.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11156",[[computed d]]⟩
  | .countyCA11902 a0 a1 =>
    let d : SourceReading.Decision Bool := LocalLevies.county_11902.rule.run (SourceReading.Subject.mk (some true) (a0,a1))
    ⟨"11902",[[predicate d]]⟩
  | .numberCA11911_1 a0 a1 a2 =>
    let d : SourceReading.Decision (Bool × String × String) := LocalLevies.number_11911_1.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2))
    ⟨"11911.1",[[computed d]]⟩
  | .paysCA11912 a0 a1 a2 a3 a4 =>
    let d : SourceReading.Decision Bool := LocalLevies.pays_11912.rule.run (SourceReading.Subject.mk (some true) (a0,a1,a2,a3,a4))
    ⟨"11912",[[predicate d]]⟩

def recordedLevyFrom2263_2Rule := readPlan recordedLevyFrom2263_2Plan
theorem recordedLevyFrom2263_2_cases (k : String) (x : RecordedLevyFrom2263_2Question) (v : Judgments Finding) :
    resolve (recordedLevyFrom2263_2Rule k) x = some v ↔ permits (recordedLevyFrom2263_2Rule k) x v :=
  prescribed_effect _ _ _
end TaxLaw.SingleDecisionsLaw
