import TaxLaw.ExciseRecoveryOptions
import TaxLaw.DeficiencyAfterDeath
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ExciseForcedClaimQuestion where
  | ca30178x3 (facts : ForcedClaim)
  | ca32402x2 (facts : ForcedClaim)
  | ca40112x2 (facts : ForcedClaim)
  | ca41101x2 (facts : ForcedClaim)
  | ca43452x2 (facts : ForcedClaim)
  | ca45652x2 (facts : ForcedClaim)
  | ca46502x2 (facts : ForcedClaim)
  | ca50140x2 (facts : ForcedClaim)
  | ca55222x2 (facts : ForcedClaim)
  | ca60522x2 (facts : ForcedClaim)
  | ca9152x2 (facts : ForcedClaim)
  deriving Repr, ToJson, FromJson

def exciseForcedClaimPlan : ExciseForcedClaimQuestion → Plan Effect
  | .ca30178x3 x => enforcedRows "30178.3" "30178" x
  | .ca32402x2 x => enforcedRows "32402.2" "32402" x
  | .ca40112x2 x => enforcedRows "40112.2" "40112" x
  | .ca41101x2 x => enforcedRows "41101.2" "41101" x
  | .ca43452x2 x => enforcedRows "43452.2" "43452" x
  | .ca45652x2 x => enforcedRows "45652.2" "45652" x
  | .ca46502x2 x => enforcedRows "46502.2" "46502" x
  | .ca50140x2 x => enforcedRows "50140.2" "50140" x
  | .ca55222x2 x => enforcedRows "55222.2" "55222" x
  | .ca60522x2 x => enforcedRows "60522.2" "60522" x
  | .ca9152x2 x => enforcedRows "9152.2" "9152" x

abbrev exciseForcedClaimRule := readPlan exciseForcedClaimPlan
theorem exciseForcedClaim_cases (key : String) (x : ExciseForcedClaimQuestion) (v : Judgments Effect) :
    resolve (exciseForcedClaimRule key) x = some v ↔ permits (exciseForcedClaimRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseDelayQuestion where
  | ca30367 (facts : VoluntaryDelay)
  | ca32406 (facts : VoluntaryDelay)
  | ca38607 (facts : VoluntaryDelay)
  | ca40117 (facts : VoluntaryDelay)
  | ca41106 (facts : VoluntaryDelay)
  | ca43456 (facts : VoluntaryDelay)
  | ca45656 (facts : VoluntaryDelay)
  | ca50142x2 (facts : VoluntaryDelay)
  | ca55226 (facts : VoluntaryDelay)
  | ca60525 (facts : VoluntaryDelay)
  | ca8131 (facts : VoluntaryDelay)
  | ca9156 (facts : VoluntaryDelay)
  | ca46507 (facts : VoluntaryDelay)
  deriving Repr, ToJson, FromJson

def exciseDelayPlan : ExciseDelayQuestion → Plan Effect
  | .ca30367 x => delayRows "30367" x
  | .ca32406 x => delayRows "32406" x
  | .ca38607 x => delayRows "38607" x
  | .ca40117 x => delayRows "40117" x
  | .ca41106 x => delayRows "41106" x
  | .ca43456 x => delayRows "43456" x
  | .ca45656 x => delayRows "45656" x
  | .ca50142x2 x => delayRows "50142.2" x
  | .ca55226 x => delayRows "55226" x
  | .ca60525 x => delayRows "60525" x
  | .ca8131 x => delayRows "8131" x
  | .ca9156 x => delayRows "9156" x
  | .ca46507 x => delayRows "46507" x

abbrev exciseDelayRule := readPlan exciseDelayPlan
theorem exciseDelay_cases (key : String) (x : ExciseDelayQuestion) (v : Judgments Effect) :
    resolve (exciseDelayRule key) x = some v ↔ permits (exciseDelayRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseTollingQuestion where
  | ca11553x5 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca30362x1 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca38602x5 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca40112x1 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca43452x1 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca45652x1 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca60522x1 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca8128x1 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca9152x1 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca32402x1 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca41101x1 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca46502x1 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca50140x1 (facts : ReturnsAndCollectionLaw.TollTest)
  | ca55222x1 (facts : ReturnsAndCollectionLaw.TollTest)
  deriving Repr, ToJson, FromJson

def exciseTollingPlan : ExciseTollingQuestion → Plan Effect
  | .ca11553x5 x => disabilityRows "11553.5" "11553" x
  | .ca30362x1 x => disabilityRows "30362.1" "30362" x
  | .ca38602x5 x => disabilityRows "38602.5" "38602" x
  | .ca40112x1 x => disabilityRows "40112.1" "40112" x
  | .ca43452x1 x => disabilityRows "43452.1" "43452" x
  | .ca45652x1 x => disabilityRows "45652.1" "45652" x
  | .ca60522x1 x => disabilityRows "60522.1" "60522" x
  | .ca8128x1 x => disabilityRows "8128.1" "8128" x
  | .ca9152x1 x => disabilityRows "9152.1" "9152" x
  | .ca32402x1 x => disabilityRows "32402.1" "32402" x
  | .ca41101x1 x => disabilityRows "41101.1" "41101" x
  | .ca46502x1 x => disabilityRows "46502.1" "46502" x
  | .ca50140x1 x => disabilityRows "50140.1" "50140" x
  | .ca55222x1 x => disabilityRows "55222.1" "55222" x

abbrev exciseTollingRule := readPlan exciseTollingPlan
theorem exciseTolling_cases (key : String) (x : ExciseTollingQuestion) (v : Judgments Effect) :
    resolve (exciseTollingRule key) x = some v ↔ permits (exciseTollingRule key) x v :=
  prescribed_effect _ _ _

inductive DecedentNoticeQuestion where
  | ca30207x1 (facts : EstateRequest)
  | ca32272x1 (facts : EstateRequest)
  | ca38418 (facts : EstateRequest)
  | ca40078 (facts : EstateRequest)
  | ca41077 (facts : EstateRequest)
  | ca46204 (facts : EstateRequest)
  | ca55063 (facts : EstateRequest)
  | ca60316 (facts : EstateRequest)
  | ca7675x1 (facts : EstateRequest)
  | ca8782x1 (facts : EstateRequest)
  | ca43203 (facts : EstateRequest)
  deriving Repr, ToJson, FromJson

def decedentNoticePlan : DecedentNoticeQuestion → Plan Effect
  | .ca30207x1 x => decedentRows "30207.1" x
  | .ca32272x1 x => decedentRows "32272.1" x
  | .ca38418 x => decedentRows "38418" x
  | .ca40078 x => decedentRows "40078" x
  | .ca41077 x => decedentRows "41077" x
  | .ca46204 x => decedentRows "46204" x
  | .ca55063 x => decedentRows "55063" x
  | .ca60316 x => decedentRows "60316" x
  | .ca7675x1 x => decedentRows "7675.1" x
  | .ca8782x1 x => decedentRows "8782.1" x
  | .ca43203 x => decedentRows "43203" x

abbrev decedentNoticeRule := readPlan decedentNoticePlan
theorem decedentNotice_cases (key : String) (x : DecedentNoticeQuestion) (v : Judgments Effect) :
    resolve (decedentNoticeRule key) x = some v ↔ permits (decedentNoticeRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseRecoveryQuestion where
  | ca32431 (facts : ErrorClaim)
  | ca43481 (facts : ErrorClaim)
  | ca45751 (facts : ErrorClaim)
  | ca46541 (facts : ErrorClaim)
  | ca50150 (facts : ErrorClaim)
  | ca55261 (facts : ErrorClaim)
  | ca8171 (facts : ErrorClaim)
  | ca40135 (facts : ErrorClaim)
  | ca41114x1 (facts : ErrorClaim)
  | ca60561 (facts : ErrorClaim)
  | ca9181 (facts : ErrorClaim)
  | ca30381 (facts : ErrorClaim)
  | ca38621 (facts : ErrorClaim)
  deriving Repr, ToJson, FromJson

def exciseRecoveryPlan : ExciseRecoveryQuestion → Plan Effect
  | .ca32431 x => erroneousRows "32431" "The Controller" ["32271", "32311"] x
  | .ca43481 x => erroneousRows "43481" "The Controller" ["43201", "43350"] x
  | .ca45751 x => erroneousRows "45751" "The Controller" ["45201", "45351"] x
  | .ca46541 x => erroneousRows "46541" "The Controller" ["46201", "46301"] x
  | .ca50150 x => erroneousRows "50150" "The Controller" ["50113", "50120.1"] x
  | .ca55261 x => erroneousRows "55261" "The Controller" ["55061", "55101"] x
  | .ca8171 x => erroneousRows "8171" "The Controller" ["7670", "7698"] x
  | .ca40135 x => erroneousRows "40135" "The board" ["40071"] x
  | .ca41114x1 x => erroneousRows "41114.1" "The department" ["41070"] x
  | .ca60561 x => erroneousRows "60561" "The board" ["60310", "60330"] x
  | .ca9181 x => erroneousRows "9181" "The board" ["8776", "8826"] x
  | .ca30381 x => erroneousRows "30381" "The board" ["30173", "30201", "30241"] x
  | .ca38621 x => erroneousRows "38621" "The Controller" ["38411", "38431"] x

abbrev exciseRecoveryRule := readPlan exciseRecoveryPlan
theorem exciseRecovery_cases (key : String) (x : ExciseRecoveryQuestion) (v : Judgments Effect) :
    resolve (exciseRecoveryRule key) x = some v ↔ permits (exciseRecoveryRule key) x v :=
  prescribed_effect _ _ _

inductive TrialLocationQuestion where
  | ca30382 (facts : RecoveryAction)
  | ca32432 (facts : RecoveryAction)
  | ca40136 (facts : RecoveryAction)
  | ca41114x2 (facts : RecoveryAction)
  | ca43482 (facts : RecoveryAction)
  | ca45754 (facts : RecoveryAction)
  | ca46542 (facts : RecoveryAction)
  | ca50150x1 (facts : RecoveryAction)
  | ca55262 (facts : RecoveryAction)
  | ca60562 (facts : RecoveryAction)
  | ca8172 (facts : RecoveryAction)
  | ca9182 (facts : RecoveryAction)
  deriving Repr, ToJson, FromJson

def trialLocationPlan : TrialLocationQuestion → Plan Effect
  | .ca30382 x => venueRows "30382" "30381" x
  | .ca32432 x => venueRows "32432" "32431" x
  | .ca40136 x => venueRows "40136" "40135" x
  | .ca41114x2 x => venueRows "41114.2" "41114.1" x
  | .ca43482 x => venueRows "43482" "43481" x
  | .ca45754 x => venueRows "45754" "45751" x
  | .ca46542 x => venueRows "46542" "46541" x
  | .ca50150x1 x => venueRows "50150.1" "50150" x
  | .ca55262 x => venueRows "55262" "55261" x
  | .ca60562 x => venueRows "60562" "60561" x
  | .ca8172 x => venueRows "8172" "8171" x
  | .ca9182 x => venueRows "9182" "9181" x

abbrev trialLocationRule := readPlan trialLocationPlan
theorem trialLocation_cases (key : String) (x : TrialLocationQuestion) (v : Judgments Effect) :
    resolve (trialLocationRule key) x = some v ↔ permits (trialLocationRule key) x v :=
  prescribed_effect _ _ _

inductive StateProsecutionQuestion where
  | ca32433 (facts : RecoveryAction)
  | ca40137 (facts : RecoveryAction)
  | ca41114x3 (facts : RecoveryAction)
  | ca43483 (facts : RecoveryAction)
  | ca45753 (facts : RecoveryAction)
  | ca46543 (facts : RecoveryAction)
  | ca50150x2 (facts : RecoveryAction)
  | ca60563 (facts : RecoveryAction)
  | ca30383 (facts : RecoveryAction)
  | ca8173 (facts : RecoveryAction)
  | ca9183 (facts : RecoveryAction)
  deriving Repr, ToJson, FromJson

def stateProsecutionPlan : StateProsecutionQuestion → Plan Effect
  | .ca32433 x => prosecutionRows "32433" "32431" x
  | .ca40137 x => prosecutionRows "40137" "40135" x
  | .ca41114x3 x => prosecutionRows "41114.3" "41114.1" x
  | .ca43483 x => prosecutionRows "43483" "43481" x
  | .ca45753 x => prosecutionRows "45753" "45751" x
  | .ca46543 x => prosecutionRows "46543" "46541" x
  | .ca50150x2 x => prosecutionRows "50150.2" "50150" x
  | .ca60563 x => prosecutionRows "60563" "60561" x
  | .ca30383 x => prosecutionRows "30383" "30381" x
  | .ca8173 x => prosecutionRows "8173" "8171" x
  | .ca9183 x => prosecutionRows "9183" "9181" x

abbrev stateProsecutionRule := readPlan stateProsecutionPlan
theorem stateProsecution_cases (key : String) (x : StateProsecutionQuestion) (v : Judgments Effect) :
    resolve (stateProsecutionRule key) x = some v ↔ permits (stateProsecutionRule key) x v :=
  prescribed_effect _ _ _

inductive RefundGraceQuestion where
  | ca30384 (facts : ErrorInterest)
  | ca32432x5 (facts : ErrorInterest)
  | ca38624 (facts : ErrorInterest)
  | ca45752 (facts : ErrorInterest)
  | ca46544 (facts : ErrorInterest)
  | ca50150x5 (facts : ErrorInterest)
  | ca55262x5 (facts : ErrorInterest)
  | ca60564 (facts : ErrorInterest)
  | ca8174 (facts : ErrorInterest)
  | ca9184 (facts : ErrorInterest)
  | ca43484 (facts : ErrorInterest)
  deriving Repr, ToJson, FromJson

def refundGracePlan : RefundGraceQuestion → Plan Effect
  | .ca30384 x => graceRows "30384" "30381" x
  | .ca32432x5 x => graceRows "32432.5" "32431" x
  | .ca38624 x => graceRows "38624" "38621" x
  | .ca45752 x => graceRows "45752" "45751" x
  | .ca46544 x => graceRows "46544" "46541" x
  | .ca50150x5 x => graceRows "50150.5" "50150" x
  | .ca55262x5 x => graceRows "55262.5" "55261" x
  | .ca60564 x => graceRows "60564" "60561" x
  | .ca8174 x => graceRows "8174" "8171" x
  | .ca9184 x => graceRows "9184" "9181" x
  | .ca43484 x => graceRows "43484" "43481" x

abbrev refundGraceRule := readPlan refundGracePlan
theorem refundGrace_cases (key : String) (x : RefundGraceQuestion) (v : Judgments Effect) :
    resolve (refundGraceRule key) x = some v ↔ permits (refundGraceRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
