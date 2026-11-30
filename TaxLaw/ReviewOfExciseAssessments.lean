import TaxLaw.ClaimsForLargerDeterminations
import TaxLaw.PaymentAtFinality
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PetitionForReviewQuestion where
  | ca30261 (facts : ReviewPetition)
  | ca32301 (facts : ReviewPetition)
  | ca38441 (facts : ReviewPetition)
  | ca40091 (facts : ReviewPetition)
  | ca41085 (facts : ReviewPetition)
  | ca43301 (facts : ReviewPetition)
  | ca45301 (facts : ReviewPetition)
  | ca46351 (facts : ReviewPetition)
  | ca50114 (facts : ReviewPetition)
  | ca55081 (facts : ReviewPetition)
  | ca60350 (facts : ReviewPetition)
  | ca7710 (facts : ReviewPetition)
  | ca8851 (facts : ReviewPetition)
  | ca6561 (facts : ReviewPetition)
  | ca30261x5 (facts : ReviewPetition)
  | ca32301x5 (facts : ReviewPetition)
  | ca38442 (facts : ReviewPetition)
  | ca40092 (facts : ReviewPetition)
  | ca41086 (facts : ReviewPetition)
  | ca43302 (facts : ReviewPetition)
  | ca45302 (facts : ReviewPetition)
  | ca46352 (facts : ReviewPetition)
  | ca50115 (facts : ReviewPetition)
  | ca55082 (facts : ReviewPetition)
  | ca60351 (facts : ReviewPetition)
  | ca7710x5 (facts : ReviewPetition)
  | ca8851x5 (facts : ReviewPetition)
  | ca6561x5 (facts : ReviewPetition)
  deriving Repr, ToJson, FromJson

def petitionForReviewPlan : PetitionForReviewQuestion → Plan Effect
  | .ca30261 x => reviewWindowRows "30261" "30201" x
  | .ca32301 x => reviewWindowRows "32301" "32271" x
  | .ca38441 x => reviewWindowRows "38441" "38411" x
  | .ca40091 x => reviewWindowRows "40091" "40071" x
  | .ca41085 x => reviewWindowRows "41085" "41070" x
  | .ca43301 x => reviewWindowRows "43301" "43201" x
  | .ca45301 x => reviewWindowRows "45301" "45201" x
  | .ca46351 x => reviewWindowRows "46351" "46201" x
  | .ca50114 x => reviewWindowRows "50114" "50113" x
  | .ca55081 x => reviewWindowRows "55081" "55061" x
  | .ca60350 x => reviewWindowRows "60350" "60310" x
  | .ca7710 x => reviewWindowRows "7710" "7670" x
  | .ca8851 x => reviewWindowRows "8851" "8776" x
  | .ca6561 x => reviewWindowRows "6561" "6481" x
  | .ca30261x5 x => petitionContentRows "30261.5" "30201" x
  | .ca32301x5 x => petitionContentRows "32301.5" "32271" x
  | .ca38442 x => petitionContentRows "38442" "38411" x
  | .ca40092 x => petitionContentRows "40092" "40071" x
  | .ca41086 x => petitionContentRows "41086" "41070" x
  | .ca43302 x => petitionContentRows "43302" "43201" x
  | .ca45302 x => petitionContentRows "45302" "45201" x
  | .ca46352 x => petitionContentRows "46352" "46201" x
  | .ca50115 x => petitionContentRows "50115" "50113" x
  | .ca55082 x => petitionContentRows "55082" "55061" x
  | .ca60351 x => petitionContentRows "60351" "60310" x
  | .ca7710x5 x => petitionContentRows "7710.5" "7670" x
  | .ca8851x5 x => petitionContentRows "8851.5" "8776" x
  | .ca6561x5 x => petitionContentRows "6561.5" "6481" x

abbrev petitionForReviewRule := readPlan petitionForReviewPlan
theorem petitionForReview_cases (key : String) (x : PetitionForReviewQuestion) (v : Judgments Effect) :
    resolve (petitionForReviewRule key) x = some v ↔ permits (petitionForReviewRule key) x v :=
  prescribed_effect _ _ _

inductive ReconsiderWithHearingQuestion where
  | ca30262 (facts : ReviewPetition)
  | ca32302 (facts : ReviewPetition)
  | ca38443 (facts : ReviewPetition)
  | ca40093 (facts : ReviewPetition)
  | ca41087 (facts : ReviewPetition)
  | ca43303 (facts : ReviewPetition)
  | ca45303 (facts : ReviewPetition)
  | ca46353 (facts : ReviewPetition)
  | ca50116 (facts : ReviewPetition)
  | ca55083 (facts : ReviewPetition)
  | ca60352 (facts : ReviewPetition)
  | ca7711 (facts : ReviewPetition)
  | ca8852 (facts : ReviewPetition)
  | ca6562 (facts : ReviewPetition)
  | ca30263 (facts : ReviewPetition)
  | ca32304 (facts : ReviewPetition)
  | ca38445 (facts : ReviewPetition)
  | ca40095 (facts : ReviewPetition)
  | ca41089 (facts : ReviewPetition)
  | ca43305 (facts : ReviewPetition)
  | ca45305 (facts : ReviewPetition)
  | ca46355 (facts : ReviewPetition)
  | ca50118 (facts : ReviewPetition)
  | ca55085 (facts : ReviewPetition)
  | ca60354 (facts : ReviewPetition)
  | ca7712 (facts : ReviewPetition)
  | ca8853 (facts : ReviewPetition)
  | ca6564 (facts : ReviewPetition)
  deriving Repr, ToJson, FromJson

def reconsiderWithHearingPlan : ReconsiderWithHearingQuestion → Plan Effect
  | .ca30262 x => administrativeHearingRows "30262" "30201" x
  | .ca32302 x => administrativeHearingRows "32302" "32271" x
  | .ca38443 x => administrativeHearingRows "38443" "38411" x
  | .ca40093 x => administrativeHearingRows "40093" "40071" x
  | .ca41087 x => administrativeHearingRows "41087" "41070" x
  | .ca43303 x => administrativeHearingRows "43303" "43201" x
  | .ca45303 x => administrativeHearingRows "45303" "45201" x
  | .ca46353 x => administrativeHearingRows "46353" "46201" x
  | .ca50116 x => administrativeHearingRows "50116" "50113" x
  | .ca55083 x => administrativeHearingRows "55083" "55061" x
  | .ca60352 x => administrativeHearingRows "60352" "60310" x
  | .ca7711 x => administrativeHearingRows "7711" "7670" x
  | .ca8852 x => administrativeHearingRows "8852" "8776" x
  | .ca6562 x => administrativeHearingRows "6562" "6481" x
  | .ca30263 x => petitionOrderRows "30263" "30201" x
  | .ca32304 x => petitionOrderRows "32304" "32271" x
  | .ca38445 x => petitionOrderRows "38445" "38411" x
  | .ca40095 x => petitionOrderRows "40095" "40071" x
  | .ca41089 x => petitionOrderRows "41089" "41070" x
  | .ca43305 x => petitionOrderRows "43305" "43201" x
  | .ca45305 x => petitionOrderRows "45305" "45201" x
  | .ca46355 x => petitionOrderRows "46355" "46201" x
  | .ca50118 x => petitionOrderRows "50118" "50113" x
  | .ca55085 x => petitionOrderRows "55085" "55061" x
  | .ca60354 x => petitionOrderRows "60354" "60310" x
  | .ca7712 x => petitionOrderRows "7712" "7670" x
  | .ca8853 x => petitionOrderRows "8853" "8776" x
  | .ca6564 x => petitionOrderRows "6564" "6481" x

abbrev reconsiderWithHearingRule := readPlan reconsiderWithHearingPlan
theorem reconsiderWithHearing_cases (key : String) (x : ReconsiderWithHearingQuestion) (v : Judgments Effect) :
    resolve (reconsiderWithHearingRule key) x = some v ↔ permits (reconsiderWithHearingRule key) x v :=
  prescribed_effect _ _ _

inductive ModifyDeterminationQuestion where
  | ca30266 (facts : ChangedDetermination)
  | ca32303 (facts : ChangedDetermination)
  | ca38444 (facts : ChangedDetermination)
  | ca40094 (facts : ChangedDetermination)
  | ca41088 (facts : ChangedDetermination)
  | ca43304 (facts : ChangedDetermination)
  | ca45304 (facts : ChangedDetermination)
  | ca46354 (facts : ChangedDetermination)
  | ca50117 (facts : ChangedDetermination)
  | ca55084 (facts : ChangedDetermination)
  | ca60353 (facts : ChangedDetermination)
  | ca7711x5 (facts : ChangedDetermination)
  | ca8852x5 (facts : ChangedDetermination)
  | ca6563 (facts : ChangedDetermination)
  deriving Repr, ToJson, FromJson

def modifyDeterminationPlan : ModifyDeterminationQuestion → Plan Effect
  | .ca30266 x => modificationRows "30266" "30201" x
  | .ca32303 x => modificationRows "32303" "32271" x
  | .ca38444 x => modificationRows "38444" "38411" x
  | .ca40094 x => modificationRows "40094" "40071" x
  | .ca41088 x => modificationRows "41088" "41070" x
  | .ca43304 x => modificationRows "43304" "43201" x
  | .ca45304 x => modificationRows "45304" "45201" x
  | .ca46354 x => modificationRows "46354" "46201" x
  | .ca50117 x => modificationRows "50117" "50113" x
  | .ca55084 x => modificationRows "55084" "55061" x
  | .ca60353 x => modificationRows "60353" "60310" x
  | .ca7711x5 x => modificationRows "7711.5" "7670" x
  | .ca8852x5 x => modificationRows "8852.5" "8776" x
  | .ca6563 x => modificationRows "6563" "6481" x

abbrev modifyDeterminationRule := readPlan modifyDeterminationPlan
theorem modifyDetermination_cases (key : String) (x : ModifyDeterminationQuestion) (v : Judgments Effect) :
    resolve (modifyDeterminationRule key) x = some v ↔ permits (modifyDeterminationRule key) x v :=
  prescribed_effect _ _ _

inductive BalanceWhenFinalQuestion where
  | ca30264 (facts : BalanceAtFinality)
  | ca32305 (facts : BalanceAtFinality)
  | ca38446 (facts : BalanceAtFinality)
  | ca40096 (facts : BalanceAtFinality)
  | ca41090 (facts : BalanceAtFinality)
  | ca43306 (facts : BalanceAtFinality)
  | ca45306 (facts : BalanceAtFinality)
  | ca46356 (facts : BalanceAtFinality)
  | ca50119 (facts : BalanceAtFinality)
  | ca55086 (facts : BalanceAtFinality)
  | ca60355 (facts : BalanceAtFinality)
  | ca7713 (facts : BalanceAtFinality)
  | ca8854 (facts : BalanceAtFinality)
  | ca6565 (facts : BalanceAtFinality)
  deriving Repr, ToJson, FromJson

def balanceWhenFinalPlan : BalanceWhenFinalQuestion → Plan Effect
  | .ca30264 x => payAtFinalityRows "30264" "30201" x
  | .ca32305 x => payAtFinalityRows "32305" "32271" x
  | .ca38446 x => payAtFinalityRows "38446" "38411" x
  | .ca40096 x => payAtFinalityRows "40096" "40071" x
  | .ca41090 x => payAtFinalityRows "41090" "41070" x
  | .ca43306 x => payAtFinalityRows "43306" "43201" x
  | .ca45306 x => payAtFinalityRows "45306" "45201" x
  | .ca46356 x => payAtFinalityRows "46356" "46201" x
  | .ca50119 x => payAtFinalityRows "50119" "50113" x
  | .ca55086 x => payAtFinalityRows "55086" "55061" x
  | .ca60355 x => payAtFinalityRows "60355" "60310" x
  | .ca7713 x => payAtFinalityRows "7713" "7670" x
  | .ca8854 x => payAtFinalityRows "8854" "8776" x
  | .ca6565 x => payAtFinalityRows "6565" "6481" x

abbrev balanceWhenFinalRule := readPlan balanceWhenFinalPlan
theorem balanceWhenFinal_cases (key : String) (x : BalanceWhenFinalQuestion) (v : Judgments Effect) :
    resolve (balanceWhenFinalRule key) x = some v ↔ permits (balanceWhenFinalRule key) x v :=
  prescribed_effect _ _ _

inductive FuelLedgerNoticeQuestion where
  | ca7715 (facts : MotorFuelNotice)
  | ca7716 (facts : MotorFuelNotice)
  deriving Repr, ToJson, FromJson

def fuelLedgerNoticePlan : FuelLedgerNoticeQuestion → Plan Effect
  | .ca7715 x => motorFuelLedgerRows "7715" x
  | .ca7716 x => motorFuelLedgerRows "7716" x

abbrev fuelLedgerNoticeRule := readPlan fuelLedgerNoticePlan
theorem fuelLedgerNotice_cases (key : String) (x : FuelLedgerNoticeQuestion) (v : Judgments Effect) :
    resolve (fuelLedgerNoticeRule key) x = some v ↔ permits (fuelLedgerNoticeRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
