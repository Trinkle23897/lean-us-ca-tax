import TaxLaw.CollectedReimbursement
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive InsolvencyPreferenceQuestion where
  | ca19253 (facts : InsolvencyClaim)
  | ca30321 (facts : InsolvencyClaim)
  | ca32386 (facts : InsolvencyClaim)
  | ca38531 (facts : InsolvencyClaim)
  | ca40157 (facts : InsolvencyClaim)
  | ca41124 (facts : InsolvencyClaim)
  | ca43446 (facts : InsolvencyClaim)
  | ca45607 (facts : InsolvencyClaim)
  | ca46462 (facts : InsolvencyClaim)
  | ca50138 (facts : InsolvencyClaim)
  | ca55207 (facts : InsolvencyClaim)
  | ca6756 (facts : InsolvencyClaim)
  deriving Repr, ToJson, FromJson

def insolvencyPreferencePlan : InsolvencyPreferenceQuestion → Plan Effect
  | .ca19253 x => preferenceRows "19253" x
  | .ca30321 x => preferenceRows "30321" x
  | .ca32386 x => preferenceRows "32386" x
  | .ca38531 x => preferenceRows "38531" x
  | .ca40157 x => preferenceRows "40157" x
  | .ca41124 x => preferenceRows "41124" x
  | .ca43446 x => preferenceRows "43446" x
  | .ca45607 x => preferenceRows "45607" x
  | .ca46462 x => preferenceRows "46462" x
  | .ca50138 x => preferenceRows "50138" x
  | .ca55207 x => preferenceRows "55207" x
  | .ca6756 x => preferenceRows "6756" x

abbrev insolvencyPreferenceRule := readPlan insolvencyPreferencePlan
theorem insolvencyPreference_cases (key : String) (x : InsolvencyPreferenceQuestion) (v : Judgments Effect) :
    resolve (insolvencyPreferenceRule key) x = some v ↔ permits (insolvencyPreferenceRule key) x v :=
  prescribed_effect _ _ _

inductive CancelUnlawfulTaxQuestion where
  | ca11596 (facts : IllegalAmount)
  | ca38631 (facts : IllegalAmount)
  | ca40121 (facts : IllegalAmount)
  | ca41107 (facts : IllegalAmount)
  | ca60581 (facts : IllegalAmount)
  | ca6981 (facts : IllegalAmount)
  | ca9196 (facts : IllegalAmount)
  | ca32440 (facts : IllegalAmount)
  | ca43491 (facts : IllegalAmount)
  | ca45801 (facts : IllegalAmount)
  | ca46551 (facts : IllegalAmount)
  | ca50151 (facts : IllegalAmount)
  | ca55281 (facts : IllegalAmount)
  | ca8191 (facts : IllegalAmount)
  | ca30421 (facts : IllegalAmount)
  deriving Repr, ToJson, FromJson

def cancelUnlawfulTaxPlan : CancelUnlawfulTaxQuestion → Plan Effect
  | .ca11596 x => cancellationRows "11596" true x
  | .ca38631 x => cancellationRows "38631" true x
  | .ca40121 x => cancellationRows "40121" true x
  | .ca41107 x => cancellationRows "41107" true x
  | .ca60581 x => cancellationRows "60581" true x
  | .ca6981 x => cancellationRows "6981" true x
  | .ca9196 x => cancellationRows "9196" true x
  | .ca32440 x => cancellationRows "32440" false x
  | .ca43491 x => cancellationRows "43491" false x
  | .ca45801 x => cancellationRows "45801" false x
  | .ca46551 x => cancellationRows "46551" false x
  | .ca50151 x => cancellationRows "50151" false x
  | .ca55281 x => cancellationRows "55281" false x
  | .ca8191 x => cancellationRows "8191" true x
  | .ca30421 x => cancellationRows "30421" true x

abbrev cancelUnlawfulTaxRule := readPlan cancelUnlawfulTaxPlan
theorem cancelUnlawfulTax_cases (key : String) (x : CancelUnlawfulTaxQuestion) (v : Judgments Effect) :
    resolve (cancelUnlawfulTaxRule key) x = some v ↔ permits (cancelUnlawfulTaxRule key) x v :=
  prescribed_effect _ _ _

inductive CreditExcessLedgerQuestion where
  | ca30361 (facts : LedgerReview)
  | ca60521 (facts : LedgerReview)
  | ca46501 (facts : LedgerReview)
  | ca40111 (facts : LedgerReview)
  | ca11551 (facts : LedgerReview)
  | ca55221 (facts : LedgerReview)
  | ca41100 (facts : LedgerReview)
  | ca32401 (facts : LedgerReview)
  | ca38601 (facts : LedgerReview)
  | ca43451 (facts : LedgerReview)
  | ca45651 (facts : LedgerReview)
  | ca50139 (facts : LedgerReview)
  | ca8126 (facts : LedgerReview)
  | ca9151 (facts : LedgerReview)
  | ca6901 (facts : LedgerReview)
  deriving Repr, ToJson, FromJson

def creditExcessLedgerPlan : CreditExcessLedgerQuestion → Plan Effect
  | .ca30361 x => excessLedgerRows "30361" true x
  | .ca60521 x => excessLedgerRows "60521" true x
  | .ca46501 x => excessLedgerRows "46501" false x
  | .ca40111 x => excessLedgerRows "40111" true x
  | .ca11551 x => excessLedgerRows "11551" true x
  | .ca55221 x => excessLedgerRows "55221" false x
  | .ca41100 x => excessLedgerRows "41100" true x
  | .ca32401 x => excessLedgerRows "32401" false x
  | .ca38601 x => excessLedgerRows "38601" true x
  | .ca43451 x => excessLedgerRows "43451" false x
  | .ca45651 x => excessLedgerRows "45651" false x
  | .ca50139 x => excessLedgerRows "50139" false x
  | .ca8126 x => excessLedgerRows "8126" false x
  | .ca9151 x => excessLedgerRows "9151" true x
  | .ca6901 x => excessLedgerRows "6901" true x

abbrev creditExcessLedgerRule := readPlan creditExcessLedgerPlan
theorem creditExcessLedger_cases (key : String) (x : CreditExcessLedgerQuestion) (v : Judgments Effect) :
    resolve (creditExcessLedgerRule key) x = some v ↔ permits (creditExcessLedgerRule key) x v :=
  prescribed_effect _ _ _

inductive ReturnOfExcessChargeQuestion where
  | ca30361x5 (facts : ReimbursementCharge)
  | ca43451x5 (facts : ReimbursementCharge)
  | ca45651x5 (facts : ReimbursementCharge)
  | ca46501x5 (facts : ReimbursementCharge)
  | ca50139x5 (facts : ReimbursementCharge)
  | ca60521x5 (facts : ReimbursementCharge)
  | ca6901x5 (facts : ReimbursementCharge)
  | ca8127x5 (facts : ReimbursementCharge)
  | ca9151x5 (facts : ReimbursementCharge)
  | ca55221x5 (facts : ReimbursementCharge)
  deriving Repr, ToJson, FromJson

def returnOfExcessChargePlan : ReturnOfExcessChargeQuestion → Plan Effect
  | .ca30361x5 x => returnedChargeRows "30361.5" "activity" x
  | .ca43451x5 x => returnedChargeRows "43451.5" "activity" x
  | .ca45651x5 x => returnedChargeRows "45651.5" "solid waste" x
  | .ca46501x5 x => returnedChargeRows "46501.5" "activity" x
  | .ca50139x5 x => returnedChargeRows "50139.5" "activity" x
  | .ca60521x5 x => returnedChargeRows "60521.5" "transaction" x
  | .ca6901x5 x => returnedChargeRows "6901.5" "transaction" x
  | .ca8127x5 x => returnedChargeRows "8127.5" "transaction" x
  | .ca9151x5 x => returnedChargeRows "9151.5" "transaction" x
  | .ca55221x5 x => returnedChargeRows "55221.5" "activity" x

abbrev returnOfExcessChargeRule := readPlan returnOfExcessChargePlan
theorem returnOfExcessCharge_cases (key : String) (x : ReturnOfExcessChargeQuestion) (v : Judgments Effect) :
    resolve (returnOfExcessChargeRule key) x = some v ↔ permits (returnOfExcessChargeRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
