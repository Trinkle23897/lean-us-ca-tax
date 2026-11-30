import TaxLaw.ExciseActionParagraphs
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive ClaimToRecoverQuestion where
  | ca11554 (facts : LiteralLaw.GroundRecord)
  | ca60523 (facts : LiteralLaw.GroundRecord)
  | ca8129 (facts : LiteralLaw.GroundRecord)
  | ca9153 (facts : LiteralLaw.GroundRecord)
  | ca11572 (facts : LiteralLaw.CourtRecovery)
  | ca32412 (facts : LiteralLaw.CourtRecovery)
  | ca43472 (facts : LiteralLaw.CourtRecovery)
  | ca45702 (facts : LiteralLaw.CourtRecovery)
  | ca46522 (facts : LiteralLaw.CourtRecovery)
  | ca55242 (facts : LiteralLaw.CourtRecovery)
  | ca60542 (facts : LiteralLaw.CourtRecovery)
  | ca9172 (facts : LiteralLaw.CourtRecovery)
  | ca12979 (facts : LiteralLaw.GroundRecord)
  | ca13102 (facts : LiteralLaw.CourtRecovery)
  | ca30402 (facts : LiteralLaw.CourtRecovery)
  | ca38603 (facts : LiteralLaw.GroundRecord)
  | ca40113 (facts : LiteralLaw.GroundRecord)
  | ca41102 (facts : LiteralLaw.GroundRecord)
  | ca38612 (facts : LiteralLaw.CourtRecovery)
  | ca40126 (facts : LiteralLaw.CourtRecovery)
  | ca41109 (facts : LiteralLaw.CourtRecovery)
  | ca50144 (facts : LiteralLaw.CourtRecovery)
  | ca8147 (facts : LiteralLaw.CourtRecovery)
  deriving Repr, ToJson, FromJson

def claimToRecoverPlan : ClaimToRecoverQuestion → Plan RefundActionResult
  | .ca11554 x => refundActionRows "11554" (.form (.simple false false false)) LiteralLaw.Question.form x
  | .ca60523 x => refundActionRows "60523" (.form (.simple false false false)) LiteralLaw.Question.form x
  | .ca8129 x => refundActionRows "8129" (.form (.simple false false false)) LiteralLaw.Question.form x
  | .ca9153 x => refundActionRows "9153" (.form (.simple false false false)) LiteralLaw.Question.form x
  | .ca11572 x => refundActionRows "11572" (.prior ⟨.assessed,.general⟩) LiteralLaw.Question.claim x
  | .ca32412 x => refundActionRows "32412" (.prior ⟨.assessed,.general⟩) LiteralLaw.Question.claim x
  | .ca43472 x => refundActionRows "43472" (.prior ⟨.assessed,.general⟩) LiteralLaw.Question.claim x
  | .ca45702 x => refundActionRows "45702" (.prior ⟨.assessed,.general⟩) LiteralLaw.Question.claim x
  | .ca46522 x => refundActionRows "46522" (.prior ⟨.assessed,.general⟩) LiteralLaw.Question.claim x
  | .ca55242 x => refundActionRows "55242" (.prior ⟨.assessed,.general⟩) LiteralLaw.Question.claim x
  | .ca60542 x => refundActionRows "60542" (.prior ⟨.assessed,.general⟩) LiteralLaw.Question.claim x
  | .ca9172 x => refundActionRows "9172" (.prior ⟨.assessed,.general⟩) LiteralLaw.Question.claim x
  | .ca12979 x => refundActionRows "12979" (.form (.simple true true false)) LiteralLaw.Question.form x
  | .ca13102 x => refundActionRows "13102" (.prior ⟨.assessed,.insurance⟩) LiteralLaw.Question.claim x
  | .ca30402 x => refundActionRows "30402" (.prior ⟨.determined,.general⟩) LiteralLaw.Question.claim x
  | .ca38603 x => refundActionRows "38603" (.form (.simple true false true)) LiteralLaw.Question.form x
  | .ca40113 x => refundActionRows "40113" (.form (.simple true false true)) LiteralLaw.Question.form x
  | .ca41102 x => refundActionRows "41102" (.form (.simple true false true)) LiteralLaw.Question.form x
  | .ca38612 x => refundActionRows "38612" (.prior ⟨.determined,.articleAt 38601⟩) LiteralLaw.Question.claim x
  | .ca40126 x => refundActionRows "40126" (.prior ⟨.determined,.articleOne⟩) LiteralLaw.Question.claim x
  | .ca41109 x => refundActionRows "41109" (.prior ⟨.determined,.articleOne⟩) LiteralLaw.Question.claim x
  | .ca50144 x => refundActionRows "50144" (.prior ⟨.assessed,.chapter⟩) LiteralLaw.Question.claim x
  | .ca8147 x => refundActionRows "8147" (.prior ⟨.collectedOrPaid,.eitherArticle⟩) LiteralLaw.Question.claim x

abbrev claimToRecoverRule := readPlan claimToRecoverPlan
theorem claimToRecover_cases (key : String) (x : ClaimToRecoverQuestion) (v : Judgments RefundActionResult) :
    resolve (claimToRecoverRule key) x = some v ↔ permits (claimToRecoverRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseNoticeActionsQuestion where
  | ca11573 (facts : LiteralLaw.CourtSteps)
  | ca11574 (facts : LiteralLaw.CourtSteps)
  | ca32414 (facts : LiteralLaw.CourtSteps)
  | ca43474 (facts : LiteralLaw.CourtSteps)
  | ca45704 (facts : LiteralLaw.CourtSteps)
  | ca46524 (facts : LiteralLaw.CourtSteps)
  | ca55244 (facts : LiteralLaw.CourtSteps)
  | ca9173x5 (facts : LiteralLaw.CourtSteps)
  | ca30403 (facts : LiteralLaw.CourtSteps)
  | ca32413 (facts : LiteralLaw.CourtSteps)
  | ca43473 (facts : LiteralLaw.CourtSteps)
  | ca45703 (facts : LiteralLaw.CourtSteps)
  | ca46523 (facts : LiteralLaw.CourtSteps)
  | ca55243 (facts : LiteralLaw.CourtSteps)
  | ca60543 (facts : LiteralLaw.CourtSteps)
  | ca9173 (facts : LiteralLaw.CourtSteps)
  | ca38613 (facts : LiteralLaw.CourtSteps)
  | ca40127 (facts : LiteralLaw.CourtSteps)
  | ca41110 (facts : LiteralLaw.CourtSteps)
  | ca41111 (facts : LiteralLaw.CourtSteps)
  | ca50145 (facts : LiteralLaw.CourtSteps)
  | ca60544 (facts : LiteralLaw.CourtSteps)
  | ca8148 (facts : LiteralLaw.CourtSteps)
  deriving Repr, ToJson, FromJson

def exciseNoticeActionsPlan : ExciseNoticeActionsQuestion → Plan RefundActionResult
  | .ca11573 x => refundNoticeRows "11573" .cityState x
  | .ca11574 x => refundActionRows "11574" (.silence (.board false false)) LiteralLaw.Question.when x
  | .ca32414 x => refundActionRows "32414" (.silence (.board false false)) LiteralLaw.Question.when x
  | .ca43474 x => refundActionRows "43474" (.silence (.board false false)) LiteralLaw.Question.when x
  | .ca45704 x => refundActionRows "45704" (.silence (.board false false)) LiteralLaw.Question.when x
  | .ca46524 x => refundActionRows "46524" (.silence (.board false false)) LiteralLaw.Question.when x
  | .ca55244 x => refundActionRows "55244" (.silence (.board false false)) LiteralLaw.Question.when x
  | .ca9173x5 x => refundActionRows "9173.5" (.silence (.board false false)) LiteralLaw.Question.when x
  | .ca30403 x => refundNoticeRows "30403" .cityOrCounty x
  | .ca32413 x => refundNoticeRows "32413" .sacramento x
  | .ca43473 x => refundNoticeRows "43473" .sacramento x
  | .ca45703 x => refundNoticeRows "45703" .sacramento x
  | .ca46523 x => refundNoticeRows "46523" .sacramento x
  | .ca55243 x => refundNoticeRows "55243" .sacramento x
  | .ca60543 x => refundNoticeRows "60543" .sacramento x
  | .ca9173 x => refundNoticeRows "9173" .sacramento x
  | .ca38613 x => refundNoticeRows "38613" (.waiver 38601) x
  | .ca40127 x => refundNoticeRows "40127" (.chapter 40111) x
  | .ca41110 x => refundNoticeRows "41110" .departmental x
  | .ca41111 x => refundActionRows "41111" (.silence .department) LiteralLaw.Question.when x
  | .ca50145 x => refundNoticeRows "50145" .commas x
  | .ca60544 x => refundActionRows "60544" (.silence (.board false true)) LiteralLaw.Question.when x
  | .ca8148 x => refundNoticeRows "8148" .separate x

abbrev exciseNoticeActionsRule := readPlan exciseNoticeActionsPlan
theorem exciseNoticeActions_cases (key : String) (x : ExciseNoticeActionsQuestion) (v : Judgments RefundActionResult) :
    resolve (exciseNoticeActionsRule key) x = some v ↔ permits (exciseNoticeActionsRule key) x v :=
  prescribed_effect _ _ _

inductive RefundAwardsQuestion where
  | ca11575 (facts : LiteralLaw.Judgment)
  | ca13106 (facts : LiteralLaw.Judgment)
  | ca32416 (facts : LiteralLaw.Judgment)
  | ca43476 (facts : LiteralLaw.Judgment)
  | ca32417 (facts : AwardWithRates)
  | ca40130 (facts : AwardWithRates)
  | ca38615 (facts : LiteralLaw.Judgment)
  | ca38616 (facts : AwardWithRates)
  | ca40129 (facts : LiteralLaw.Judgment)
  | ca41112 (facts : LiteralLaw.Judgment)
  | ca41113 (facts : AwardWithRates)
  | ca43477 (facts : AwardWithRates)
  | ca45707 (facts : AwardWithRates)
  | ca46527 (facts : AwardWithRates)
  | ca50148x1 (facts : AwardWithRates)
  | ca45706 (facts : LiteralLaw.Judgment)
  | ca46526 (facts : LiteralLaw.Judgment)
  | ca55246 (facts : LiteralLaw.Judgment)
  | ca55247 (facts : AwardWithRates)
  | ca60547 (facts : AwardWithRates)
  | ca8151 (facts : AwardWithRates)
  deriving Repr, ToJson, FromJson

def refundAwardsPlan : RefundAwardsQuestion → Plan RefundActionResult
  | .ca11575 x => refundActionRows "11575" (.allocate .ownPart) privateCarAward x
  | .ca13106 x => refundActionRows "13106" (.allocate .payableTaxes) LiteralLaw.Question.award x
  | .ca32416 x => refundActionRows "32416" (.allocate .dueTaxes) LiteralLaw.Question.award x
  | .ca43476 x => refundActionRows "43476" (.allocate .dueTaxes) LiteralLaw.Question.award x
  | .ca32417 x => refundAwardInterestRows "32417" (.general false false false) x
  | .ca40130 x => refundAwardInterestRows "40130" (.general false false false) x
  | .ca38615 x => refundActionRows "38615" (.allocate .timber) LiteralLaw.Question.award x
  | .ca38616 x => refundAwardInterestRows "38616" .timber x
  | .ca40129 x => refundActionRows "40129" (.allocate .surcharge) LiteralLaw.Question.award x
  | .ca41112 x => refundActionRows "41112" (.allocate .surcharge) LiteralLaw.Question.award x
  | .ca41113 x => refundAwardInterestRows "41113" (.general true false false) x
  | .ca43477 x => refundAwardInterestRows "43477" (.general false false true) x
  | .ca45707 x => refundAwardInterestRows "45707" (.general false false true) x
  | .ca46527 x => refundAwardInterestRows "46527" (.general false false true) x
  | .ca50148x1 x => refundAwardInterestRows "50148.1" (.general false false true) x
  | .ca45706 x => refundActionRows "45706" (.allocate (.fees true)) LiteralLaw.Question.award x
  | .ca46526 x => refundActionRows "46526" (.allocate (.fees true)) LiteralLaw.Question.award x
  | .ca55246 x => refundActionRows "55246" (.allocate (.fees false)) LiteralLaw.Question.award x
  | .ca55247 x => refundAwardInterestRows "55247" (.general false true true) x
  | .ca60547 x => refundAwardInterestRows "60547" .thereof x
  | .ca8151 x => refundAwardInterestRows "8151" .thereof x

abbrev refundAwardsRule := readPlan refundAwardsPlan
theorem refundAwards_cases (key : String) (x : RefundAwardsQuestion) (v : Judgments RefundActionResult) :
    resolve (refundAwardsRule key) x = some v ↔ permits (refundAwardsRule key) x v :=
  prescribed_effect _ _ _

inductive ProcessAndPartiesQuestion where
  | ca41114 (facts : LiteralLaw.Plaintiff)
  | ca43471 (facts : LiteralLaw.Process)
  | ca45701 (facts : LiteralLaw.Process)
  | ca46521 (facts : LiteralLaw.Process)
  | ca50143 (facts : LiteralLaw.Process)
  | ca60548 (facts : LiteralLaw.Plaintiff)
  deriving Repr, ToJson, FromJson

def processAndPartiesPlan : ProcessAndPartiesQuestion → Plan RefundActionResult
  | .ca41114 x => refundActionRows "41114" (.litigant ⟨.department,false,.amount⟩) LiteralLaw.Question.party x
  | .ca43471 x => refundActionRows "43471" (.prevention .officeTax) LiteralLaw.Question.process x
  | .ca45701 x => refundActionRows "45701" (.prevention .officeFee) LiteralLaw.Question.process x
  | .ca46521 x => refundActionRows "46521" (.prevention .officeFee) LiteralLaw.Question.process x
  | .ca50143 x => refundActionRows "50143" (.prevention .officeFee) LiteralLaw.Question.process x
  | .ca60548 x => refundActionRows "60548" (.litigant ⟨.board,false,.tax⟩) LiteralLaw.Question.party x

abbrev processAndPartiesRule := readPlan processAndPartiesPlan
theorem processAndParties_cases (key : String) (x : ProcessAndPartiesQuestion) (v : Judgments RefundActionResult) :
    resolve (processAndPartiesRule key) x = some v ↔ permits (processAndPartiesRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
