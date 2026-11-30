import TaxLaw.TaxActionEvidence
import TaxLaw.TaxRecoveryAgreements
import TaxLaw.RevenueAuthority
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive PublicTaxWarrantQuestion where
  | ca11501 (facts : TaxWarrant)
  | ca19231 (facts : TaxWarrant)
  | ca19232 (facts : TaxWarrant)
  | ca30341 (facts : TaxWarrant)
  | ca32365 (facts : TaxWarrant)
  | ca38541 (facts : TaxWarrant)
  | ca40161 (facts : TaxWarrant)
  | ca41125 (facts : TaxWarrant)
  | ca43421 (facts : TaxWarrant)
  | ca45501 (facts : TaxWarrant)
  | ca46431 (facts : TaxWarrant)
  | ca50125 (facts : TaxWarrant)
  | ca55161 (facts : TaxWarrant)
  | ca60451 (facts : TaxWarrant)
  | ca6776 (facts : TaxWarrant)
  | ca7881 (facts : TaxWarrant)
  | ca7882 (facts : TaxWarrant)
  | ca9001 (facts : TaxWarrant)
  deriving Repr, ToJson, FromJson

def publicTaxWarrantPlan : PublicTaxWarrantQuestion → Plan Effect
  | .ca11501 x => warrantRows "11501" ⟨.board,4,10,some "11495",true,false⟩ x
  | .ca19231 x => warrantRows "19231" ⟨.franchiseBoard,0,0,none,true,true⟩ x
  | .ca19232 x => warrantRows "19232" ⟨.franchiseBoard,0,0,none,true,true⟩ x
  | .ca30341 x => warrantRows "30341" ⟨.board,3,10,none,true,false⟩ x
  | .ca32365 x => warrantRows "32365" ⟨.board,3,10,some "32362",true,false⟩ x
  | .ca38541 x => warrantRows "38541" ⟨.board,3,10,some "38523",true,false⟩ x
  | .ca40161 x => warrantRows "40161" ⟨.board,5,0,none,false,false⟩ x
  | .ca41125 x => warrantRows "41125" ⟨.department,5,0,none,false,false⟩ x
  | .ca43421 x => warrantRows "43421" ⟨.board,3,10,some "43412",true,false⟩ x
  | .ca45501 x => warrantRows "45501" ⟨.board,3,3,none,true,false⟩ x
  | .ca46431 x => warrantRows "46431" ⟨.board,3,3,none,true,false⟩ x
  | .ca50125 x => warrantRows "50125" ⟨.board,3,3,none,true,false⟩ x
  | .ca55161 x => warrantRows "55161" ⟨.department,3,10,none,true,true⟩ x
  | .ca60451 x => warrantRows "60451" ⟨.board,3,10,none,true,false⟩ x
  | .ca6776 x => warrantRows "6776" ⟨.board,3,10,some "6738",true,true⟩ x
  | .ca7881 x => warrantRows "7881" ⟨.controller,3,10,none,true,false⟩ x
  | .ca7882 x => warrantRows "7882" ⟨.controller,3,10,none,true,false⟩ x
  | .ca9001 x => warrantRows "9001" ⟨.board,3,10,none,true,false⟩ x

abbrev publicTaxWarrantRule := readPlan publicTaxWarrantPlan
theorem publicTaxWarrant_cases (key : String) (x : PublicTaxWarrantQuestion) (v : Judgments Effect) :
    resolve (publicTaxWarrantRule key) x = some v ↔ permits (publicTaxWarrantRule key) x v :=
  prescribed_effect _ _ _

inductive TaxWarrantExpenseQuestion where
  | ca11502 (facts : ServiceExpenses)
  | ca19233 (facts : ServiceExpenses)
  | ca30342 (facts : ServiceExpenses)
  | ca32366 (facts : ServiceExpenses)
  | ca38542 (facts : ServiceExpenses)
  | ca40162 (facts : ServiceExpenses)
  | ca41126 (facts : ServiceExpenses)
  | ca43422 (facts : ServiceExpenses)
  | ca45502 (facts : ServiceExpenses)
  | ca46432 (facts : ServiceExpenses)
  | ca50126 (facts : ServiceExpenses)
  | ca55162 (facts : ServiceExpenses)
  | ca60452 (facts : ServiceExpenses)
  | ca6777 (facts : ServiceExpenses)
  | ca7883 (facts : ServiceExpenses)
  | ca9002 (facts : ServiceExpenses)
  | ca11503 (facts : ServiceExpenses)
  | ca19234 (facts : ServiceExpenses)
  | ca30343 (facts : ServiceExpenses)
  | ca32367 (facts : ServiceExpenses)
  | ca38543 (facts : ServiceExpenses)
  | ca40163 (facts : ServiceExpenses)
  | ca41127 (facts : ServiceExpenses)
  | ca43423 (facts : ServiceExpenses)
  | ca45503 (facts : ServiceExpenses)
  | ca46433 (facts : ServiceExpenses)
  | ca50127 (facts : ServiceExpenses)
  | ca55163 (facts : ServiceExpenses)
  | ca60453 (facts : ServiceExpenses)
  | ca6778 (facts : ServiceExpenses)
  | ca7884 (facts : ServiceExpenses)
  | ca9003 (facts : ServiceExpenses)
  deriving Repr, ToJson, FromJson

def taxWarrantExpensePlan : TaxWarrantExpenseQuestion → Plan Effect
  | .ca11502 x => costsPaidRows "11502" .board .discretionaryAdvance false x
  | .ca19233 x => costsPaidRows "19233" .franchiseBoard .requiredAdvanceOrPay true x
  | .ca30342 x => costsPaidRows "30342" .board .uponCompletion false x
  | .ca32366 x => costsPaidRows "32366" .board .discretionaryAdvance false x
  | .ca38542 x => costsPaidRows "38542" .board .discretionaryAdvance false x
  | .ca40162 x => costsPaidRows "40162" .board .uponCompletion false x
  | .ca41126 x => costsPaidRows "41126" .department .uponCompletion false x
  | .ca43422 x => costsPaidRows "43422" .board .discretionaryAdvance false x
  | .ca45502 x => costsPaidRows "45502" .board .discretionaryAdvance false x
  | .ca46432 x => costsPaidRows "46432" .board .discretionaryAdvance false x
  | .ca50126 x => costsPaidRows "50126" .board .discretionaryAdvance false x
  | .ca55162 x => costsPaidRows "55162" .department .discretionaryAdvance true x
  | .ca60452 x => costsPaidRows "60452" .board .discretionaryAdvance false x
  | .ca6777 x => costsPaidRows "6777" .board .discretionaryAdvance true x
  | .ca7883 x => costsPaidRows "7883" .controller .discretionaryAdvance false x
  | .ca9002 x => costsPaidRows "9002" .board .discretionaryAdvance false x
  | .ca11503 x => expenseDebtRows "11503" "tax" .board false x
  | .ca19234 x => expenseDebtRows "19234" "tax" .franchiseBoard true x
  | .ca30343 x => expenseDebtRows "30343" "tax" .board false x
  | .ca32367 x => expenseDebtRows "32367" "tax" .board false x
  | .ca38543 x => expenseDebtRows "38543" "tax" .board false x
  | .ca40163 x => expenseDebtRows "40163" "surcharge" .board false x
  | .ca41127 x => expenseDebtRows "41127" "surcharge" .department false x
  | .ca43423 x => expenseDebtRows "43423" "tax" .board false x
  | .ca45503 x => expenseDebtRows "45503" "fee" .board false x
  | .ca46433 x => expenseDebtRows "46433" "fee" .board false x
  | .ca50127 x => expenseDebtRows "50127" "fee" .board false x
  | .ca55163 x => expenseDebtRows "55163" "fee" .department true x
  | .ca60453 x => expenseDebtRows "60453" "tax" .board false x
  | .ca6778 x => expenseDebtRows "6778" "tax" .board true x
  | .ca7884 x => expenseDebtRows "7884" "tax" .controller false x
  | .ca9003 x => expenseDebtRows "9003" "tax" .board false x

abbrev taxWarrantExpenseRule := readPlan taxWarrantExpensePlan
theorem taxWarrantExpense_cases (key : String) (x : TaxWarrantExpenseQuestion) (v : Judgments Effect) :
    resolve (taxWarrantExpenseRule key) x = some v ↔ permits (taxWarrantExpenseRule key) x v :=
  prescribed_effect _ _ _

inductive StateJudicialCollectionQuestion where
  | ca11471 (facts : CollectionSuit)
  | ca19371 (facts : FranchiseSuit)
  | ca19375 (facts : CollectionSuit)
  | ca30301 (facts : CollectionSuit)
  | ca32351 (facts : CollectionSuit)
  | ca38511 (facts : CollectionSuit)
  | ca40141 (facts : CollectionSuit)
  | ca41115 (facts : CollectionSuit)
  | ca43401 (facts : CollectionSuit)
  | ca45401 (facts : CollectionSuit)
  | ca46411 (facts : CollectionSuit)
  | ca50121 (facts : CollectionSuit)
  | ca55121 (facts : CollectionSuit)
  | ca60421 (facts : CollectionSuit)
  | ca6711 (facts : CollectionSuit)
  | ca7861 (facts : CollectionSuit)
  | ca7862 (facts : CollectionSuit)
  | ca7863 (facts : CollectionSuit)
  | ca8971 (facts : CollectionSuit)
  deriving Repr, ToJson, FromJson

def stateJudicialCollectionPlan : StateJudicialCollectionQuestion → Plan Effect
  | .ca11471 x => suitRows "11471" [] x
  | .ca19371 x => franchiseSuitRows "19371" x
  | .ca19375 x => otherFranchiseSuit "19375" x
  | .ca30301 x => referralRows "30301" x
  | .ca32351 x => referralRows "32351" x
  | .ca38511 x => suitRows "38511" [] x
  | .ca40141 x => suitRows "40141" ["40071", "40081", "40091"] x
  | .ca41115 x => suitRows "41115" ["41070", "41080", "41085"] x
  | .ca43401 x => referralRows "43401" x
  | .ca45401 x => referralRows "45401" x
  | .ca46411 x => referralRows "46411" x
  | .ca50121 x => referralRows "50121" x
  | .ca55121 x => referralRows "55121" x
  | .ca60421 x => suitRows "60421" [] x
  | .ca6711 x => suitRows "6711" [] x
  | .ca7861 x => controllerSuitRows "7861" x
  | .ca7862 x => controllerSuitRows "7862" x
  | .ca7863 x => controllerSuitRows "7863" x
  | .ca8971 x => suitRows "8971" [] x

abbrev stateJudicialCollectionRule := readPlan stateJudicialCollectionPlan
theorem stateJudicialCollection_cases (key : String) (x : StateJudicialCollectionQuestion) (v : Judgments Effect) :
    resolve (stateJudicialCollectionRule key) x = some v ↔ permits (stateJudicialCollectionRule key) x v :=
  prescribed_effect _ _ _

inductive ProsecuteStateActionQuestion where
  | ca11472 (facts : CivilAction)
  | ca38512 (facts : CivilAction)
  | ca38622 (facts : CivilAction)
  | ca38623 (facts : CivilAction)
  | ca40142 (facts : CivilAction)
  | ca41116 (facts : CivilAction)
  | ca6712 (facts : CivilAction)
  | ca6962 (facts : CivilAction)
  | ca6963 (facts : CivilAction)
  | ca19372 (facts : CivilAction)
  | ca19412 (facts : CivilAction)
  | ca19413 (facts : CivilAction)
  deriving Repr, ToJson, FromJson

def prosecuteStateActionPlan : ProsecuteStateActionQuestion → Plan Effect
  | .ca11472 x => civilActionRows "11472" "11471" x
  | .ca38512 x => civilActionRows "38512" "38511" x
  | .ca38622 x => civilActionRows "38622" "38621" x
  | .ca38623 x => civilActionRows "38623" "38621" x
  | .ca40142 x => civilActionRows "40142" "40141" x
  | .ca41116 x => civilActionRows "41116" "41115" x
  | .ca6712 x => civilActionRows "6712" "6711" x
  | .ca6962 x => civilActionRows "6962" "6961" x
  | .ca6963 x => civilActionRows "6963" "6961" x
  | .ca19372 x => civilActionRows "19372" "19371" x
  | .ca19412 x => civilActionRows "19412" "19411" x
  | .ca19413 x => civilActionRows "19413" "19411" x

abbrev prosecuteStateActionRule := readPlan prosecuteStateActionPlan
theorem prosecuteStateAction_cases (key : String) (x : ProsecuteStateActionQuestion) (v : Judgments Effect) :
    resolve (prosecuteStateActionRule key) x = some v ↔ permits (prosecuteStateActionRule key) x v :=
  prescribed_effect _ _ _

inductive AttachmentAndCertificateQuestion where
  | ca11473 (facts : InterimSuit)
  | ca11474 (facts : InterimSuit)
  | ca19373 (facts : InterimSuit)
  | ca19374 (facts : InterimSuit)
  | ca30302 (facts : InterimSuit)
  | ca30303 (facts : InterimSuit)
  | ca38513 (facts : InterimSuit)
  | ca38514 (facts : InterimSuit)
  | ca40143 (facts : InterimSuit)
  | ca40144 (facts : InterimSuit)
  | ca41117 (facts : InterimSuit)
  | ca41118 (facts : InterimSuit)
  | ca60422 (facts : InterimSuit)
  | ca60423 (facts : InterimSuit)
  | ca6713 (facts : InterimSuit)
  | ca6714 (facts : InterimSuit)
  | ca7864 (facts : InterimSuit)
  | ca7865 (facts : InterimSuit)
  | ca8972 (facts : InterimSuit)
  | ca8973 (facts : InterimSuit)
  | ca32352 (facts : InterimSuit)
  | ca43402 (facts : InterimSuit)
  | ca45402 (facts : InterimSuit)
  | ca46412 (facts : InterimSuit)
  | ca50122 (facts : InterimSuit)
  | ca55122 (facts : InterimSuit)
  deriving Repr, ToJson, FromJson

def attachmentAndCertificatePlan : AttachmentAndCertificateQuestion → Plan Effect
  | .ca11473 x => suitEvidenceRows "11473" "11471" .exceptShowing false x
  | .ca11474 x => suitEvidenceRows "11474" "11471" .unspecified true x
  | .ca19373 x => suitEvidenceRows "19373" "19371" .exceptShowing false x
  | .ca19374 x => suitEvidenceRows "19374" "19371" .unspecified true x
  | .ca30302 x => suitEvidenceRows "30302" "30301" .exceptShowing false x
  | .ca30303 x => suitEvidenceRows "30303" "30301" .unspecified true x
  | .ca38513 x => suitEvidenceRows "38513" "38511" .noBondOrAffidavit false x
  | .ca38514 x => suitEvidenceRows "38514" "38511" .unspecified true x
  | .ca40143 x => suitEvidenceRows "40143" "40141" .noBondOrAffidavit false x
  | .ca40144 x => suitEvidenceRows "40144" "40141" .unspecified true x
  | .ca41117 x => suitEvidenceRows "41117" "41115" .noAffidavit false x
  | .ca41118 x => suitEvidenceRows "41118" "41115" .unspecified true x
  | .ca60422 x => suitEvidenceRows "60422" "60421" .exceptShowing false x
  | .ca60423 x => suitEvidenceRows "60423" "60421" .unspecified true x
  | .ca6713 x => suitEvidenceRows "6713" "6711" .exceptShowing false x
  | .ca6714 x => suitEvidenceRows "6714" "6711" .unspecified true x
  | .ca7864 x => suitEvidenceRows "7864" "7862" .exceptShowing false x
  | .ca7865 x => suitEvidenceRows "7865" "7862" .unspecified true x
  | .ca8972 x => suitEvidenceRows "8972" "8971" .exceptShowing false x
  | .ca8973 x => suitEvidenceRows "8973" "8971" .unspecified true x
  | .ca32352 x => suitEvidenceRows "32352" "" .exceptShowing true x
  | .ca43402 x => suitEvidenceRows "43402" "" .chapterFive true x
  | .ca45402 x => suitEvidenceRows "45402" "" .chapterFive true x
  | .ca46412 x => suitEvidenceRows "46412" "" .chapterFive true x
  | .ca50122 x => suitEvidenceRows "50122" "" .chapterFive true x
  | .ca55122 x => suitEvidenceRows "55122" "" .chapterFive true x

abbrev attachmentAndCertificateRule := readPlan attachmentAndCertificatePlan
theorem attachmentAndCertificate_cases (key : String) (x : AttachmentAndCertificateQuestion) (v : Judgments Effect) :
    resolve (attachmentAndCertificateRule key) x = some v ↔ permits (attachmentAndCertificateRule key) x v :=
  prescribed_effect _ _ _

inductive UseTaxSummonsQuestion where
  | ca6715 (facts : UseProcess)
  deriving Repr, ToJson, FromJson

def useTaxSummonsPlan : UseTaxSummonsQuestion → Plan Effect
  | .ca6715 x => useTaxServiceRows "6715" x

abbrev useTaxSummonsRule := readPlan useTaxSummonsPlan
theorem useTaxSummons_cases (key : String) (x : UseTaxSummonsQuestion) (v : Judgments Effect) :
    resolve (useTaxSummonsRule key) x = some v ↔ permits (useTaxSummonsRule key) x v :=
  prescribed_effect _ _ _

inductive CumulativeTaxRemediesQuestion where
  | ca11531 (facts : ParallelAction)
  | ca19251 (facts : ParallelAction)
  | ca30351 (facts : ParallelAction)
  | ca32385 (facts : ParallelAction)
  | ca38572 (facts : ParallelAction)
  | ca43445 (facts : ParallelAction)
  | ca45606 (facts : ParallelAction)
  | ca46461 (facts : ParallelAction)
  | ca50137 (facts : ParallelAction)
  | ca55206 (facts : ParallelAction)
  | ca60491 (facts : ParallelAction)
  | ca6827 (facts : ParallelAction)
  | ca7982 (facts : ParallelAction)
  | ca9031 (facts : ParallelAction)
  | ca11532 (facts : ParallelAction)
  | ca19252 (facts : ParallelAction)
  | ca30352 (facts : ParallelAction)
  | ca38573 (facts : ParallelAction)
  | ca6828 (facts : ParallelAction)
  deriving Repr, ToJson, FromJson

def cumulativeTaxRemediesPlan : CumulativeTaxRemediesQuestion → Plan Effect
  | .ca11531 x => parallelRows "11531" [.board,.attorneyGeneral] false x
  | .ca19251 x => parallelRows "19251" [.franchiseBoard] false x
  | .ca30351 x => parallelRows "30351" [.board,.attorneyGeneral] false x
  | .ca32385 x => parallelRows "32385" [.board,.attorneyGeneral] true x
  | .ca38572 x => parallelRows "38572" [.board,.attorneyGeneral] false x
  | .ca43445 x => parallelRows "43445" [.board,.attorneyGeneral] true x
  | .ca45606 x => parallelRows "45606" [.board,.attorneyGeneral] true x
  | .ca46461 x => parallelRows "46461" [.board,.attorneyGeneral] true x
  | .ca50137 x => parallelRows "50137" [.board,.attorneyGeneral] true x
  | .ca55206 x => parallelRows "55206" [.board,.attorneyGeneral] true x
  | .ca60491 x => parallelRows "60491" [.board] false x
  | .ca6827 x => parallelRows "6827" [.board,.attorneyGeneral] false x
  | .ca7982 x => parallelRows "7982" [.controller,.attorneyGeneral] false x
  | .ca9031 x => parallelRows "9031" [.board] false x
  | .ca11532 x => forPeopleRows "11532" .board x
  | .ca19252 x => forPeopleRows "19252" .franchiseBoard x
  | .ca30352 x => forPeopleRows "30352" .board x
  | .ca38573 x => forPeopleRows "38573" .board x
  | .ca6828 x => forPeopleRows "6828" .board x

abbrev cumulativeTaxRemediesRule := readPlan cumulativeTaxRemediesPlan
theorem cumulativeTaxRemedies_cases (key : String) (x : CumulativeTaxRemediesQuestion) (v : Judgments Effect) :
    resolve (cumulativeTaxRemediesRule key) x = some v ↔ permits (cumulativeTaxRemediesRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseRegulationQuestion where
  | ca11651 (facts : RegulatoryAct)
  | ca30451 (facts : RegulatoryAct)
  | ca32451 (facts : RegulatoryAct)
  | ca38701 (facts : RegulatoryAct)
  | ca40171 (facts : RegulatoryAct)
  | ca41128 (facts : RegulatoryAct)
  | ca43501 (facts : RegulatoryAct)
  | ca45851 (facts : RegulatoryAct)
  | ca46601 (facts : RegulatoryAct)
  | ca55301 (facts : RegulatoryAct)
  | ca60601 (facts : RegulatoryAct)
  | ca7051 (facts : RegulatoryAct)
  | ca8251 (facts : RegulatoryAct)
  | ca9251 (facts : RegulatoryAct)
  deriving Repr, ToJson, FromJson

def exciseRegulationPlan : ExciseRegulationQuestion → Plan Effect
  | .ca11651 x => administrationPower "11651" true x
  | .ca30451 x => administrationPower "30451" true x
  | .ca32451 x => administrationPower "32451" false x
  | .ca38701 x => administrationPower "38701" true x
  | .ca40171 x => administrationPower "40171" true x
  | .ca41128 x => administrationPower "41128" false x
  | .ca43501 x => administrationPower "43501" false x
  | .ca45851 x => administrationPower "45851" false x
  | .ca46601 x => administrationPower "46601" false x
  | .ca55301 x => administrationPower "55301" false x
  | .ca60601 x => administrationPower "60601" true x
  | .ca7051 x => administrationPower "7051" true x
  | .ca8251 x => administrationPower "8251" true x
  | .ca9251 x => administrationPower "9251" true x

abbrev exciseRegulationRule := readPlan exciseRegulationPlan
theorem exciseRegulation_cases (key : String) (x : ExciseRegulationQuestion) (v : Judgments Effect) :
    resolve (exciseRegulationRule key) x = some v ↔ permits (exciseRegulationRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseTaxStaffQuestion where
  | ca30452 (facts : Hiring)
  | ca32454 (facts : Hiring)
  | ca38702 (facts : Hiring)
  | ca43503 (facts : Hiring)
  | ca45853 (facts : Hiring)
  | ca46604 (facts : Hiring)
  | ca50154 (facts : Hiring)
  | ca55303 (facts : Hiring)
  | ca7052 (facts : Hiring)
  | ca9252 (facts : Hiring)
  deriving Repr, ToJson, FromJson

def exciseTaxStaffPlan : ExciseTaxStaffQuestion → Plan Effect
  | .ca30452 x => officerHiringRows "30452" false x
  | .ca32454 x => officerHiringRows "32454" true x
  | .ca38702 x => officerHiringRows "38702" false x
  | .ca43503 x => officerHiringRows "43503" true x
  | .ca45853 x => officerHiringRows "45853" true x
  | .ca46604 x => officerHiringRows "46604" true x
  | .ca50154 x => officerHiringRows "50154" true x
  | .ca55303 x => officerHiringRows "55303" true x
  | .ca7052 x => officerHiringRows "7052" false x
  | .ca9252 x => officerHiringRows "9252" false x

abbrev exciseTaxStaffRule := readPlan exciseTaxStaffPlan
theorem exciseTaxStaff_cases (key : String) (x : ExciseTaxStaffQuestion) (v : Judgments Effect) :
    resolve (exciseTaxStaffRule key) x = some v ↔ permits (exciseTaxStaffRule key) x v :=
  prescribed_effect _ _ _

inductive StateDebtAgreementQuestion where
  | ca19376 (facts : CollectionContract)
  | ca19377 (facts : CollectionContract)
  | ca19377x5 (facts : CollectionContract)
  | ca19291 (facts : InboundDebt)
  | ca38575 (facts : CollectionContract)
  | ca6830 (facts : CollectionContract)
  | ca6835 (facts : CollectionContract)
  | ca6850 (facts : InboundDebt)
  deriving Repr, ToJson, FromJson

def stateDebtAgreementPlan : StateDebtAgreementQuestion → Plan Effect
  | .ca19376 x => contractorRows "19376" x
  | .ca19377 x => delinquentContractRows "19377" x
  | .ca19377x5 x => delinquentContractRows "19377.5" x
  | .ca19291 x => reciprocalRows "19291" x
  | .ca38575 x => contractorRows "38575" x
  | .ca6830 x => contractorRows "6830" x
  | .ca6835 x => delinquentContractRows "6835" x
  | .ca6850 x => reciprocalRows "6850" x

abbrev stateDebtAgreementRule := readPlan stateDebtAgreementPlan
theorem stateDebtAgreement_cases (key : String) (x : StateDebtAgreementQuestion) (v : Judgments Effect) :
    resolve (stateDebtAgreementRule key) x = some v ↔ permits (stateDebtAgreementRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
