import TaxLaw.BehavioralFundTransfers
import TaxLaw.PersonalFilingForms
import TaxLaw.FranchiseReceiptFunds
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)

inductive StateIncomeFormsQuestion where
  | ca19582 (facts : PersonalFormDesign)
  | ca19582x5 (facts : ShortFormIncome)
  | ca19585 (facts : ResidenceAtFiling)
  deriving Repr, ToJson, FromJson

def stateIncomeFormsPlan : StateIncomeFormsQuestion → Plan Effect
  | .ca19582 x => returnDesignRows "19582" x
  | .ca19582x5 x => shortFormRows "19582.5" x
  | .ca19585 x => residenceFormRows "19585" x

abbrev stateIncomeFormsRule := readPlan stateIncomeFormsPlan
theorem stateIncomeForms_cases (key : String) (x : StateIncomeFormsQuestion) (v : Judgments Effect) :
    resolve (stateIncomeFormsRule key) x = some v ↔ permits (stateIncomeFormsRule key) x v :=
  prescribed_effect _ _ _

inductive CalFileOutreachQuestion where
  | ca19586 (facts : PaperlessOutreach)
  deriving Repr, ToJson, FromJson

def calFileOutreachPlan : CalFileOutreachQuestion → Plan DisclosureAnswer
  | .ca19586 x => paperlessRows "19586" x

abbrev calFileOutreachRule := readPlan calFileOutreachPlan
theorem calFileOutreach_cases (key : String) (x : CalFileOutreachQuestion) (v : Judgments DisclosureAnswer) :
    resolve (calFileOutreachRule key) x = some v ↔ permits (calFileOutreachRule key) x v :=
  prescribed_effect _ _ _

inductive SpecialTaxServiceChargesQuestion where
  | ca19590 (facts : SpecializedFee)
  | ca19591 (facts : SpecializedFee)
  deriving Repr, ToJson, FromJson

def specialTaxServiceChargesPlan : SpecialTaxServiceChargesQuestion → Plan Effect
  | .ca19590 x => specialServiceRows "19590" x
  | .ca19591 x => specialServiceRows "19591" x

abbrev specialTaxServiceChargesRule := readPlan specialTaxServiceChargesPlan
theorem specialTaxServiceCharges_cases (key : String) (x : SpecialTaxServiceChargesQuestion) (v : Judgments Effect) :
    resolve (specialTaxServiceChargesRule key) x = some v ↔ permits (specialTaxServiceChargesRule key) x v :=
  prescribed_effect _ _ _

inductive BehavioralHealthAnnualTransferQuestion where
  | ca19602x5 (facts : BehavioralFunding)
  deriving Repr, ToJson, FromJson

def behavioralHealthAnnualTransferPlan : BehavioralHealthAnnualTransferQuestion → Plan RegionalEffect
  | .ca19602x5 x => behaviorFundRows "19602.5" x

abbrev behavioralHealthAnnualTransferRule := readPlan behavioralHealthAnnualTransferPlan
theorem behavioralHealthAnnualTransfer_cases (key : String) (x : BehavioralHealthAnnualTransferQuestion) (v : Judgments RegionalEffect) :
    resolve (behavioralHealthAnnualTransferRule key) x = some v ↔ permits (behavioralHealthAnnualTransferRule key) x v :=
  prescribed_effect _ _ _

inductive RefundAndCorporationFundsQuestion where
  | ca19604 (facts : CorporateFundReceipts)
  | ca19611 (facts : RefundFundNeed)
  deriving Repr, ToJson, FromJson

def refundAndCorporationFundsPlan : RefundAndCorporationFundsQuestion → Plan Effect
  | .ca19604 x => corporateFundRows "19604" x
  | .ca19611 x => reliefPaymentRows "19611" x

abbrev refundAndCorporationFundsRule := readPlan refundAndCorporationFundsPlan
theorem refundAndCorporationFunds_cases (key : String) (x : RefundAndCorporationFundsQuestion) (v : Judgments Effect) :
    resolve (refundAndCorporationFundsRule key) x = some v ↔ permits (refundAndCorporationFundsRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
