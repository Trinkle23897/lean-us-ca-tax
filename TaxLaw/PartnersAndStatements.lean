import TaxLaw.ReadingEveryParagraph
import TaxLaw.PartnershipAuditElection
import TaxLaw.AdviserReturns
import TaxLaw.TaxProcedureDecisions
namespace TaxLaw.HouseholdCreditsLaw
open TaxLaw.CodeConstructionLaw (Norm clause Judgment judge three_judgments Plan sentence Judgments decidePlan coveredRows readPlan right_section_only claimAt decision_at every_effect_iff every_paragraph_answered Interpretation interpretationOf CoversSource every_answer_on_record)
open Lean
open TaxLaw.ReturnsAndCollectionLaw (resolve permits Resolution casesFor resolve_by_cases prescribed_effect)
open California (Date)

structure PartnershipFiling where
  partnership761 : Bool
  noIncomeOrDeductibleOrCreditExpense : Bool
  certificationOrSpecialFilingRequired : Bool
  foreign : Bool
  unitedStatesSourceOrConnected : Bool × Bool
  excludedByRegulation : Bool
  california : StateContacts
  registered : Bool
  limitedPartnership17935b : Bool
  llcClassifiedPartnership : Bool
  electionForStateResident : Bool
  taxYearStart : Date
  close : Date
  authorizedDue : Option Date
  holidays : List Date
  nominee : Bool
  unrelatedTrade512 : Bool
  investmentPartnershipAndPartner743e2 : Bool
  specialIdRule18621_5 : Bool
  deriving Repr,ToJson,FromJson

def returns6031 (x : PartnershipFiling) :=
  x.partnership761 && !x.excludedByRegulation &&
    if x.foreign then x.unitedStatesSourceOrConnected.1 || x.unitedStatesSourceOrConnected.2
    else !x.noIncomeOrDeductibleOrCreditExpense || x.certificationOrSpecialFilingRequired

def here568 (x : PartnershipFiling) :=
  x.california.organized || x.california.doesBusiness || x.registered

def returns565 (x : PartnershipFiling) :=
  !(x.llcClassifiedPartnership && here568 x) &&
   (x.limitedPartnership17935b || hasContacts x.california || x.registered || x.electionForStateResident)

def periodValid (p : PartnershipFiling) :=
  p.taxYearStart.valid && p.close.valid && p.taxYearStart.stamp≤p.close.stamp
def nominalPartnerDue (p : PartnershipFiling) (monthsLater : Nat) : Option Date :=
  if !periodValid p || !p.authorizedDue.all (·.valid) then none
  else some (p.authorizedDue.getD (Returns.fifteenth p.close monthsLater))

def partnersDue (q : PartnershipFiling) (monthsLater : Nat) :=
  let day := nominalPartnerDue q monthsLater
  BbaEffect.due day (finalDue day q.holidays)

structure K1Update where
  election : AuditElection
  changeAfterDueDate : Bool
  modification6225c : Bool
  pushOut6226 : Bool
  secretaryPermits : Bool
  deriving Repr,ToJson,FromJson

def barredK1Change (c : K1Update) :=
  c.changeAfterDueDate && !(optedOut c.election || c.modification6225c || c.pushOut6226 || c.secretaryPermits)

inductive PartnershipReturn where
  | statements6031 (p : PartnershipFiling) (change : K1Update)
  | distribute565 (p : PartnershipFiling)
  deriving Repr,ToJson,FromJson

def partnershipPlan : PartnershipReturn → Plan BbaEffect
 | .statements6031 p update =>
    let files := returns6031 p
    let change := files && update.changeAfterDueDate
    let nominee := p.nominee && (!p.foreign || files)
    ⟨"US:6031",[
    [clause files False (.required "Report gross income, deductions, prescribed data, partner names, addresses and distributive shares."),
     clause files False (partnersDue p 3)],
    [clause files False (.required "Furnish prescribed statements by the due date to anyone who was a partner or nominee for any part of the year."),
     clause (files ∧ barredK1Change update) False (.required "No amendment of partner statements after the return deadline.")],
    [clause (change ∧ optedOut update.election) False (.permitted "Exception to statement amendment restriction.")],
    [clause (change ∧ update.modification6225c) False (.permitted "Exception to statement amendment restriction.")],
    [clause (change ∧ update.pushOut6226) False (.permitted "Exception to statement amendment restriction.")],
    [clause (change ∧ update.secretaryPermits) False (.permitted "Exception to statement amendment restriction.")],
    [clause True False (.status (nominee))],
    [clause nominee False (.required "Report principal name, address and prescribed data to the partnership.")],
    [clause nominee False (.required "Transmit furnished information to principal.")],
    [clause (files ∧ p.unrelatedTrade512) False (.required "Report information for 512(a)(1) business income or loss without 512(b)(8)–(15).")],
    [clause p.foreign files (.permitted "Except foreign partnership from preceding provisions.")],
    [clause True False (.status (p.foreign && files))],
    [clause True False (.status (p.unitedStatesSourceOrConnected.1))],
    [clause True False (.status (p.unitedStatesSourceOrConnected.2))],
    [clause (files ∧ p.foreign) False (.permitted "Treasury may simplify the foreign partnership filing procedures.")],
    [clause (files ∧ p.investmentPartnershipAndPartner743e2) False (.required "Give covered partners information for section 743(e) disallowed losses.")]]⟩
 | .distribute565 p =>
    let applies := periodValid p && p.taxYearStart.year≥2016
    let files := applies && returns565 p
    let nominee := p.nominee && applies
    ⟨"18633",[
    [clause files False (.required "File specific gross income and Part 10 deductions signed under penalty of perjury by a partner."),
     clause files p.specialIdRule18621_5 (.required "Report owner identity, TIN and shares including nonresidents."),
     clause files False (partnersDue p 3)],
    [clause (applies ∧ p.limitedPartnership17935b) False (.required "File required LP return, including when no California business is conducted."),
     clause (applies ∧ p.limitedPartnership17935b ∧ ¬p.california.doesBusiness) False (.required "Use information prescribed by FTB for this LP.")],
    [clause files False (.required "By the partnership due date furnish prescribed information to partners and nominees for any part of the year.")],
    [clause True False (.status (nominee))],
    [clause nominee False (.required "Give principal name, address, TIN and prescribed data to the partnership.")],
    [clause nominee False (.required "Transmit furnished information to principal.")],
    [clause (files ∧ p.unrelatedTrade512) False (.required "Apply 6031(d) UBTI separate information rule.")],
    [clause (files ∧ p.investmentPartnershipAndPartner743e2) False (.required "Apply 6031(f) except as otherwise provided.")],
    [clause True False (.status (applies)),
     clause (¬periodValid p) False .invalidCalendar,
     clause (periodValid p ∧ ¬applies) False .partYearRequired]]⟩

def nonregisteredSourceLLC (registered : Bool) : PartnershipFiling :=
 ⟨true,false,false,false,(true,false),false,⟨false,false,true⟩,registered,false,true,false,
  ⟨2025,1,1⟩,⟨2025,12,31⟩,none,[],true,false,false,false⟩
def latePartnerChange (n : Nat) : K1Update := ⟨oneOwnerMore n,true,false,false,false⟩

theorem one_statement_changes_amendment_right :
   !barredK1Change (latePartnerChange 0) && barredK1Change (latePartnerChange 1) := by decide +kernel

theorem same_source_registration :
   returns565 (nonregisteredSourceLLC false) && !returns565 (nonregisteredSourceLLC true) := by decide +kernel


abbrev PartnershipReturnOutcome := Judgments BbaEffect
abbrev ownerStatementsDutyRule := readPlan partnershipPlan

theorem ownerStatementsDuty_cases (k : String) (x : PartnershipReturn) (v : PartnershipReturnOutcome) :
    resolve (ownerStatementsDutyRule k) x=some v ↔ permits (ownerStatementsDutyRule k) x v :=
  prescribed_effect (ownerStatementsDutyRule k) x v
end TaxLaw.HouseholdCreditsLaw
