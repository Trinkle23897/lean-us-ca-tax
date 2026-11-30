import TaxLaw.ExciseManagedAudit
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open ReturnsAndCollectionLaw (resolve permits prescribed_effect)
def scope30457 : AuditScope :=
  ⟨[],false,[.books, .papers, .records, .equipment],"30454"⟩
def scope32458 : AuditScope :=
  ⟨[],false,[.books, .records],"32453"⟩
def scope41133 : AuditScope :=
  ⟨[],false,[.records, .returns],"41130"⟩
def scope43507 : AuditScope :=
  ⟨[],true,[.books, .records],"43502"⟩
def scope45855x6 : AuditScope :=
  ⟨["PRC:48000"],true,[.books, .records],"45852"⟩
def scope46607 : AuditScope :=
  ⟨["GOV:8670.40", "GOV:8670.48"],true,[.books, .records],"46603"⟩
def scope50155x6 : AuditScope :=
  ⟨["HSC:25299.41"],true,[.books, .records],"50153"⟩
def scope55306 : AuditScope :=
  ⟨[],true,[.books, .records],"55302"⟩
def scope60611 : AuditScope :=
  ⟨[],false,[.books, .records, .equipment],"60606"⟩
def scope8258 : AuditScope :=
  ⟨[],false,[.books, .records],"8253"⟩
def scope9259 : AuditScope :=
  ⟨[],false,[.books, .papers, .records, .equipment],"9254"⟩

inductive ExciseAuditChoiceQuestion where
  | ca30457 (facts : ManagedFile)
  | ca32458 (facts : ManagedFile)
  | ca43507 (facts : ManagedFile)
  | ca45855x6 (facts : ManagedFile)
  | ca46607 (facts : ManagedFile)
  | ca50155x6 (facts : ManagedFile)
  | ca55306 (facts : ManagedFile)
  | ca60611 (facts : ManagedFile)
  | ca8258 (facts : ManagedFile)
  | ca9259 (facts : ManagedFile)
  | ca41133 (facts : ManagedFile)
  deriving Repr, ToJson, FromJson

def exciseAuditChoicePlan : ExciseAuditChoiceQuestion → Plan Effect
  | .ca30457 x => administerRows "30457" scope30457 x
  | .ca32458 x => administerRows "32458" scope32458 x
  | .ca43507 x => administerRows "43507" scope43507 x
  | .ca45855x6 x => administerRows "45855.6" scope45855x6 x
  | .ca46607 x => administerRows "46607" scope46607 x
  | .ca50155x6 x => administerRows "50155.6" scope50155x6 x
  | .ca55306 x => administerRows "55306" scope55306 x
  | .ca60611 x => administerRows "60611" scope60611 x
  | .ca8258 x => administerRows "8258" scope8258 x
  | .ca9259 x => administerRows "9259" scope9259 x
  | .ca41133 x => administerRows "41133" scope41133 x

abbrev exciseAuditChoiceRule := readPlan exciseAuditChoicePlan
theorem exciseAuditChoice_cases (key : String) (x : ExciseAuditChoiceQuestion) (v : Judgments Effect) :
    resolve (exciseAuditChoiceRule key) x = some v ↔ permits (exciseAuditChoiceRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseAuditEligibilityQuestion where
  | ca30457x1 (facts : ManagedFile)
  | ca32458x1 (facts : ManagedFile)
  | ca60611x1 (facts : ManagedFile)
  | ca8258x1 (facts : ManagedFile)
  | ca9259x1 (facts : ManagedFile)
  | ca41133x1 (facts : ManagedFile)
  | ca43507x1 (facts : ManagedFile)
  | ca45855x6x1 (facts : ManagedFile)
  | ca46607x1 (facts : ManagedFile)
  | ca50155x6x1 (facts : ManagedFile)
  | ca55306x1 (facts : ManagedFile)
  deriving Repr, ToJson, FromJson

def exciseAuditEligibilityPlan : ExciseAuditEligibilityQuestion → Plan Effect
  | .ca30457x1 x => eligibilityRows "30457.1" scope30457 x
  | .ca32458x1 x => eligibilityRows "32458.1" scope32458 x
  | .ca60611x1 x => eligibilityRows "60611.1" scope60611 x
  | .ca8258x1 x => eligibilityRows "8258.1" scope8258 x
  | .ca9259x1 x => eligibilityRows "9259.1" scope9259 x
  | .ca41133x1 x => eligibilityRows "41133.1" scope41133 x
  | .ca43507x1 x => eligibilityRows "43507.1" scope43507 x
  | .ca45855x6x1 x => eligibilityRows "45855.6.1" scope45855x6 x
  | .ca46607x1 x => eligibilityRows "46607.1" scope46607 x
  | .ca50155x6x1 x => eligibilityRows "50155.6.1" scope50155x6 x
  | .ca55306x1 x => eligibilityRows "55306.1" scope55306 x

abbrev exciseAuditEligibilityRule := readPlan exciseAuditEligibilityPlan
theorem exciseAuditEligibility_cases (key : String) (x : ExciseAuditEligibilityQuestion) (v : Judgments Effect) :
    resolve (exciseAuditEligibilityRule key) x = some v ↔ permits (exciseAuditEligibilityRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseAuditDutiesQuestion where
  | ca30457x2 (facts : ManagedFile)
  | ca9259x2 (facts : ManagedFile)
  | ca32458x2 (facts : ManagedFile)
  | ca8258x2 (facts : ManagedFile)
  | ca41133x2 (facts : ManagedFile)
  | ca43507x2 (facts : ManagedFile)
  | ca45855x6x2 (facts : ManagedFile)
  | ca46607x2 (facts : ManagedFile)
  | ca50155x6x2 (facts : ManagedFile)
  | ca55306x2 (facts : ManagedFile)
  | ca60611x2 (facts : ManagedFile)
  deriving Repr, ToJson, FromJson

def exciseAuditDutiesPlan : ExciseAuditDutiesQuestion → Plan Effect
  | .ca30457x2 x => checklistRows "30457.2" scope30457 x
  | .ca9259x2 x => checklistRows "9259.2" scope9259 x
  | .ca32458x2 x => checklistRows "32458.2" scope32458 x
  | .ca8258x2 x => checklistRows "8258.2" scope8258 x
  | .ca41133x2 x => checklistRows "41133.2" scope41133 x
  | .ca43507x2 x => checklistRows "43507.2" scope43507 x
  | .ca45855x6x2 x => checklistRows "45855.6.2" scope45855x6 x
  | .ca46607x2 x => checklistRows "46607.2" scope46607 x
  | .ca50155x6x2 x => checklistRows "50155.6.2" scope50155x6 x
  | .ca55306x2 x => checklistRows "55306.2" scope55306 x
  | .ca60611x2 x => checklistRows "60611.2" scope60611 x

abbrev exciseAuditDutiesRule := readPlan exciseAuditDutiesPlan
theorem exciseAuditDuties_cases (key : String) (x : ExciseAuditDutiesQuestion) (v : Judgments Effect) :
    resolve (exciseAuditDutiesRule key) x = some v ↔ permits (exciseAuditDutiesRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseInspectionQuestion where
  | ca30457x3 (facts : String)
  | ca9259x3 (facts : String)
  | ca32458x3 (facts : String)
  | ca43507x3 (facts : String)
  | ca45855x6x3 (facts : String)
  | ca46607x3 (facts : String)
  | ca50155x6x3 (facts : String)
  | ca55306x3 (facts : String)
  | ca41133x3 (facts : String)
  | ca60611x3 (facts : String)
  | ca8258x3 (facts : String)
  deriving Repr, ToJson, FromJson

def exciseInspectionPlan : ExciseInspectionQuestion → Plan Effect
  | .ca30457x3 x => retainedRows "30457.3" scope30457 x
  | .ca9259x3 x => retainedRows "9259.3" scope9259 x
  | .ca32458x3 x => retainedRows "32458.3" scope32458 x
  | .ca43507x3 x => retainedRows "43507.3" scope43507 x
  | .ca45855x6x3 x => retainedRows "45855.6.3" scope45855x6 x
  | .ca46607x3 x => retainedRows "46607.3" scope46607 x
  | .ca50155x6x3 x => retainedRows "50155.6.3" scope50155x6 x
  | .ca55306x3 x => retainedRows "55306.3" scope55306 x
  | .ca41133x3 x => retainedRows "41133.3" scope41133 x
  | .ca60611x3 x => retainedRows "60611.3" scope60611 x
  | .ca8258x3 x => retainedRows "8258.3" scope8258 x

abbrev exciseInspectionRule := readPlan exciseInspectionPlan
theorem exciseInspection_cases (key : String) (x : ExciseInspectionQuestion) (v : Judgments Effect) :
    resolve (exciseInspectionRule key) x = some v ↔ permits (exciseInspectionRule key) x v :=
  prescribed_effect _ _ _

inductive ExciseAuditBillQuestion where
  | ca30457x4 (facts : ManagedFile)
  | ca32458x4 (facts : ManagedFile)
  | ca43507x4 (facts : ManagedFile)
  | ca45855x6x4 (facts : ManagedFile)
  | ca46607x4 (facts : ManagedFile)
  | ca50155x6x4 (facts : ManagedFile)
  | ca55306x4 (facts : ManagedFile)
  | ca60611x4 (facts : ManagedFile)
  | ca8258x4 (facts : ManagedFile)
  | ca9259x4 (facts : ManagedFile)
  | ca41133x4 (facts : ManagedFile)
  deriving Repr, ToJson, FromJson

def exciseAuditBillPlan : ExciseAuditBillQuestion → Plan Effect
  | .ca30457x4 x => finalAuditRows "30457.4" scope30457 x
  | .ca32458x4 x => finalAuditRows "32458.4" scope32458 x
  | .ca43507x4 x => finalAuditRows "43507.4" scope43507 x
  | .ca45855x6x4 x => finalAuditRows "45855.6.4" scope45855x6 x
  | .ca46607x4 x => finalAuditRows "46607.4" scope46607 x
  | .ca50155x6x4 x => finalAuditRows "50155.6.4" scope50155x6 x
  | .ca55306x4 x => finalAuditRows "55306.4" scope55306 x
  | .ca60611x4 x => finalAuditRows "60611.4" scope60611 x
  | .ca8258x4 x => finalAuditRows "8258.4" scope8258 x
  | .ca9259x4 x => finalAuditRows "9259.4" scope9259 x
  | .ca41133x4 x => finalAuditRows "41133.4" scope41133 x

abbrev exciseAuditBillRule := readPlan exciseAuditBillPlan
theorem exciseAuditBill_cases (key : String) (x : ExciseAuditBillQuestion) (v : Judgments Effect) :
    resolve (exciseAuditBillRule key) x = some v ↔ permits (exciseAuditBillRule key) x v :=
  prescribed_effect _ _ _

end TaxLaw.StateProcedureLaw
