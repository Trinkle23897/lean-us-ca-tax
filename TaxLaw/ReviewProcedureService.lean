import TaxLaw.ReviewProcedureCommon
import TaxLaw.PublicTaxWarrants
import TaxLaw.ExciseFilingAuthority

namespace TaxLaw.ReviewProcedure
open Lean CodeConstructionLaw StateProcedureLaw

def publication (a : Agency) (whenDue : PaymentTime) (patrol : Bool) (x : ServiceExpenses) : Findings :=
  let applicable := x.warrantService && allowedOfficer patrol x.officer
  let due := costsPayable whenDue patrol x
  let printCost := applicable && x.newspaperPublicationCents > 0
  let accepted := x.newspaperApprovedBy == some a
  [showIf x.warrantService (.finding "Officer covered" (allowedOfficer patrol x.officer)),
   showIf (applicable && !due) (.barred "Payment before completion of service"),
   showIf (printCost && !accepted) (.barred "Payment of unapproved publication fees"),
   showIf (printCost && !accepted) (.duty ("Obtain approval of newspaper fees from the " ++ agencyName a ++ ".")),
   showIf due (match whenDue with
     | .discretionaryAdvance => .right "Pay or advance authorized writ expenses."
     | .requiredAdvanceOrPay => .duty "Pay or advance authorized writ expenses."
     | .uponCompletion => .duty "Pay authorized expenses of completed service."),
   showIf due (.cents (warrantCosts a x))]

def documentedService (a : Agency) : ServiceExpenses :=
  { serviceExample with completed := true, officer := .sheriff, newspaperApprovedBy := some a }

def publicationRule (a : Agency) (whenDue : PaymentTime) (patrol : Bool) :=
  ReviewEvidence.rule (publication a whenDue patrol) (documentedService a)

theorem agency_approval_and_service (a : Agency) (w : PaymentTime) (patrol : Bool)
    (isAgency : a ≠ .court) :
    warrantCosts a serviceExample = 1410 ∧
    costsPayable w patrol (documentedService a) = true ∧
    warrantCosts a (documentedService a) = 1460 := by
  simp [documentedService, serviceExample, warrantCosts, ordinaryCosts,
        costsPayable, allowedOfficer, Ne.symm isAgency]

inductive NoticeKind where
  | estimateAndDecision | withPenalty | diesel
  deriving DecidableEq

def essentialItems : NoticeKind → List EstimateItem
  | .estimateAndDecision => [.estimate,.determination]
  | .withPenalty => [.estimate,.determination,.penalty]
  | .diesel => [.estimate,.tax,.interest,.penalty]

def omitted (k : NoticeKind) (x : EstimateNotice) :=
  (essentialItems k).filter (fun item => !x.contents.contains item)

def describeItem : EstimateItem → String
  | .estimate => "estimate"
  | .determination => "determination"
  | .tax => "tax"
  | .interest => "interest"
  | .penalty => "penalty"

def estimateNotice (k : NoticeKind) (x : EstimateNotice) : Findings :=
  let recipient := match k with
    | .estimateAndDecision => "user"
    | .withPenalty => "person"
    | .diesel => "delinquent person"
  [showIf x.determinationMade (.finding "Complete notice" (estimateComplete (essentialItems k) x)),
   showIf (x.determinationMade && !x.promptWritingToProperRecipient)
     (.duty ("Notify the " ++ recipient ++ " promptly in writing.")),
   showIf (x.determinationMade && !x.deficiencyService)
     (.duty "Serve as prescribed for a deficiency determination."),
   showIf (x.determinationMade && k == .diesel) (.reference "RTC §60311")] ++
   (omitted k x).map (fun item => showIf x.determinationMade (.duty ("Include the " ++ describeItem item ++ ".")))

def originalNotice : EstimateNotice := ⟨true,true,true,[.estimate,.tax,.penalty]⟩

def completedNotice (k : NoticeKind) : EstimateNotice :=
  { originalNotice with contents := originalNotice.contents ++ omitted k originalNotice }

def estimateRule (k : NoticeKind) := ReviewEvidence.rule (estimateNotice k) (completedNotice k)

theorem notices_need_different_contents (k : NoticeKind) :
    omitted k originalNotice = [if k == .diesel then .interest else .determination] ∧
    estimateComplete (essentialItems k) originalNotice = false ∧
    estimateComplete (essentialItems k) (completedNotice k) = true ∧
    estimateComplete (essentialItems k) {completedNotice k with deficiencyService := false} = false := by
  cases k <;> decide +kernel

end TaxLaw.ReviewProcedure
