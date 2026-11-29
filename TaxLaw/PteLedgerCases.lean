import TaxLaw.PteConsent
namespace TaxLaw.PteLedgerCases
open Lean

inductive Task where
  | pteCalendar (facts : PteLedger.Audit)
  | pteForward (facts : PteLedger.Window)
  | pteOwner (facts : PteLedger.Facts)
  | pteHolder (facts : PteLedger.Claimant)
  | pteDenied (facts : PteLedger.Dispute)
  | ptePeriod (facts : PteLedger.Annual)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | pteCalendar (r : PteLedger.Assessment)
  | pteForward (r : PteLedger.Statement)
  | pteOwner (r : PteLedger.Combined)
  | pteHolder (r : PteLedger.Nominal)
  | pteDenied (r : PteLedger.Action)
  | ptePeriod (r : PteLedger.Summary)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .pteCalendar q => toJson q
    | .pteForward q => toJson q
    | .pteOwner q => toJson q
    | .pteHolder q => toJson q
    | .pteDenied q => toJson q
    | .ptePeriod q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .pteCalendar x => return .pteCalendar (← PteLedger.audit x)
  | .pteForward x => return .pteForward (← PteLedger.forward x)
  | .pteOwner x => return .pteOwner (← PteLedger.file x)
  | .pteHolder x => return .pteHolder (← PteLedger.investor x)
  | .pteDenied x => return .pteDenied (PteLedger.effect x)
  | .ptePeriod x => return .ptePeriod (← PteLedger.annual x)
end TaxLaw.PteLedgerCases
