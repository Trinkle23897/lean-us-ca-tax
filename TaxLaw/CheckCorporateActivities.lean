import TaxLaw.CheckCorporateFacts
import TaxLaw.ExhibitionLedger
import TaxLaw.CompanyInterval

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck
open California (Date)
open EnterpriseLaw (Nexus FactorOrder Events Petition OfficeFinding)

def factorGaps := "Complete §25120–25137 factors, allocations, and distinct lot IDs"
def runFactors (x : Nexus) : Outcome FactorOrder := finding factorGaps (EnterpriseLaw.business x)

def LawFactors (x : Nexus) : Outcome FactorOrder → Prop :=
  Finding factorGaps (EnterpriseLaw.NexusRule x)

theorem factor_amounts (x : Nexus) (y : Outcome FactorOrder) :
    runFactors x = y ↔ LawFactors x y :=
  found (EnterpriseLaw.economic_contact x) y

def agentSales : Nexus := ⟨false,false,false,true,
   [⟨1,.salesAgent,1,1,⟨75707001,400000000⟩,⟨0,0⟩,⟨0,0⟩⟩]⟩
def factorsRule : Rule := rule LawFactors runFactors factor_amounts agentSales

/-- The application, waiver, order and reporting dates are separate facts. -/
def orderGaps := "Office and group employee counts, effective date, fiscal year and FTB order"
def runOffice (x : Petition) : Outcome OfficeFinding := finding orderGaps (EnterpriseLaw.decision x)

def LawOffice (x : Petition) : Outcome OfficeFinding → Prop :=
  Finding orderGaps (EnterpriseLaw.Duties x)

theorem office_terms (x : Petition) (y : Outcome OfficeFinding) :
    runOffice x = y ↔ LawOffice x y :=
  found (EnterpriseLaw.agency_findings x) y

def procurement : Petition :=
  ⟨⟨true,false,false,⟨100,12,true⟩,[⟨0,88,true⟩],112⟩,
    true,some ⟨⟨2021,2,1⟩,false,true,true,true⟩,⟨2025,12,31⟩,⟨2025,12,31⟩⟩
def officeRule : Rule := rule LawOffice runOffice office_terms procurement

def runPortfolio (x : Franchise.Passive) := exception (EnterpriseLaw.passive x)

def LawPortfolio (x : Franchise.Passive) := Exception (EnterpriseLaw.PassiveOnly x)

theorem portfolio_status (x : Franchise.Passive) (y : Outcome Bool) :
    runPortfolio x = y ↔ LawPortfolio x y :=
  exceptions ((EnterpriseLaw.just_holding x _).mp rfl) y

def portfolioRule : Rule := rule LawPortfolio runPortfolio portfolio_status ⟨true,false,true⟩

/-- A calendar, fiscal, or short period chargeable for the 2025 tax year.
    Exhaustiveness and the assignment of income to this period are inputs. -/
structure Dates where
  first : Date
  last : Date
  deriving Repr, DecidableEq, ToJson, FromJson

def calendar : Dates := ⟨⟨2025,1,1⟩,⟨2025,12,31⟩⟩

def Dates.contains (p : Dates) (d : Date) :=
  d.valid && p.first.stamp ≤ d.stamp && d.stamp ≤ p.last.stamp

def Dates.ordered (p : Dates) :=
  p.first.valid && p.last.valid && p.first.stamp ≤ p.last.stamp

structure Exhibition where
  period : Dates
  visits : Events
  deriving Repr, ToJson, FromJson

def showGaps := "Taxable period, show dates or parts of days and §25105 controlled-group receipts"
def showLedger (x : Exhibition) :=
  let e := x.visits
  x.period.ordered && e.daysAndGroup25105Complete &&
    e.daysOrPortions.all x.period.contains && !e.groupIncludingSelf.isEmpty &&
    decide (e.groupIncludingSelf.map EnterpriseLaw.GroupMember.key).Nodup

def LedgerShow (x : Exhibition) : Prop :=
  x.period.ordered ∧ x.visits.daysAndGroup25105Complete ∧
    (∀ d ∈ x.visits.daysOrPortions, d.valid ∧ x.period.first.stamp ≤ d.stamp ∧ d.stamp ≤ x.period.last.stamp) ∧
    x.visits.groupIncludingSelf ≠ [] ∧ (x.visits.groupIncludingSelf.map EnterpriseLaw.GroupMember.key).Nodup

def runShow (x : Exhibition) : Outcome Bool :=
  let e := x.visits
  requireFacts (showLedger x) showGaps
    (exception (!e.daysOrPortions.isEmpty && Franchise.showEligible e.incorporatedHere (EnterpriseLaw.convention e)))

def LawShow (x : Exhibition) (y : Outcome Bool) :=
  Supported (LedgerShow x) showGaps (Exception (x.visits.daysOrPortions ≠ [] ∧ EnterpriseLaw.TradeDays x.visits) y) y

theorem shows (x : Exhibition) (y : Outcome Bool) :
    runShow x = y ↔ LawShow x y := by
  have ok : showLedger x ↔ LedgerShow x := by
    simp [showLedger, LedgerShow, Dates.contains, and_assoc]
  have actual : Franchise.showEligible x.visits.incorporatedHere (EnterpriseLaw.convention x.visits)
      ↔ EnterpriseLaw.TradeDays x.visits := CorpContact.sole_convention ..
  apply supported ok
  apply exceptions
  simp [actual]

def groupShows (extraCents : Nat) : Exhibition :=
  ⟨⟨⟨2025,10,1⟩,⟨2026,9,30⟩⟩,⟨false,true,
    [⟨2025,12,31⟩,⟨2026,1,1⟩,⟨2026,1,1⟩], [⟨1,500000⟩,⟨2,500000+extraCents⟩],true⟩⟩

def showRule : Rule := rule LawShow runShow shows (groupShows 0)

theorem trade_show_at_fiscal_boundary :
    runShow (groupShows 0) = .special true ∧
    runShow (groupShows 1) = .ordinary false := by decide +kernel

theorem confirmed_no_exhibit :
    runShow ⟨(groupShows 0).period,⟨true,false,[],[⟨1,0⟩],true⟩⟩ = .ordinary false := by decide +kernel

def receivePapers (x : EnterpriseLaw.Delivered) :=
  finding "Receipt, filing and certificate dates" (EnterpriseLaw.notice x)

def LawPapers (x : EnterpriseLaw.Delivered) :=
  Finding "Receipt, filing and certificate dates" (EnterpriseLaw.ProperReply x)

theorem secretary_obligations (x : EnterpriseLaw.Delivered) (y : Outcome EnterpriseLaw.OfficialReply) :
    receivePapers x = y ↔ LawPapers x y :=
  found (EnterpriseLaw.secretary_duties x) y

def withdrawalDate : Rule :=
  rule LawPapers receivePapers secretary_obligations ⟨.foreignWithdrawal,⟨2025,12,15⟩,some ⟨2025,12,29⟩⟩

end TaxLaw.CheckCorporate
