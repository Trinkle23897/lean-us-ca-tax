import TaxLaw.OptionalReport
namespace TaxLaw.OptionalSales
open Lean
open TaxCode.Individual

structure Joint where
  taxpayer : Personal.Input
  sales : Record
  -- These are in addition to amounts already in the combined return.
  otherRetirementExcludedIncludingRollovers : Nat := 0
  rollovers : Nat := 0
  otherNontaxableIncome : Nat := 0
  nonjointSpouseEligible501 : Bool := false
  otherSeparateElection : Option Election := none
  deriving Repr,FromJson,ToJson

def familyFacts (x : Joint) (p : Personal.Prepared) (u : Personal.Federal) : Facts :=
  let recovered := (p.events.pension?.map (·.recoveredUS)).getD 0
  let other := p.events.excludedWages +
    Personal.extraCreditPay x.taxpayer (fun w => w.combat112+w.qualifiedWaiver) + x.otherNontaxableIncome
  let excluded : BeyondAGI := ⟨p.h.taxExemptInterest.toNat,
    (p.h.socialSecurity-u.line.taxableSocialSecurity).toNat,
    recovered+x.otherRetirementExcludedIncludingRollovers,x.rollovers,other⟩
  ⟨p.h.filing,u.line.agi,excluded,p.h.dependents.length,x.nonjointSpouseEligible501,x.otherSeparateElection⟩

def isCA : Place → Bool | .california _ => true | _ => false
def ordinaryLedger (l : SALT.Ledger) :=
  match l.election with | .income => true | _ => false
def supported (x : Joint) (l : SALT.Ledger) :=
  ordinaryLedger l && x.rollovers ≤ x.otherRetirementExcludedIncludingRollovers &&
    isCA x.sales.firstDayHere && x.sales.changes.all (isCA ∘ Move.place)

def submitted (x : Joint) (l : SALT.Ledger) (r : Sheet) : SALT.Ledger :=
  {l with election := elect x.sales r.tableDollars}

def mapped (x : Joint) (l : SALT.Ledger) (r : Sheet) : Personal.Input :=
  {x.taxpayer with localTaxes? := some (submitted x l r)}

theorem state_deduction (x : Joint) (l : SALT.Ledger) (r : Sheet) (h : Household)
    (items : California.ItemInputs) (agi : Int) :
    SALT.state .salesElection = .barred ∧
    (SALT.split (submitted x l r)).stateBeforeLimit = (SALT.split l).stateBeforeLimit ∧
    California.itemized {h with stateLocalTaxes := (SALT.split (submitted x l r)).federalBeforeCap}
      items agi = California.itemized h items agi := ⟨rfl,rfl,rfl⟩

def limit (filing : Filing) (l : SALT.Ledger) (us : Personal.Output) :=
  min (SALT.split l).federalBeforeCap
    (B.saltCap filing (us.federal.line.agi+us.events.excludedWages)).toNat

def agree (x : Joint) (p : Personal.Prepared) (l : SALT.Ledger)
    (f : Facts) (s : Sheet) (v : Personal.Output) :=
  familyFacts x p v.federal == f &&
  v.events.localTaxes? == some (SALT.split (submitted x l s)) &&
  (!v.federal.audit.itemizing || v.federal.audit.line2a == (limit f.status (submitted x l s) v : Int)) &&
  v.netTax == v.federal.line.netTax+v.california.netTax

structure Return where
  worksheetFacts : Facts
  worksheet : Sheet
  electedMethod : Election
  deductibleUSIfItemizing : Nat
  homeSalesCentsForBasisReview : Nat
  taxes : Personal.Output
  deriving Repr,ToJson

def addElection (x : Joint) (p : Personal.Prepared) (l : SALT.Ledger) (f : Facts)
    (s : Sheet) : Except String Return :=
  match Personal.calculate (mapped x l s) with
  | .error msg => .error msg
  | .ok v =>
    if agree x p l f s v then
      .ok ⟨f,s,x.sales.election,limit f.status (submitted x l s) v,homeTax x.sales v.federal.audit.itemizing,v⟩
    else .error "The final return changed table income or SALT. Check the MAGI exclusions and ledger."

def taxAndDeduction (x : Joint) (p : Personal.Prepared) (l : SALT.Ledger) : Except String Return :=
  let f := familyFacts x p (Personal.federal x.taxpayer p true)
  match worksheet ⟨f,x.sales⟩ with
  | .error msg => .error msg
  | .ok s => addElection x p l f s

def joint (x : Joint) : Except String Return :=
  match x.taxpayer.localTaxes?, Personal.prepare x.taxpayer with
  | none,_ => .error "Supply a complete resident personal tax ledger before making a sales election"
  | _,.error msg => .error msg
  | some l, .ok p =>
    if supported x l then taxAndDeduction x p l else
    .error "Use ordinary income-tax payments, covered rollovers, and one California itinerary all year"

theorem results (x : Joint) (r : Return) (ok : joint x = .ok r) :
    ∃ p l, x.taxpayer.localTaxes? = some l ∧ Personal.prepare x.taxpayer = .ok p ∧ supported x l ∧
      worksheet ⟨r.worksheetFacts,x.sales⟩ = .ok r.worksheet ∧
      Personal.calculate (mapped x l r.worksheet) = .ok r.taxes ∧
      agree x p l r.worksheetFacts r.worksheet r.taxes ∧
      r.deductibleUSIfItemizing = limit r.worksheetFacts.status (submitted x l r.worksheet) r.taxes ∧
      r.homeSalesCentsForBasisReview = homeTax x.sales r.taxes.federal.audit.itemizing := by
  unfold joint at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  unfold taxAndDeduction at ok; dsimp only at ok
  split at ok <;> try contradiction
  unfold addElection at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  cases ok
  exact ⟨_,_,by assumption,by assumption,by assumption,by assumption,by assumption,by assumption,rfl,rfl⟩
end TaxLaw.OptionalSales
