import TaxLaw.RightsOnElection
import TaxLaw.FranchiseRightsAdministration
namespace TaxLaw.StateProcedureLaw
open CodeConstructionLaw Lean
open California (Date)

def entityLawConfirmed (n : Bool) (q : PteLedger.Annual) :=
  q.laterPart == n && q.period.first.valid && q.federalVersionAndChangesChecked &&
  q.actualRepeal164.all Date.valid && PteLedger.operative q
def memberClassKnown (n : Bool) (q : PteLedger.Annual) :=
  entityLawConfirmed n q && q.taxClassAndMembersConfirmed && !q.facts.members.isEmpty
-- Dollar rounding and personal-credit limits use the same PTE ledger as §§17052.10–.11.
-- A member's unresolved credit or a long owner list does not bar a legal election.
def businessElection (later : Bool) (q : PteLedger.Annual) : Option StateOwner.Computation :=
  match MembersLaw.electPeriod later q with
  | some a => some a.result
  | none =>
    if memberClassKnown later q && PteLedger.periodOK q && q.timelyAmountsAndFTBProcedureChecked
    then some (PteLedger.annually q).result else none
theorem same_entity_and_member_ledger (n : Bool) (q : PteLedger.Annual) (v : PteLedger.Summary)
    (h : MembersLaw.electPeriod n q = some v) :
    businessElection n q = some v.result ∧
    v.result.originalDueBalance + q.facts.firstPaidByApplicableJuneDeadline =
      v.result.additionalTax + v.result.excessOrUnapplied := by
  exact ⟨by simp [businessElection,h],((MembersLaw.by_period ..).mp h).2.2.2.2.2.2.2⟩
def entityReview (n known : Bool) (q : PteLedger.Annual) : List (Norm Effect) :=
  [clause (q.laterPart == n && !known && (!q.federalVersionAndChangesChecked ||
    !q.period.first.valid || !q.actualRepeal164.all Date.valid || PteLedger.operative q)) False
     (.review "Verify the entity year, federal SALT provision, filing and owner information.")]
def pteClassRows (src : String) (q : PteLedger.Annual) : Plan Effect :=
  let later := src == "19912"
  let active := memberClassKnown later q
  let e := q.facts
  let core := [
    directRow (active && MembersLaw.classOfEntity e) "Qualified entity for this part." ++ entityReview later active q,
    directRow (active && PteLedger.legalForm e) "Entity taxed as a partnership or S corporation.",
    directRow (active && PteLedger.investorTypes e) "Owners all within sections 23038 or 17004. Test credit eligibility separately.",
    directRow (active && (e.publiclyTraded || e.permittedOrRequiredCombinedGroup)) "Entity excluded.",
    directRow (active && e.publiclyTraded) "Publicly traded partnership under IRC 7704 as of January 1, 2021, as modified by section 17008.5.",
    directRow (active && e.permittedOrRequiredCombinedGroup) "Permitted or required member of a combined group under 18 CCR 25106.5(b)(3)."]
  ⟨src,core ++ if later then [] else [directRow (entityLawConfirmed false q) "Apply the amendments for taxable years beginning in 2021 through 2025."]⟩
def pteElectionRows (src : String) (q : PteLedger.Annual) : Plan Effect :=
  let later := src == "19910"
  let tax := businessElection later q
  let bound := tax.any (·.bindingElection)
  let assessment := (tax.map (·.additionalTax)).getD 0
  let can := tax.any (fun r => PassThrough.entityEligible q.facts && (later || r.unpaidFirstCents == 0))
  let core := [
    directRow can "A qualified California business with a required return under section 18633, 18633.5 or 18601(a) may elect annually." ++
      entityReview later tax.isSome q ++ [clause can False (.rate 930 1),clause bound False (.cents (100*assessment))],
    directRow can "Qualified net income from consenting eligible owners' California shares and included section 707(c) guaranteed payments." ++
      [clause can False (.cents (100*StateOwner.netAmount q.facts)),
       clause (bound && (MembersLaw.electPeriod later q).isNone) False (.review "Verify member credit amounts and allocation separately.")],
    directRow bound "Combined total including other Part 10 and Part 11 taxes or fees." ++
      [clause bound False (.cents (100*(q.otherTaxAndFees+assessment)))],
    directRow bound "Assess and collect under Part 10.2.",
    directRow (tax.isSome && !q.contextRequiresDifferentDefinitions) "Use definitions in this part and Parts 10, 10.2 and 11.",
    directRow (can && q.facts.members.any (fun m => !m.consent)) "Omit the nonconsenting member's amounts. Other owners may still participate.",
    directRow bound "Bind every partner, shareholder or member for this taxable year.",
    directRow bound "Election on the original timely return in the FTB-prescribed manner is irrevocable." ++
      directRow (can && !q.facts.timelyOriginalElection) "No effective election on a timely original return."]
  ⟨src,core ++ if later then [] else [directRow (entityLawConfirmed false q) "Apply the 2022 amendments to taxable years beginning in 2021 through 2025."]⟩
def pteEntityCase (later : Bool) :=
  if later then MembersLaw.reductionExample else MembersLaw.yearWith false 2025
theorem later_status_keeps_entity_tax :
    let q := pteEntityCase true
    let former := {pteEntityCase false with facts := q.facts}
    (businessElection false former).map (·.bindingElection) = some false ∧
    (businessElection true q).map (·.additionalTax) = some 27900 ∧
    (businessElection true q).map (·.originalDueBalance) = some 17900 ∧
    !MembersLaw.classOfEntity {q.facts with permittedOrRequiredCombinedGroup := true} := by decide +kernel
theorem credit_review_without_entity_veto :
    let q := pteEntityCase true
    let low := {q with facts := {q.facts with members := [⟨.individual,true,100,0⟩]}}
    (MembersLaw.electPeriod true low).isNone ∧ (businessElection true low).map (·.bindingElection) = some true := by decide +kernel

def pteTerminationRows (src : String) (x : MembersLaw.Events) : Plan Effect :=
  let later := src == "19916"
  let terms := MembersLaw.eventDates later x
  let expected := PteLedger.baseRepeal later
  let actual := (terms.map (·.2.1)).getD expected
  let triggered := terms.isSome && x.repealed164.any (fun d => d.stamp < expected.stamp)
  let affirmative := terms.any (·.1)
  let renewal := directRow x.extended164 "Extension of IRC 164(b)(6) activates the new part." ++
    directRow (!x.extended164) "The federal extension condition is unmet."
  ⟨src,(if later then [renewal] else []) ++ [
    directRow affirmative "Taxable year is within the operative election window." ++
     [clause terms.isNone False (.review "Verify the federal repeal date."),
      clause (terms.isSome && !triggered) False (.deadline expected)],
    directRow triggered "Stop elections for years beginning on or after the following January 1. Repeal the part on December 1 that year." ++
     [clause triggered False (.deadline ⟨actual.year,1,1⟩),clause triggered False (.deadline actual)]]⟩
theorem salt_extension_and_repeal :
    (MembersLaw.eventDates true ⟨2027,false,none⟩).map (·.1) = some false ∧
    (MembersLaw.eventDates true ⟨2027,true,some ⟨2027,10,1⟩⟩).map (·.1) = some true ∧
    (MembersLaw.eventDates true ⟨2028,true,some ⟨2027,10,1⟩⟩).map (·.1) = some false := by decide +kernel
end TaxLaw.StateProcedureLaw
