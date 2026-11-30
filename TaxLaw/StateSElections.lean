import TaxLaw.FormerBuiltInDates
import TaxLaw.CompanyBusinessTests

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open SubSLaw

structure SBranchAndOwners where
  branch : Branch
  exempt : CharityHolder
  trust : MultipleTrust
  deriving Repr, ToJson, FromJson

def sChildren (p : SBranchAndOwners) : List Finding :=
  let x := p.branch
  let q := inParent true x
  let owned := q.any (·.statusFollowsFederal)
  let linked := q.any (·.itemsLiabilitiesAttributed)
  [instructionIf owned "State QSub treatment." ++ reviewIf q.isNone "Verify the ownership and election period.",
   instructionIf owned "Bind Parts 10, 10.2 and 11.",
   instructionIf owned "Disregard the subsidiary except for the annual charge.",
   optionalAmount (q.map (·.parentAnnual)),
   instructionIf (owned && contact x) "First incorporation, qualification or business through the later of dissolution or withdrawal and actual cessation.",
   instructionIf linked "Attribute under Parts 10, 10.2 and 11.",
   instructionIf linked "Replace references to §1361(b)(3)(A)(ii) with state attribution.",
   instructionIf (linked && q.any (·.activitiesUnder23101)) "Parent takes activities, assets, liabilities including the charge, income, deductions and credits.",
   instructionIf owned "Wholly owned domestic eligible subsidiary of an S parent.",
   instructionIf x.validUSQSubElection "Federal QSub election in force.",
   instructionIf x.validUSQSubElection "Same election binds California.",
   instructionIf (!x.validUSQSubElection) "State-only QSub election barred.",
   instructionIf (organization true p.exempt) "Eligible holder under §§17631 and 23701.",
   instructionIf p.trust.exemptPart10Or11 "The state exemption bars ESBT status.",
   instructionIf (esbtEligible true p.trust) "Eligible electing small business trust.",
   instructionIf (trustee true p.trust) "Continue the federal trustee election until FTB consents to revocation.",
   instructionIf (!p.trust.trusteeUSElectionStart.any (· ≤ p.trust.yearStart)) "State-only trust election barred."]

def oneSubLastDay (day : Nat) : SBranchAndOwners :=
  ⟨oldBranch day, ⟨false,true,true,false,true,true⟩, contingent true⟩

theorem one_active_day_keeps_sub_charge :
    ((inParent true (oldBranch 20250101)).map (·.parentAnnual),
     (inParent true (oldBranch 20241231)).map (·.parentAnnual)) = (some 800, some 0) := by
  decide +kernel

structure SStatusInState where
  group : SubSLaw.Group
  relief : SubSLaw.Cure
  shortCPeriod : Bool
  passiveThreeYears : Bool
  passiveExitFederal : Bool
  deriving Repr, ToJson, FromJson

def sInGroup (p : SStatusInState) : List Finding :=
  let r := cure true p.relief
  let g := p.group
  let filing := { g with
    validFederalElection := (g.validFederalElection || r.1 || r.2.1) && !p.passiveExitFederal,
    inadvertenceCureHere := g.inadvertenceCureHere || r.2.1 }
  let a := ftb filing
  [instructionIf a.1 "Treat as S in this year.",
   instructionIf a.1 "State shareholder and filing provisions follow.",
   instructionIf (a.1 && !a.2.1) "Exclude from the combined report.",
   instructionIf a.2.1 "FTB may use combined apportionment to correct income or evasion if comparable uncontrolled pricing is impractical.",
   instructionIf a.2.1 "Each S member retains its S status.",
   instructionIf (!a.1 && (g.lostSmallStatusOn.any (· ≤ g.asOf) || p.passiveExitFederal)) "Corresponding state termination.",
   countIf a.2.2.isSome (a.2.2.getD 0) ++ instructionIf a.2.2.isSome "Report federal revocation by this federal deadline.",
   instructionIf p.shortCPeriod "Use Chapter 13 for the short C year.",
   instructionIf (p.passiveThreeYears && !p.passiveExitFederal) "Federal termination is required to end S for passive receipts.",
   instructionIf (r.1 && after97 true p.relief) "Accept eligible late election.",
   instructionIf (r.1 && specialLate true p.relief) "Treat as S beginning with intended Form 2553 year until termination." ++
     instructionIf r.2.2 "Supply FTB the federal acceptance notice on request.",
   instructionIf r.2.1 "Apply inadvertent-election or termination relief."]

def groupOnDate (day : Nat) : SStatusInState :=
  ⟨SubSLaw.determination day, reliefFor .lateOrMissing, true, false, false⟩

def stateDeemedPurchase (x : CrossRules) : List Finding :=
  let a := cTreatment true x
  [instructionIf (a.mustUseSame338Election == some true) "The S company or owners' federal §338 election binds the state.",
   instructionIf (a.mustUseSame338Election == some false) "State-only election barred.",
   amountIf (!applies1371d true x) a.remainsLiableUnder1371d,
   instructionIf (linked338 true x) "State link operative for this transaction and year.",
   instructionIf (!applies1371d true x) "Credit recapture rule §1371(d) omitted since 1997.",
   instructionIf (x.yearBegin ≥ 20250101) "Omit §1371(f) on cash distributed after the transition period."]

def stateWindowEvent (q : Window) : List Finding :=
  let a := windows true q
  let e := (events q).determination
  let entry := fun d =>
    instructionIf (a.isSome && e == d) "A state determination under §1377(b)(2)." ++
    instructionIf (a.isSome && e == d && SmallFirm.specialWindow true (events q)) "Inside the 120-day period."
  [reviewIf a.isNone "Verify civil-day indices." ++
     instructionIf (a.any (·.1)) "Eligible window for post-termination losses." ++
     optionalAmount (a.map (·.2.1)) ++ optionalAmount (a.map (·.2.2.1)),
   entry .finalBoard, entry .closingAgreement, entry .finalFTBDisposition]
end TaxLaw.CorporateEarningsLaw
