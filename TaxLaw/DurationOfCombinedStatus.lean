import TaxLaw.EdgeContracts
import TaxLaw.ProductionInForeignGroup

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
open CompanyGroupLaw
open Multistate (EdgeState)

def originalEdgeTerm (p : OldContract) : List Finding :=
  let r := rolloverContract p
  let active := r.isSome
  let timely := p.terms.noticeDaysBeforeCurrentRenewal.any (· ≥ 90)
  [countIf active 84 ++ instructionIf active "FTB contract by original return for each electing business. Later members and notified taxpayers may be bound.",
   instructionIf (p.terms.startYear < 1988) "No election.",
   instructionIf (r.any (·.mayEndEarly)) "May terminate before month 84.",
   instructionIf (active && p.terms.largerNonelectingAcquirerMeasuredByEquity) "Acquirer larger by equity.",
   instructionIf (active && p.terms.permission) "Board permission.",
   instructionIf (r.any (·.requireConditionsCanIncludeChangeYearIncome)) "Impose necessary conditions, including income restoration in the change year.",
   countIf active ((r.map (·.afterAnniversaryMonths)).getD 0),
   instructionIf (active && timely) "Existing term continues without another 12-month extension.",
   countIf (active && p.stillRequiredFirst2003Year) p.initialMonth ++
     instructionIf (active && p.stillRequiredFirst2003Year) "Deemed §25113 election keeps original month."]

def transitionAt1994 (s : Multistate.LegacyTransition) : List Finding :=
  let r := endOldContract s
  let mixed := s.groupMixedTaxYears && !s.applying25115
  [countIf (r.isSome && !mixed) (r.getD 0) ++
     instructionIf r.isSome "First day free of the prior contract. Consideration ends from 1994.",
   countIf (r.isSome && mixed) (r.getD 0) ++
     instructionIf (r.isSome && mixed) "Wait for completion of all spanning years except for §25115."]

inductive CombinedStatusEvent where
  | start (facts : ElectAgain)
  | taxable (firstMonth : Nat) (joins : JoinEdge)
  | leave (firstMonth : Nat)
  | acquire (change : Attachment)
  | omitted (determination : AuditGroups)
  | exit (terms : ExitEdge)
  | legacy (contract : OldContract)
  deriving Repr, ToJson, FromJson

def combinedStatusAfter : CombinedStatusEvent → Option EdgeState
  | .start q => requestStart q
  | .taxable m t => if deemedWithGroup t then some (.current m) else none
  | .leave m => some (.current m)
  | .acquire a => some (newComponents a)
  | .omitted d => (auditProvesGroup d).map fun t => if t.1 then .current t.2 else .noElection
  | .exit c => (endTradeElection c).map Prod.snd
  | .legacy h => (rolloverContract h).bind (·.converted)

def combinedStatusRows (e : CombinedStatusEvent) : List Finding :=
  let z := combinedStatusAfter e
  let isActive := fun (r : EdgeState) => match r with | .current _ => true | _ => false
  let isVoluntary := fun (r : EdgeState) => match r with | .voluntaryEnd _ => true | _ => false
  let continues := z.any isActive
  let ended := z.any isVoluntary
  let month := match z with | some (.current n) | some (.voluntaryEnd n) => n | _ => 0
  let notice := fun (yes : Bool) => instructionIf (yes && z.isSome)
    (if continues then s!"Elected from month {month}."
     else if ended then s!"Voluntarily ended. First month off {month}." else "No election.")
  let start := match e with | .start q => some q | _ => none
  let openYear := start.isSome && z.isSome
  let members := ((start.map (·.members)).getD []).filter (·.taxpayer.subjectAtElection)
  let returns := members.filterMap (fun m => m.taxpayer.ownReturn <|> m.taxpayer.includedGroupReturn)
  let deemed := members.filter fun m =>
    !m.taxpayer.ownReturn.any Multistate.madeElection &&
      ((contestant m).itemsOnElectingParentTimelyOriginal || m.taxpayer.itemsOnElectingTimelyOriginalWithBindingSignature)
  let becameTaxable := match e with | .taxable _ j => some j | _ => none
  let leaves := match e with | .leave _ => true | _ => false
  let acquired := match e with | .acquire x => some x | _ => none
  let b := acquired.getD ⟨[],[],.noElection,.noElection⟩
  let currentLeft := isActive b.left
  let currentRight := isActive b.right
  let endedLeft := isVoluntary b.left
  let endedRight := isVoluntary b.right
  let audit := match e with | .omitted x => some x | _ => none
  let a := audit.getD ⟨[],[],0,0,false⟩
  let found := audit.bind auditProvesGroup
  let date := ((found.map Prod.snd).getD 0)
  let close := match e with | .exit x => some x | _ => none
  let c := close.getD ⟨0,0,false,false,false,false,false⟩
  let early := c.targetFirstOffMonth < c.electedMonth+84
  [notice start.isSome ++ reviewIf (start.isSome && z.isNone) "Validate period and ownership.",
   countIf start.isSome (returns.filter (·.consistentComputation)).length,
   countIf start.isSome (returns.filter Multistate.madeElection).length,
   instructionIf (openYear && electingGroup members == some true) "All taxable members elected.",
   instructionIf (openYear && members.any (fun m => m.taxpayer.ownReturn.isNone && m.taxpayer.includedGroupReturn.any Multistate.madeElection)) "Group return binds included taxpayers subject to separate return rules.",
   countIf openYear deemed.length,
   countIf openYear (deemed.filter (fun m => (contestant m).itemsOnElectingParentTimelyOriginal)).length,
   countIf openYear (deemed.filter (fun m => m.taxpayer.itemsOnElectingTimelyOriginalWithBindingSignature)).length,
   countIf openYear (members.filter (fun m => 2*m.parentVotes.here > m.parentVotes.total)).length,
   notice (becameTaxable.any fun t => deemedWithGroup t && t.reportingMember),
   notice (becameTaxable.any fun t => deemedWithGroup t && t.laterYear ≥ 2021 && t.foreignUnitarySolely23101b),
   instructionIf openYear "Distinct apportioning trades may elect separately.",
   notice true,
   notice leaves ++ instructionIf leaves "Departing and remaining taxpayers retain the election.",
   notice (acquired.isSome && currentLeft != currentRight),
   notice (acquired.isSome && currentLeft && currentRight),
   notice (acquired.isSome && endedLeft != endedRight),
   notice (acquired.isSome && endedLeft && endedRight),
   countIf (found.any Prod.fst) date,
   countIf (found.any (!·.1)) date,
   amountIf audit.isSome (totalAssets true a.elected) ++ amountIf audit.isSome (totalAssets true a.omitted),
   instructionIf (audit.isSome && !a.determinationStands) "Withdrawn audit does not impose deemed election.",
   instructionIf (audit.isSome || acquired.isSome) "Use statutory group and business asset tests.",
   amountIf acquired.isSome (totalAssets false b.assetsA) ++ amountIf acquired.isSome (totalAssets false b.assetsB),
   instructionIf acquired.isSome "Identify affiliates on a combined basis absent the election.",
   instructionIf acquired.isSome "Recognize the change in group membership.",
   instructionIf acquired.isSome "Count only constituent assets entering the new unitary group.",
   instructionIf acquired.isSome "Aggregate all steps of one acquisition.",
   notice acquired.isSome ++ instructionIf acquired.isSome "Treat merger or consolidation like survivor's stock purchase.",
   notice (close.isSome && !early && c.timelyOriginalTerminationsByAll),
   notice (close.isSome && early && c.allRequestedAtTimeAndInManner),
   instructionIf (close.isSome && early && c.allRequestedAtTimeAndInManner && c.boardGoodCauseGrant) "Good cause accepted under Treas. Reg. 1.1502-75(c).",
   instructionIf (close.isSome && consentRequired c) "Consent mandatory. Effective in the state-contract year." ++ notice (close.isSome && consentRequired c),
   instructionIf (start.any fun t => isVoluntary t.former && !Multistate.mayStart t.former t.month t.boardGoodCauseWaiver false) "Voluntary election remains barred during 84 months unless waived." ++ notice ended,
   notice continues,
   instructionIf true "Apply these group definitions.",
   instructionIf true "Membership is determined by inclusion of income and apportionment factors.",
   instructionIf openYear "A group return is a single filing by electing taxpayer members.",
   instructionIf openYear "Determine the self-assessed group from the filed reports.",
   instructionIf true "FTB may regulate implementation.",
   notice (match e with | .legacy _ => continues | _ => false)]

def parentReturn (vote : Nat) : CombinedStatusEvent :=
  .start ⟨2025,301,.noElection,parentElection vote,false⟩

def bankSeparation (off : Nat) : CombinedStatusEvent :=
  .exit ⟨301,301+off,true,false,false,false,false⟩

theorem strict_parent_and_full_wait :
    combinedStatusAfter (parentReturn 5000) = some .noElection ∧
    combinedStatusAfter (parentReturn 5001) = some (.current 301) ∧
    combinedStatusAfter (bankSeparation 83) = some (.current 301) ∧
    combinedStatusAfter (bankSeparation 84) = some (.voluntaryEnd 385) := by decide +kernel
end TaxLaw.CorporateEarningsLaw
