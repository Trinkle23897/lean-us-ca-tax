import TaxLaw.DepositedSecurity
namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

-- §§30211, 60361, 60361.5 and 7726 borrow the short finality and
-- petition rules. The special stamp provisions instead use §§30174–75.
def shortRuleApplies (src basis : String) (p : ReviewPetition) :=
  if src == "30174" || src == "30175" then basis == "30201" && p.originalSection == "30173"
  else p.originalSection != "30173" && shortenedReview basis p.originalSection
def shortSaleRule : String → Option String
  | "6538" => some "6701" | "38433" => some "38501" | "8828" => some "8951"
  | "30175" => some "30243" | "60332" | "7700" => none | other => some other
structure UrgentContest where
  petition : ReviewPetition
  deposit : DepositDisposal
  wasteGenerationOrHandlingNotice : Bool
  deriving Repr, ToJson, FromJson
def urgentSaleRows (src basis : String) (q : UrgentContest) :=
  let p := q.petition
  let actor := expeditedOffice p.originalSection
  let held := p.security.any (fun s => s.heldBy == actor && s.deliveredCents > 0 &&
     s.depositedOn.any (fun day => day.valid && day.stamp ≤ q.deposit.saleDate.stamp))
  let scope := shortRuleApplies src basis p && hasStanding basis p && held
  let notice := if basis == "43201" && q.wasteGenerationOrHandlingNotice then "43201.01"
                else reviewNoticeSection basis p.originalSection
  match shortSaleRule src with
  | none => []
  | some rule =>
      [clause (scope && rule != src) False (Effect.instruction ("Apply the manner of sale prescribed by §" ++ rule ++ ".")),
       clause (scope && src == "50120.2") False (.instruction "Serve notice as prescribed in §50113(d)."),
       clause (scope && src == "32312" && q.deposit.sold) False (.instruction "Surplus is measured against the amount due under this division.")] ++
      authorizationToSell rule actor scope q.deposit ++ disposalConsequences rule notice actor scope q.deposit
def shortPetitionRows (src basis article : String) (q : UrgentContest) : Plan Effect :=
  let p := q.petition
  let eligible := shortRuleApplies src basis p && hasStanding basis p
  let office := agencyName (expeditedOffice p.originalSection)
  let last := petitionLimit basis p
  let accepted := timelyProperPetition basis p
  let trigger := if depositOnFiling basis then "at filing" else "within ten days after service"
  ⟨src,[[clause eligible False (.instruction ("Petition the " ++ office ++ " for redetermination under " ++ article ++ " within ten days after service.")),
      clause (eligible && last.isSome) False (.deadline (last.getD p.served.day)),
      clause eligible False (.instruction ("Deposit the security deemed necessary by the " ++ office ++ " " ++ trigger ++ ".")),
      clause (eligible && accepted) False (.instruction "Proper petition and required security within the statutory period."),
      clause (eligible && p.filed.isSome && !accepted) False
        (.review "Verify service, filing office, time, grounds, required security and any special jurisdiction."),
      clause (eligible && accepted && jeopardySection basis == some p.originalSection) False
        (.instruction "Under Rule 35026(b), stay collection of these assessed amounts pending resolution of the secured petition. Any proposed sale is subject to the stay.")] ++
      urgentSaleRows src basis q]⟩
def shortExample (basis origin : String) : ReviewPetition :=
  let p := reviewExample basis
  let office := expeditedOffice origin
  let day : Date := ⟨2025,4,25⟩
  {p with
    originalSection := origin
    served := {p.served with issuer := originalOffice basis origin}
    filed := some day
    security := some ⟨office,50000,50000,true,office,some day,true⟩}
def urgentExample (basis : String) :=
  shortExample basis ((jeopardySection basis).getD "")
def contestExample (basis origin : String) : UrgentContest :=
  let p := shortExample basis origin
  let sale := {bondDisposalExample with
    holder := expeditedOffice origin
    asset := .insuredBankOrSavingsDeposit
    notice := some {p.served with issuer := expeditedOffice origin,day := ⟨2025,8,25⟩}
    saleMethod := .publicAuction
    saleDate := ⟨2025,9,25⟩
    sold := false}
  ⟨p,sale,false⟩

theorem deposit_on_filing_or_within_ten :
    let a := {urgentExample "30201" with filed := some ⟨2025,4,24⟩}
    let b := {urgentExample "32271" with filed := some ⟨2025,4,24⟩}
    petitionWithinTime "30201" a ∧ !timelyProperPetition "30201" a ∧
    timelyProperPetition "32271" b ∧
    !timelyProperPetition "32271" {b with security := b.security.map (fun s => {s with deliveredCents := 49999})} ∧
    !timelyProperPetition "32271" {b with filed := some ⟨2025,4,26⟩} ∧
    shortSaleRule "7700" = none ∧ shortSaleRule "6538" = some "6701" := by decide +kernel
theorem borrowed_short_windows :
    shortRuleApplies "30242" "30201" (shortExample "30201" "30211") ∧
    !shortRuleApplies "30242" "30201" (shortExample "30201" "30173") ∧
    shortRuleApplies "30175" "30201" (shortExample "30201" "30173") ∧
    shortRuleApplies "60332" "60310" (shortExample "60310" "60361.5") ∧
    expeditedOffice "30173" = .board ∧ expeditedOffice "30211" = .department := by decide +kernel
end TaxLaw.StateProcedureLaw
