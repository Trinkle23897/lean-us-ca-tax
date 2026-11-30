import TaxLaw.HarrisKatzSalesHearings
import TaxLaw.ReimbursementInCivilCourt

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)
structure BoardCommunication where
  onDay : Date
  individualIRSPractitioner : Bool
  regulated330At2000 : Bool
  stateMatter : Bool
  relatedFederalAdvice : Bool
  federalAdviceWithinAuthority : Bool
  attorneyPrivilegeIfAttorney : Bool
  noncriminalTaxMatter : Bool
  beforeBoard : Bool
  agencyProfessionalDiscipline : Bool
  written : Bool
  corporateDirectorShareholderOfficerEmployeeAgentOrRepresentative : Bool
  promotesCorporationParticipation : Bool
  entityOrPlan : Bool
  significantFederalIncomeTaxAvoidanceOrEvasion : Bool
  deriving Repr, ToJson, FromJson
def boardShelter (q : BoardCommunication) :=
  q.entityOrPlan && q.significantFederalIncomeTaxAvoidanceOrEvasion
def boardPromotion (q : BoardCommunication) :=
  q.written && q.corporateDirectorShareholderOfficerEmployeeAgentOrRepresentative &&
    q.promotesCorporationParticipation && boardShelter q
def boardAdviser (q : BoardCommunication) := q.individualIRSPractitioner && q.regulated330At2000
def boardAdvice (q : BoardCommunication) := q.stateMatter || (q.relatedFederalAdvice && q.federalAdviceWithinAuthority)
def boardProtection (q : BoardCommunication) :=
  q.onDay.valid && q.onDay.stamp ≥ 20091011 && boardAdviser q && boardAdvice q &&
    q.attorneyPrivilegeIfAttorney && !boardPromotion q
def mayAssertBeforeBoard (q : BoardCommunication) :=
  boardProtection q && q.noncriminalTaxMatter && q.beforeBoard && !q.agencyProfessionalDiscipline
def boardCommunicationRows (src : String) (q : BoardCommunication) : Plan Effect :=
  ⟨src,[directRow (boardProtection q) "Confidentiality duty matching attorney-client protection.",
    directRow (mayAssertBeforeBoard q) "Privilege assertable before the State Board of Equalization.",
    directRow true "Apply practitioner, advice and shelter definitions.",
    directRow (boardAdviser q) "Federally authorized practitioner.",
    directRow (boardAdvice q) "Covered state or related federal tax advice.",
    directRow (boardShelter q) "Shelter under the federal income tax test.",
    directRow (boardPromotion q || q.agencyProfessionalDiscipline) "Privilege unavailable.",
    directRow (q.onDay.valid && q.onDay.stamp ≥ 20091011) "Communication within operative period."]⟩

structure RetailInjury where
  boardOfficerOrEmployee : Bool
  recklesslyDisregardedPublishedProcedure : Bool
  taxpayerAggrievedByActionOrOmission : Bool
  proceedingBrought : Bool
  courtFoundStateLiable : Bool
  actualDirectLoss : Nat
  reductionForTaxpayerNegligenceOrOmission : Nat
  costsOfThisAction : List CivilInvoice
  frivolousPositionFound : Bool
  penaltyOrdered : Option Nat
  deriving Repr, ToJson, FromJson
def retailInjuryStanding (x : RetailInjury) :=
  x.boardOfficerOrEmployee && x.recklesslyDisregardedPublishedProcedure && x.taxpayerAggrievedByActionOrOmission
-- §7099 imports the definition at §7156(c)(1). Apply it to expenses of this action.
def injuryCosts (x : RetailInjury) : Option Nat := do
  let values ← x.costsOfThisAction.mapM fun f =>
    civilCostCeiling false {f with stateAllocable := true, prolongedUnreasonably := false}
  return values.sum
def retailInjuryRows (src : String) (x : RetailInjury) : Plan Effect :=
  let standing := retailInjuryStanding x
  let liable := standing && x.proceedingBrought && x.courtFoundStateLiable
  let costs := injuryCosts x
  let valid := costs.isSome && x.reductionForTaxpayerNegligenceOrOmission ≤ x.actualDirectLoss
  let net := x.actualDirectLoss - x.reductionForTaxpayerNegligenceOrOmission
  let penalty := x.proceedingBrought && x.frivolousPositionFound
  let ordered := penalty && x.penaltyOrdered.any (· ≤ 1000000)
  ⟨src,[directRow standing "May sue California for damages in superior court.",
    [clause (liable && valid) False (.cents (net+costs.getD 0)),
     clause (liable && !valid) False (.review "Check invoices and contributing negligence.")],
    [clause liable False (.cents x.actualDirectLoss)],
    [clause (liable && costs.isSome) False (.cents (costs.getD 0))],
    directRow liable "Court considers taxpayer negligence and omissions contributing to damages." ++
      [clause (liable && valid) False (.cents net)],
    directRow penalty "Court may impose up to $10,000 for a frivolous position." ++
      directRow ordered "Pay on board notice and demand. Collect as tax under this part." ++
      [clause ordered False (.cents (x.penaltyOrdered.getD 0)),
       clause (x.penaltyOrdered.isSome && !ordered) False (.review "Verify proceeding, finding and penalty ceiling.")]]⟩
def beforeEqualizationBoard : BoardCommunication :=
  ⟨⟨2009,10,11⟩,true,true,true,false,false,true,true,true,false,true,true,true,true,false⟩
def retailInjury : RetailInjury := ⟨true,true,true,true,true,250000,50000,[exampleCivilInvoice],false,none⟩
theorem state_and_federal_shelter_tests :
    mayAssertBeforeBoard beforeEqualizationBoard = true ∧
    mayAssertBeforeBoard {beforeEqualizationBoard with significantFederalIncomeTaxAvoidanceOrEvasion := true} = false ∧
    mayAssertBeforeBoard {beforeEqualizationBoard with onDay := ⟨2009,10,10⟩} = false ∧
    injuryCosts retailInjury = some 7500 := by decide +kernel
end TaxLaw.StateProcedureLaw
