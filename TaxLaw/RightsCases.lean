import TaxLaw.ProtectedHome
namespace TaxLaw.RightsCases
open Lean

inductive Task where
  | federalCompromise (facts : TraderRights.Offer)
  | stateCompromise (facts : TraderRights.StateOffer)
  | lienRelief (facts : TraderRights.AgencyLien)
  | collectionHarm (facts : TraderRights.Harm)
  | courtExpense (facts : TraderRights.Party)
  | historicSales (facts : TraderRights.Event)
  | claimAdvice (facts : TraderRights.Ruling)
  | whoProves (facts : TraderRights.Disputed)
  | reviewLevy (facts : TraderRights.ProcessNotice)
  deriving Repr, ToJson, FromJson

inductive Answer where
  | federalCompromise (r : TraderRights.OfferResult)
  | stateCompromise (r : TraderRights.Bargain)
  | lienRelief (r : TraderRights.ClearLien)
  | collectionHarm (r : TraderRights.Judgment)
  | courtExpense (r : TraderRights.Costs)
  | historicSales (r : TraderRights.Report)
  | claimAdvice (r : TraderRights.Reductions)
  | whoProves (r : TraderRights.Burden)
  | reviewLevy (r : TraderRights.Rights)
  deriving Repr

instance : ToJson Answer where
  toJson
    | .federalCompromise q => toJson q
    | .stateCompromise q => toJson q
    | .lienRelief q => toJson q
    | .collectionHarm q => toJson q
    | .courtExpense q => toJson q
    | .historicSales q => toJson q
    | .claimAdvice q => toJson q
    | .whoProves q => toJson q
    | .reviewLevy q => toJson q

def run (ask : Task) : Except String Answer := do
  match ask with
  | .federalCompromise x => return .federalCompromise (← TraderRights.irsOic x)
  | .stateCompromise x => return .stateCompromise (← TraderRights.caOic x)
  | .lienRelief x => return .lienRelief (← TraderRights.removeMistake x)
  | .collectionHarm x => return .collectionHarm (← TraderRights.damagesCheck x)
  | .courtExpense x => return .courtExpense (← TraderRights.litigation x)
  | .historicSales x => return .historicSales (← TraderRights.ticketDay x)
  | .claimAdvice x => return .claimAdvice (← TraderRights.compareAdvice x)
  | .whoProves x => return .whoProves (← TraderRights.examination x)
  | .reviewLevy x => return .reviewLevy (← TraderRights.processLevy x)
end TaxLaw.RightsCases
