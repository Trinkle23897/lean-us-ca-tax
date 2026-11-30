import TaxLaw.PublicTaxWarrants

namespace TaxLaw.StateProcedureLaw
open Lean CodeConstructionLaw
open California (Date)

structure CollectionSuit where
  due : Date
  suit : Date
  delinquentSince : Option Date
  notice7171Filed : Option Date
  notice7171Recorded : Option Date
  abstractRecorded : Option (String × Date)
  qualifyingLienInForce : Bool
  deficitCents : Nat
  penaltyCents : Nat
  interestCents : Nat
  litigationCostsCents : Nat
  determinedUnderArticleStartingAt : Option String
  necessaryAction : Bool
  -- Transmission of the delinquency notice for §30301, an actual request
  -- by the authorized board or Controller for the other provisions.
  requestToAttorneyGeneral : Bool
  writtenRequest : Bool
  priorPaymentAcceptedByBoard : Bool
  deriving Repr, ToJson, FromJson
def dueForSuit (q : CollectionSuit) := q.suit.valid && q.due.valid && q.due.stamp ≤ q.suit.stamp
def delinquentSuit (q : CollectionSuit) :=
  dueForSuit q && q.delinquentSince.any (fun d => d.valid && q.due.stamp ≤ d.stamp && d.stamp ≤ q.suit.stamp)
def timelyLien (q : CollectionSuit) (abstractRef : Option String) (fileOnly : Bool) :=
  let prior (d : Date) := d.valid && d.stamp ≤ q.suit.stamp
  q.qualifyingLienInForce && (q.notice7171Filed.any prior ||
    (!fileOnly && q.notice7171Recorded.any prior) ||
    q.abstractRecorded.any (fun (ref,d) => some ref == abstractRef && prior d))
def suitAmount (q : CollectionSuit) := q.deficitCents + q.penaltyCents + q.interestCents
def taxRecoverySuit (src : String) (q : CollectionSuit) :=
  let ref := match src with
    | "6711" => some "6738" | "38511" => some "38523" | _ => none
  let lien := timelyLien q ref (src == "60421" || src == "8971")
  let ordinary := if src == "11471" then
    timeFrom (some q.due) 4 q.suit || timeFrom q.delinquentSince 4 q.suit || lien
    else Merchants.canSue ⟨q.due,q.delinquentSince,lien,q.suit⟩
  delinquentSuit q && ordinary && suitAmount q > 0
def surchargeSuit (refs : List String) (q : CollectionSuit) :=
  delinquentSuit q && q.deficitCents+q.penaltyCents > 0 &&
   (timeFrom (some q.due) 10 q.suit || q.determinedUnderArticleStartingAt.any refs.contains)
def tobaccoReferral (q : CollectionSuit) :=
  delinquentSuit q && suitAmount q > 0 && (timeFrom (some q.due) 3 q.suit ||
     timeFrom q.notice7171Filed 10 q.suit || timeFrom q.notice7171Recorded 10 q.suit)
def suitRows (src : String) (surchargeRefs : List String) (q : CollectionSuit) : Plan Effect :=
  let surcharge := !surchargeRefs.isEmpty
  let authorized := if surcharge then surchargeSuit surchargeRefs q else taxRecoverySuit src q
  let recovery := if surcharge then q.deficitCents+q.penaltyCents else suitAmount q
  let plaintiff := if src == "41115" then "Department" else "Board"
  let name := if src == "8971" || src == "60421" then "the state" else "the people of California"
  ⟨src,[[clause authorized False (.instruction (plaintiff ++
     " may sue in a California, other state or federal court in the name of " ++ name ++ ".")),
    clause authorized False (.cents recovery)]]⟩
def referralRows (src : String) (q : CollectionSuit) : Plan Effect :=
  let tobacco := src == "30301"
  let duty := if tobacco then tobaccoReferral q else dueForSuit q && q.deficitCents > 0 && q.necessaryAction
  ⟨src,[[clause duty False (.instruction (if tobacco
      then "Board may transmit delinquency notice to the Attorney General."
      else "Board may bring a necessary action to collect the deficiency.")),
    clause (duty && q.requestToAttorneyGeneral) False (.instruction (if tobacco
      then "Upon transmission the Attorney General shall proceed immediately to collect all sums due."
      else "Attorney General shall bring the requested action."))]]⟩
def controllerSuitRows (src : String) (q : CollectionSuit) : Plan Effect :=
  let recovery := suitAmount q + q.litigationCostsCents
  let due := dueForSuit q && recovery > 0
  let action := src == "7862" && due && q.requestToAttorneyGeneral && q.writtenRequest
  ⟨src,[[clause (src == "7861" && due) False (.instruction "Controller may request suit by the Attorney General for unpaid tax, penalties, interest and costs."),
    clause action False (.instruction "Attorney General shall sue for the people in a competent Sacramento County court."),
    clause ((src == "7861" && due) || action) False (.cents recovery),
    clause (src == "7863" && due && q.priorPaymentAcceptedByBoard) False
      (.instruction "Prior payment and its acceptance do not bar recovery of the additional balance actually due.")]]⟩

def agedSuit : CollectionSuit :=
  ⟨⟨2014,1,1⟩,⟨2025,1,1⟩,some ⟨2014,1,2⟩,none,none,some ("6738",⟨2020,1,1⟩),true,
    3000,180,600,100,some "41080",true,true,true,false⟩
theorem collection_dates_are_act_specific :
    taxRecoverySuit "6711" agedSuit ∧ taxRecoverySuit "38511" agedSuit = false ∧
    surchargeSuit ["41070","41080","41085"] agedSuit ∧ surchargeSuit ["40071","40081","40091"] agedSuit = false ∧
    tobaccoReferral {agedSuit with notice7171Filed := some ⟨2015,1,1⟩} := by decide +kernel

structure FranchiseSuit where
  facts : CollectionSuit
  part : String
  determination : Date
  assessed : Date
  preAmendmentLimitationEnd : Option Date
  deriving Repr, ToJson, FromJson
def coveredFranchisePart (p : String) := ["10","10.2","11"].contains p
def newPeriod (q : FranchiseSuit) :=
  q.assessed.valid && (q.assessed.stamp > 19910716 ||
    q.preAmendmentLimitationEnd.any (fun d => d.valid && d.stamp ≥ 19910716))
def canSueForFTB (q : FranchiseSuit) :=
  let f := q.facts
  coveredFranchisePart q.part && newPeriod q && dueForSuit f && suitAmount f > 0 &&
    q.assessed.stamp ≤ f.suit.stamp &&
    (timeFrom (some q.determination) 10 f.suit || timelyLien f (some "19203") false)
def franchiseSuitRows (src : String) (q : FranchiseSuit) : Plan Effect :=
  let covered := coveredFranchisePart q.part && q.assessed.valid
  let newer := covered && q.assessed.stamp > 19910716
  let suit := canSueForFTB q
  ⟨src,[
   [clause suit False (.instruction "FTB may sue for the people in a California, other state or federal court."),
    clause suit False (.cents (suitAmount q.facts))],
   directRow (covered && newPeriod q) "Apply the 1991 amendments.",
   directRow newer "Assessment after July 16, 1991.",
   [clause (covered && !newer && newPeriod q) False (.instruction "Earlier assessment with old period still open."),
    clause (covered && !newer && !q.preAmendmentLimitationEnd.any Date.valid) False
       (.review "Check whether the original period had expired on July 16, 1991.")]]⟩
def otherFranchiseSuit (src : String) (q : CollectionSuit) : Plan Effect :=
  let due := dueForSuit q && suitAmount q > 0
  ⟨src,[[clause due False (.instruction "FTB may bring an appropriate debt, indebitatus assumpsit, code or other action for the people in a competent US or foreign court."),
         clause due False (.cents (suitAmount q)),
         clause due False (.instruction "Attorney General or FTB counsel shall prosecute.")]]⟩
theorem preamendment_expiration :
    let q : FranchiseSuit := ⟨agedSuit,"11",⟨1991,7,10⟩,⟨1991,7,16⟩,some ⟨1991,7,16⟩⟩
    newPeriod q ∧ newPeriod {q with preAmendmentLimitationEnd := some ⟨1991,7,15⟩} = false :=
  by decide +kernel

end TaxLaw.StateProcedureLaw
