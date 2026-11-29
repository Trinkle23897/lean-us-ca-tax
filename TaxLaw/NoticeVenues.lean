import TaxLaw.PlaintiffIdentity
import TaxLaw.Procedure
namespace TaxLaw.LiteralLaw
open Lean
inductive NoticeLaw where
  | sacramento | commas | cityState | countyState | cityOrCounty
  | waiver (start : Nat) | chapter (start : Nat) | departmental | separate
  deriving DecidableEq,Repr,ToJson,FromJson
inductive Forum where
  | sacramento | city | county | either
  deriving DecidableEq,Repr,ToJson
def NoticeLaw.venue : NoticeLaw → Forum
  | .sacramento | .commas | .separate => .sacramento
  | .countyState => .county
  | .cityOrCounty => .either
  | _ => .city
def NoticeLaw.target (w : NoticeLaw) (motorArticle2 : Bool) : Agency :=
  if w == .separate && !motorArticle2 then .controller
  else if w == .departmental then .department else .board
def NoticeLaw.route : NoticeLaw → ClaimRoute
  | .separate => .eitherArticle
  | .departmental => .articleOne
  | .waiver i | .chapter i => .articleAt i
  | _ => .general
def NoticeLaw.waives : NoticeLaw → Bool | .waiver .. => true | _ => false
def venueWords (w : NoticeLaw) :=
  if w.venue == .sacramento then "the County of Sacramento" else
  (match w with
   | .countyState => "any county or city and county in the State"
   | .cityOrCounty => "any city or county in the State"
   | .cityState => "any city or city and county of this State"
   | _ => "any city or city and county of this state") ++ " in which the Attorney General has an office"

def waiverWords :=
  "Failure to bring action within the time specified constitutes a waiver of any demand against the state on account of alleged overpayments."
def NoticeLaw.text (w : NoticeLaw) : List String :=
  let whom := if w == .separate then "" else "the " ++ (w.target false).text ++ "’s "
  let claim := match w.route with
    | .articleAt first =>
       "filed pursuant to Article 1 (commencing with Section " ++ toString first ++ ")" ++
         (if w.waives then "" else " of this chapter")
    | .articleOne => "filed pursuant to Article 1 of this chapter"
    | _ => "for refund or credit"
  let defendant := if w == .separate then
      "Controller with respect to a claim under Article 1 of this chapter, or against the board with respect to a claim filed under Article 2 of this chapter"
    else (w.target false).text
  let comma := if w == .commas then "," else ""
  ["Within 90 days after the mailing of the notice of " ++ whom ++
   "action upon a claim " ++ claim ++ ", the claimant may bring an action against the " ++ defendant ++
   comma ++ " on the grounds set forth in the claim" ++ comma ++ " in a court of competent jurisdiction in " ++
   venueWords w ++ " for the recovery of the whole" ++ comma ++ " or any part of" ++ comma ++
   " the amount with respect to which the claim has been disallowed." ++
   (if w == .countyState then " The Attorney General shall defend the action." else "")] ++
   (if w.waives then [waiverWords] else [])

structure District where
  competentCaliforniaCourt : Bool
  inSacramentoCounty : Bool
  inCityOrJointCityCountyWithAttorneyGeneralOffice : Bool
  inCountyOrJointCityCountyWithAttorneyGeneralOffice : Bool
  deriving Repr,ToJson,FromJson
def District.inForum (x : District) : Forum → Bool
  | .city => x.inCityOrJointCityCountyWithAttorneyGeneralOffice
  | .county => x.inCountyOrJointCityCountyWithAttorneyGeneralOffice
  | .sacramento => x.inSacramentoCounty
  | .either => x.inCityOrJointCityCountyWithAttorneyGeneralOffice || x.inCountyOrJointCityCountyWithAttorneyGeneralOffice

theorem two_venues (d : District) :
    d.inForum (NoticeLaw.waiver 6901).venue = d.inCityOrJointCityCountyWithAttorneyGeneralOffice ∧
    d.inForum NoticeLaw.sacramento.venue = d.inSacramentoCounty := ⟨rfl,rfl⟩
end TaxLaw.LiteralLaw
