import TaxLaw.TitleReturn
namespace TaxLaw.Assess
open Lean
-- Synthetic salary earned on 200 workdays, ten in California.
-- The annual intangible-income fact being varied is for 2024.
def lastVisit (extra : Bool) : California.Date := ⟨2025,9,if extra then 15 else 14⟩
def hereDays (extra : Bool) : Days := ⟨⟨2025,8,1⟩,lastVisit extra⟩
def observed (day : Nat) (longerVisit : Bool) (income24 : Int) : Absence :=
   ⟨⟨⟨2024,7,day⟩,⟨2025,12,31⟩⟩,false,true,
      [⟨2024,[],income24⟩,⟨2025,[hereDays longerVisit],0⟩]⟩
def temporary (d : Days) (inCA : Bool) (a : Assignment) : Leg :=
   ⟨d,if inCA then .briefReturnDuringAbsence else .outside,true,true,some true,.none,a⟩
def firstBlock : Days := ⟨⟨2025,1,1⟩,⟨2025,7,31⟩⟩
def lastBlock (extra : Bool) : Days := ⟨⟨2025,9,(lastVisit extra).day+1⟩,⟨2025,12,31⟩⟩
def threeTrips (day : Nat) (extra : Bool) (income : Int) : Employment :=
  let w := Assignment.employed (observed day extra income)
  ⟨40,⟨false,false⟩,[
    ⟨temporary firstBlock false w,[.wage 57500 ⟨0,115⟩ .notProtected]⟩,
    ⟨temporary (hereDays extra) true w,[.wage 5000 ⟨10,10⟩ .notProtected]⟩,
    ⟨temporary (lastBlock extra) false w,[.wage 37500 ⟨0,75⟩ .notProtected]⟩],⟨100000,100000⟩,true⟩
def awayExample := observed 4 false 20000000
def secondPerson (own : Int) :=
   temporary firstBlock false (.accompanying true awayExample (observed 4 false own))
def needReview : Leg :=
   {temporary firstBlock false (.employed (observed 5 false 0)) with
      temporaryAbsentOrPresentOnAllTheFacts := none}
def moved : Employment :=
  {threeTrips 4 false 0 with daysEarning:=
    [⟨⟨firstBlock,.inside,true,false,some false,.none,.other⟩,[.wage 57500 ⟨115,115⟩ .notProtected]⟩,
     ⟨⟨⟨⟨2025,8,1⟩,⟨2025,12,31⟩⟩,.outside,false,true,some false,.none,.other⟩,
         [.wage 42500 ⟨0,85⟩ .notProtected]⟩]}
set_option maxRecDepth 10000 in
theorem calendar_edges :
   awayExample.span.count = 546 ∧ (hereDays false).count = 45 ∧
     localStatus (secondPerson 20000000) = some .safeHarbor ∧
     localStatus (secondPerson 20000001) = some .continues ∧
     localStatus needReview = none ∧
     partYear (yearFacts moved) = some true := by decide +kernel
theorem dated_conflicts :
     localStatus (temporary (hereDays false) false (.employed awayExample)) = none ∧
     localStatus (temporary firstBlock true (.employed awayExample)) = none ∧
     localStatus (temporary firstBlock false (.employed
       {awayExample with allYears := [⟨2024,[],0⟩,⟨2025,[hereDays false,hereDays false],0⟩]})) = none ∧
     partYear {yearFacts moved with periods := (yearFacts moved).periods.tail} = none := by decide +kernel
end TaxLaw.Assess
