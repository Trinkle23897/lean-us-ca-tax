import TaxLaw.FoodPackages
namespace TaxLaw.Dine
open Lean
def bottle (size : Nat) : Sale :=
  ⟨.dairy,true,true,false,.none,⟨.free,false,false,false⟩,⟨false,false,false,false⟩,
    ⟨false,true,false,some size,false,none⟩,.beverage,.coldOrFrozen,false,.noElection,true⟩

def order (s : Sale) (r : History) (n : Nat := 1) : Order :=
  ⟨⟨⟨2025,7,1⟩,s,shop,r⟩,.verifiedAllIn 72500,n,250,some false⟩

def hotCounter (k : Retail.FoodKind) (cooling : Bool) : Sale :=
  {bottle 8000 with item := .otherListedBy1602, style := k,
                    temperature := .preparedHeated 20 20 cooling, election := .separatelyAccountedFullRecords}

def logbook (adjacent : Option Site) : List Ticket :=
  let cup := bottle 16000
  let meals := {hotCounter .ordinary true with servedAsMeal := true, toGo := false}
  let table := {cup with facility := .servedForUseAtRetailerOrContractTablesOrTheirTableware, toGo := false}
  let soda := {cup with item := .drink .carbonated}
  [⟨shop,meals,8500000,false,false⟩,⟨shop,cup,500000,false,false⟩,
   ⟨shop,table,400000,false,false⟩,⟨shop,soda,600000,false,false⟩] ++
    (adjacent.toList.map fun site => ⟨site,cup,6000000,false,false⟩)

def forty (zone : Nat) : Order :=
  order (bottle 8000) (.tickets (logbook (some ⟨1,1,zone⟩))) 40

def drinkSize (n : Nat) (shake : Bool) (choice : Election) : Order :=
  let s := bottle n
  order {s with election := choice, serving := {s.serving with milkshakeOrSimilar := shake}}
    (.amounts [⟨shop,cafe⟩])

def sweet (n : Nat) (records : Bool) : Order :=
  order {bottle 8000 with
    item := .pantry .candyGumConfectionery, style := .ordinary,
    serving := ⟨false,true,false,none,false,some n⟩, recordsOfUnsuitableToGo := records}
    (.amounts [⟨shop,cafe⟩])

def heated (k : Retail.FoodKind) (cooledIncidentally : Bool) : Order :=
  order (hotCounter k cooledIncidentally) .notEstablished

def arena (soldInside evidence : Bool) : Order :=
  order {bottle 16000 with
    facility := .passengerOrSpectatorSeatOnly, toGo := false,
    door := ⟨.considerationForEntry,soldInside,false,evidence⟩}
    (.amounts [⟨shop,⟨0,10000,0,30000,0⟩⟩])

def bulk (s : Product) (other : Option Bool) : Order :=
  let x := order {bottle 32000 with item := s} .notEstablished
  {x with otherExemptionEstablished := other}

def nutrition (protein : Nat) : Order :=
  bulk (.supplement ⟨protein,900,true,true,true,true,true,true,true,true,true,true⟩) (some false)
def substitute (covers : Bool) := bulk (.formula ⟨true,true,false,covers⟩) (some false)

def ambiguous (n : Nat) :=
  order (bottle 16000) (.amounts [⟨shop,⟨8100,0,0,1900,n⟩⟩])

def taxCents (q : Order) : Option Nat := (calculate q).toOption.bind fun r =>
  match r.sale with | .assessed v => some v.netCents | _ => none

theorem three_boundaries :
    post shop (logbook none) = some cafe ∧ taxCents (forty 1) = some 0 ∧ taxCents (forty 2) = some 725 ∧
    taxCents (drinkSize 16000 false .noElection) = some 18 ∧
    taxCents (drinkSize 16001 false .noElection) = some 0 ∧
    taxCents (drinkSize 16001 true .noElection) = some 18 ∧
    taxCents (sweet 15999 true) = some 18 ∧ taxCents (sweet 16000 true) = some 0 ∧
    taxCents (sweet 16000 false) = none := by decide +kernel

theorem unknown_grounds :
    taxCents (bulk .medicine none) = none ∧ taxCents (bulk .medicine (some true)) = some 0 ∧
    taxCents (ambiguous 125) = none ∧ taxCents (ambiguous 124) = some 18 ∧
    taxCents (nutrition 69999) = some 18 ∧ taxCents (nutrition 70000) = some 0 ∧
    taxCents (substitute true) = some 0 ∧ taxCents (substitute false) = none := by decide +kernel
end TaxLaw.Dine
