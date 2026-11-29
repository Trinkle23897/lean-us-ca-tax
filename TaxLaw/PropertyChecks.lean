import TaxLaw.Secured

namespace TaxLaw.Cases
open Realty

def dwelling : Lien :=
  ⟨.continuing 500000 0,540000,.ordinary true .principal .carried,0,0⟩
def secured (holiday : Bool) : Secured.Terms :=
  ⟨dwelling,false,⟨[],17*60,.deemedDate2512 ⟨2025,12,10⟩,0⟩,
   ⟨if holiday then [⟨2026,4,10⟩] else [],18*60,.acceptedAt ⟨⟨2026,4,13⟩,17*60+30⟩,0⟩,6200,5500,true⟩

theorem closure_date :
    Secured.adjusted true [⟨2026,4,10⟩] = some ⟨2026,4,13⟩ ∧
    Secured.adjusted true [] = some ⟨2026,4,10⟩ := by decide +kernel

def parentHome : Claim :=
  ⟨true,.parentChild (.born false),.home true ⟨2025,4,12⟩ ⟨2025,6,23⟩,⟨2025,6,24⟩,none,none,none⟩
def gift : Transfer :=
  ⟨⟨2025,2,16⟩,true,true,true,.none,200000,1400000,some parentHome⟩
def lateHome := {gift with claim := some {parentHome with
  premises := .home true ⟨2025,8,1⟩ ⟨2026,4,1⟩}}

def fireHome (movedLate : Bool) : Claim :=
  {parentHome with
    premises := .home true (if movedLate then ⟨2026,2,17⟩ else ⟨2026,2,16⟩) ⟨2026,4,1⟩
    mailedSupplementalOrEscape := some ⟨2026,1,15⟩, claimDate := ⟨2026,11,1⟩
    wildfire := some ⟨.eaton,true,⟨2025,1,7⟩,true,⟨2026,1,12⟩,⟨2026,11,2⟩⟩}

def thirdYear (day : Nat) : Claim :=
  let c := fireHome false
  {c with claimDate := ⟨2029,1,day⟩
          wildfire := c.wildfire.map (fun f => {f with determination := ⟨2029,1,17⟩})}

theorem fire_clocks :
    (transferValue {gift with claim := some (fireHome false)}).toOption.map (·.award) = some .retroactive ∧
    award gift.date {fireHome false with wildfire := none} = .prospective 2026 ∧
    (transferValue {gift with claim := some (fireHome true)}).toOption.map (·.award) = some .unavailable ∧
    (transferValue {gift with claim := some (thirdYear 15)}).toOption.map (·.award) = some .retroactive ∧
    (transferValue {gift with claim := some (thirdYear 16)}).toOption.map (·.award) =
      some (.prospective 2029) := by decide +kernel

def boeMove : Move :=
  ⟨⟨2025,1,1⟩,⟨2025,11,3⟩,⟨2025,12,1⟩,true,true,true,⟨2025,1,1⟩,true,55,false,none,0,
    100000,400000,600000⟩
def additional := Supplement.mk ⟨2025,2,16⟩ (some ⟨193000,348414,10000⟩)
  (some ⟨197000,348414,10000⟩)

theorem family_index :
    (transferValue gift).toOption.map Valuation.transferDateBase = some 355414 ∧
    (transferValue {gift with date := ⟨2025,2,15⟩}).toOption.map Valuation.transferDateBase = some 377400 :=
  by decide +kernel

theorem late_filing :
    (transferValue lateHome).toOption.map (fun v => (v.transferDateBase,v.award,v.prospectiveUnfactored)) =
      some (1400000, .prospective 2026, some 355414) ∧
    award gift.date {parentHome with premises := .home true ⟨2026,2,17⟩ ⟨2026,2,17⟩} = .unavailable :=
  by decide +kernel

theorem replacement_cases :
    (replace boeMove).toOption.map Replacement.onEvent = some 280000 ∧
    (replace {boeMove with priorAgeOrDisabilityTransfers := 3}).toOption.map Replacement.award =
      some .unavailable ∧
    (replace {boeMove with
      priorAgeOrDisabilityTransfers := 3, disaster := some ⟨true,0,100000,150001,300000⟩}).toOption.map
      Replacement.award = some .retroactive := by decide +kernel

theorem taxable_cap :
    (annual dwelling).toOption.map (·.totalCents) = some 503000 ∧
    (annual {dwelling with market := 300000}).toOption.map (·.totalCents) = some 293000 :=
  by decide +kernel

theorem different_rolls :
    (supplement additional).toOption.map (fun s =>
      (s.currentPercent, s.currentCents, s.forthcomingCents)) = some (33,51287,151414) ∧
    (supplement ⟨⟨2025,6,1⟩,none,some ⟨200000,100000,10000⟩⟩).toOption.map
      SupplementalBill.totalChangeCents = some (-100000) ∧
    (supplement {additional with forthcoming := none}).toOption.isNone := by decide +kernel
end TaxLaw.Cases
