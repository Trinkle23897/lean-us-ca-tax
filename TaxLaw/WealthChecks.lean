import TaxLaw.Wealth
import TaxLaw.PropertyChecks

namespace TaxLaw.Cases
open Wealth

def transferGifts : Donor :=
  ⟨[⟨1,.nonSpouse,[(.present,11000),(.present,10000),(.tuitionDirect true,40000)]⟩,
    ⟨2,.nonSpouse,[(.minor 13 true true true,19000)]⟩,
    ⟨3,.noncitizenSpouse,[(.present,191000)]⟩],0,0,0⟩
def largeGift : Donor := ⟨[⟨1,.nonSpouse,[(.present,14019000)]⟩],0,0,0⟩
def decedent : Estate := ⟨⟨2025,2,16⟩,15000000,1000000,0,0,0,false⟩

def land : Parcel := ⟨gift,320000,1400000,.gift 1381000 0⟩
def bequest : Parcel := {land with transfer := .inherit none}
def giftBack : Parcel := {bequest with
  transfer := .inherit (some ⟨⟨2024,11,20⟩,1370000,320000,true⟩)}

theorem tax_and_report :
    (gifts transferGifts).toOption.map (fun p => (p.taxableGifts,p.needs709,p.federalDueCents)) =
      some (3000,true,0) ∧
    (gifts largeGift).toOption.map GiftTax.federalDueCents = some 400000 ∧
    (estate decedent).toOption.map (fun p => (p.thresholdExceeded,p.federalDueCents,p.californiaPickupCents)) =
      some (true,400000,0) := by decide +kernel

def bases (s : Parcel) := (parcel s).toOption.map fun r =>
  (r.incomeTax.gain,r.propertyRoll.transferDateBase)

theorem same_home :
    bases land = some (320000,355414) ∧ bases bequest = some (1400000,355414) ∧
      bases giftBack = some (320000,355414) := by decide +kernel

/-- Pub. 551, gifted land. Independently compare the rounding in its
    gift-tax paid example to deferring rounding until the final dollar. -/
theorem publication551 :
    let b := gifted 10000 8000 0 0
    gainOrLoss b 12000 = 2000 ∧ gainOrLoss b 9000 = 0 ∧ gainOrLoss b 7000 = -1000 ∧
      (gifted 20000 50000 31000 6220).gain = 26019 ∧
      20000 + (6220*97+50)/100 = 26033 := by decide +kernel
end TaxLaw.Cases
