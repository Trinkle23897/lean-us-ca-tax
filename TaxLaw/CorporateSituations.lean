import TaxLaw.AlternateIssuerRules
namespace TaxLaw.EnterpriseLaw
open Lean
open California (Date)
def ask (c : Code) (q : Question) : Given := ⟨c,some true,q⟩
def december (day : Nat) := Term.mk ⟨2024,12,day⟩ last24 true
def candidate (extra : Nat) (approved : Bool) : Petition :=
   let staff : OfficeTest := ⟨true,false,false,⟨99,50,true⟩,[⟨1,50+extra,true⟩],149⟩
   let d := Determination.mk ⟨2021,1,1⟩ false true true true
   ⟨staff,true,if approved then some d else none,⟨2025,12,31⟩,⟨2025,12,31⟩⟩
def conventionGroup (extra : Nat) : Events :=
   ⟨false,true,((List.range 7).map fun n => Date.mk 2025 3 (n+1)) ++ [⟨2025,3,7⟩],
      [⟨1,800000⟩,⟨2,200000+extra⟩],true⟩
def realtyCase (after : Nat) (returnOK : Bool) : ForeignFirm :=
  ⟨⟨true,false,0,⟨⟨.revoked after,.elect,true,false⟩,100000,0,false,false⟩,25000,88000,true⟩,
    ⟨returnOK,20000,4000,6000,1900,5000,300,5,35⟩,true,true,true⟩
def islandBank : ForeignFirm :=
  let y := realtyCase 4 true
  {y with base := {y.base with assets := ⟨⟨.never,.unchanged,false,false⟩,3000,90000,true,true⟩}}
def groupClaim (joined : Bool) : Affiliation :=
   ⟨true,true,true,[⟨1,true,true,true,90000,0⟩,⟨2,false,false,joined,-15000,20000⟩]⟩
def threeMembers (short plan : Bool) : ApportionLimit :=
   let d := Date.mk 2025 (if short then 8 else 12) 31
   ⟨⟨⟨2025,1,1⟩,d⟩,short,true,d,[⟨2,false,120000⟩,⟨3,true,30000⟩,⟨7,false,0⟩],plan⟩
def measureAt (k : Franchise.Industry) (year : Nat) (transition : Bool) : MeasureCase :=
   ⟨⟨k,false⟩,true,false,false,⟨⟨year,1,1⟩,⟨year,12,31⟩⟩,
     ⟨year,false,true,transition⟩,true,⟨1000,1000,800,800⟩⟩
def caRegime : TwoYears :=
   ⟨⟨⟨2024,7,1⟩,⟨2025,6,30⟩,⟨2025,1,1⟩,false,false,true,false,26000,28000,26000,true⟩,false⟩
def mailedOnly : Delivered := ⟨.foreignWithdrawal,⟨2025,12,20⟩,none⟩
def departed : Delivered :=
   {mailedOnly with filedBySecretary := some ⟨2025,12,29⟩}
def exitDates : Presence :=
   ⟨none,some ⟨2013,3,1⟩,some ⟨2013,2,14⟩,some ⟨2026,1,6⟩,some departed⟩
def closed (k : Franchise.Industry) (already : Bool) : Withdrawal :=
   ⟨⟨k,false⟩,false,calendar25,departed,⟨2024,11,1⟩,already,40000,800⟩
def reliefAt (d : Nat) : FinalTax :=
   ⟨false,⟨.foreignWithdrawal,⟨2026,4,1⟩,some ⟨2026,4,d⟩⟩,true,
   ⟨2024,12,31⟩,⟨2025,4,15⟩,⟨2025,4,11⟩,true,true,true⟩
def remission (reopen : Bool) : Request :=
   ⟨.under5059,false,true,false,true,true,⟨2024,9,24⟩,⟨2025,10,20⟩,
     some ⟨2025,9,24⟩,reopen,920,130,230,20⟩
def wrongly (x y : Venue) : ErrorOfLaw := ⟨⟨x,.assessment,⟨2025,4,30⟩,7000,170,20⟩,y⟩
def receiptExample : Receipt := ⟨"Fixture",75000,1,100,750,⟨2025,7,1⟩,⟨2026,6,30⟩⟩
def yearTwo : CorpContact.OldFormation :=
   ⟨true,true,false,false,false,.general,995000,[⟨900000,0,5000⟩,⟨95001,10000,0⟩],⟨2000,3,15⟩⟩
end TaxLaw.EnterpriseLaw
