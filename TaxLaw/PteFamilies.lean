import TaxLaw.PteRates
namespace TaxLaw.PteLedger
open Lean
open Quoted
open California (Date)
def verifiedClaims : Status := ⟨true,true,some false⟩

def deposit (id : String) (day : Date) (amount : Nat) : Payment :=
  ⟨id,.elective,2025,day,day,amount⟩

def record (fire spring : Bool) : Evidence :=
  let balance := if spring then payBalance else Date.mk 2025 12 31
  ⟨some fire,some true,true,true,⟨2026,9,15⟩,true,
    [deposit "Jun" (initial false) 1000,deposit "Oct" (initial true) 1500,
     deposit "balance" balance 6800]⟩

def fireTest (fire spring late : Bool) : Audit :=
  let a := record fire spring
  let d := Date.mk 2026 3 17
  let ps := if late then a.deposits.map (fun p =>
    if p.receipt == "balance" then {p with effective := d, cashPaid := d} else p) else a.deposits
  ⟨5000,100000,{a with deposits := ps}⟩

def owner (spring : Bool) (prior wage : Nat) : Facts :=
  let q := OwnerBill.another wage true
  let b := {q.company with deductiblePtePaid := if spring then 2500 else 9300}
  ⟨{q with company := b},record true spring,true,
    if prior > 0 then [⟨false,2021,prior⟩] else [],verifiedClaims⟩

def nearExpiry (y : Nat) : Window :=
  ⟨verifiedClaims,y,100,[⟨false,2025,692⟩]⟩

def mixed : Window :=
  ⟨{verifiedClaims with lastYearFiscalBridgeIfClaimed := some true},2026,1200,
    [⟨false,2021,500⟩,⟨false,2026,900⟩,⟨true,2026,2000⟩]⟩

def member (via : Interest) (firm : Bool) : Claimant :=
  ⟨⟨via,true,firm,true,true⟩,50000,10000,true⟩
def excess (newer denied : Bool) : Dispute :=
  ⟨newer,true,⟨denied,false,false,false,true⟩,552,true⟩
end TaxLaw.PteLedger
