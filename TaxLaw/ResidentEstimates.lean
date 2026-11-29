import TaxLaw.RevitalizingAreas
namespace TaxLaw.BondLaw
open Lean
-- IRS Notice 2025-18, Bulletin 2025-16. These are the
-- designated 2025 estimates, not the population on a later date.
def states2025 : List (String × Nat) :=
 [("Alabama",5157699),
  ("Alaska",740133),
  ("American Samoa",43895),
  ("Arizona",7582384),
  ("Arkansas",3088354),
  ("California",39431263),
  ("Colorado",5957493),
  ("Connecticut",3675069),
  ("Delaware",1051917),
  ("District of Columbia",702250),
  ("Florida",23372215),
  ("Georgia",11180878),
  ("Guam",169532),
  ("Hawaii",1446146),
  ("Idaho",2001619),
  ("Illinois",12710158),
  ("Indiana",6924275),
  ("Iowa",3241488),
  ("Kansas",2970606),
  ("Kentucky",4588372),
  ("Louisiana",4597740),
  ("Maine",1405012),
  ("Maryland",6263220),
  ("Massachusetts",7136171),
  ("Michigan",10140459),
  ("Minnesota",5793151),
  ("Mississippi",2943045),
  ("Missouri",6245466),
  ("Montana",1137233),
  ("Nebraska",2005465),
  ("Nevada",3267467),
  ("New Hampshire",1409032),
  ("New Jersey",9500851),
  ("New Mexico",2130256),
  ("New York",19867248),
  ("North Carolina",11046024),
  ("North Dakota",796568),
  ("Northern Mariana Islands",51118),
  ("Ohio",11883304),
  ("Oklahoma",4095393),
  ("Oregon",4272371),
  ("Pennsylvania",13078751),
  ("Puerto Rico",3203295),
  ("Rhode Island",1112308),
  ("South Carolina",5478831),
  ("South Dakota",924669),
  ("Tennessee",7227750),
  ("Texas",31290831),
  ("Utah",3503613),
  ("Vermont",648493),
  ("Virginia",8811195),
  ("Virgin Islands, U.S.",104377),
  ("Washington",7958180),
  ("West Virginia",1769979),
  ("Wisconsin",5960975),
  ("Wyoming",587618)]
def basicLimits (p : Nat) := (p,Issue.ceiling p,max (3*p) 3455000,max (10*p) 5000000)
-- Ordinary ceilings only. Handle territories separately.
def smallPossessions : List String :=
 ["American Samoa","Guam","Northern Mariana Islands","Virgin Islands, U.S."]
def totals2025 (s : String) :=
 if smallPossessions.contains s then none
 else (states2025.find? (fun k=>k.1==s)).map (fun k=>basicLimits k.2)
theorem which_estimate (s : String) (v : Nat × Nat × Nat × Nat) :
 totals2025 s=some v ↔ s∉smallPossessions ∧
 states2025.find? (fun k=>k.1==s) =some (s,v.1) ∧
 v.2.1=max (130*v.1) 388780000 ∧ v.2.2.1=max (3*v.1) 3455000 ∧ v.2.2.2=max (10*v.1) 5000000 := by
 rcases v with ⟨p,b,c,d⟩
 unfold totals2025
 cases h:states2025.find? (fun k=>k.1==s)
 · simp
 · rename_i k
   have t:=List.find?_some h
   rcases k with ⟨n,a⟩;simp at t;subst n
   simp [basicLimits,Issue.ceiling]; grind
theorem three_california_limits :
 totals2025 "California"=some (39431263,5126064190,118293789,394312630) ∧
 totals2025 "Wyoming"=some (587618,388780000,3455000,5876180) := by decide +kernel
-- §146(d)(4) modifies paragraph (1)(A). Return the exact
-- additional floor on that prong, separate from (1)(B).
def territoryFloor (x : Nat × Nat × Nat) : Option (Nat × Nat) :=
 if x.2.1=0 then none
 else if x.1<x.2.1 then some (x.1*x.2.2,x.2.1) else some (0,1)
theorem smallest_state_ratio (x : Nat × Nat × Nat) (v : Nat × Nat) :
 territoryFloor x=some v ↔
 x.2.1>0 ∧ (if x.1≥x.2.1 then v=(0,1) else v=(x.1*x.2.2,x.2.1)) := by
 simp [territoryFloor]; grind
-- §146(d) indexed inputs as changes per 10^6. Units returned
-- are cents per resident and dollars for the flat minimum.
def increments (x : Nat × Nat) :=
 if x.1==2001 then (6250,187500000) else
 if x.1≤2002 then (7500,225000000) else
 (7500+500*((15*x.2+500000)/1000000),225000000+5000*((45000*x.2+500000)/1000000))
def perCapita (x : Nat × Nat) := if x.1<2001 then none else some (increments x)
theorem separate_multiples (x : Nat × Nat) (v : Nat × Nat) :
 perCapita x=some v ↔
 (x.1=2001 ∧ v=(6250,187500000)) ∨ (x.1=2002 ∧ v=(7500,225000000)) ∨
 (x.1>2002 ∧ v.1=500*(15+(15*x.2+500000)/1000000) ∧ v.2=5000*(45000+(45000*x.2+500000)/1000000)) := by
 rcases v with ⟨a,b⟩;simp [perCapita,increments];grind
end TaxLaw.BondLaw
