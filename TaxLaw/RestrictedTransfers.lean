import TaxLaw.LicenseShare
namespace TaxLaw.Allot
open SourceReading Procedure Merchants Lean
def allocations : List (String × Nat) :=
 [("Alameda",14993115),("Alpine",13578),("Amador",341856),("Butte",1968640),
  ("Calaveras",367372),("Colusa",227244),("Contra Costa",9266091),("Del Norte",260620),
  ("El Dorado",1465981),("Fresno",7778611),("Glenn",302192),("Humboldt",1433725),
  ("Imperial",1499081),("Inyo",188370),("Kern",6684032),("Kings",1409501),
  ("Lake",531524),("Lassen",317119),("Los Angeles",103217625),("Madera",1164287),
  ("Marin",2369777),("Mariposa",177419),("Mendocino",997570),("Merced",2211012),
  ("Modoc",119325),("Mono",92964),("Monterey",3789991),("Napa",1128692),
  ("Nevada",503547),("Orange",27730861),("Placer",2219818),("Plumas",238066),
  ("Riverside",14161003),("Sacramento",12232737),("San Benito",477872),("San Bernardino",16361855),
  ("San Diego",27470228),("San Francisco",15567648),("San Joaquin",6075964),("San Luis Obispo",2350289),
  ("San Mateo",6704877),("Santa Barbara",3894357),("Santa Clara",17155293),("Santa Cruz",2433423),
  ("Shasta",1592267),("Sierra",37051),("Siskiyou",496974),("Solano",3796251),
  ("Sonoma",4439389),("Stanislaus",4516707),("Sutter",764351),("Tehama",618393),
  ("Trinity",104770),("Tulare",3781964),("Tuolumne",515961),("Ventura",7085556),
  ("Yolo",1735079),("Yuba",620137)]
theorem discrepancy : (allocations.map Prod.snd).sum = 350000000+2 := by decide
def temporary (y : Nat) := y==2004 || y==2005
def perCounty : Article "CA:97.71" :=
  ⟨direct (fun fyCounty : Nat × String => temporary fyCounty.1)
   (fun x => (allocations.lookup x.2,"County component only. Review sum against aggregate in (a)(2)."))⟩
def enterprise : Article "CA:97.72" :=
  ⟨direct (fun q : Nat × Bool × Nat × Nat × Nat => temporary q.1)
    (fun (_,transit,property2001,qualifyingMixedNonenterprise,total2001) =>
      if transit then 3*property2001 else
        min (40*(property2001-qualifyingMixedNonenterprise)+10*qualifyingMixedNonenterprise) (10*total2001))⟩
def nonenterprise : Article "CA:97.73" :=
  ⟨direct (fun q : Nat × Bool × Bool × Nat =>
    let (fy,laguna,notDissolved,_) := q
    temporary fy || ((fy==2006 || fy==2007) && laguna && notDissolved))
     (fun (fy,laguna,_,subject2001) => (if laguna then (if temporary fy then 4 else 6) else 10)*subject2001)⟩
def costsAllowed : Article "CA:97.75" :=
  ⟨direct (fun fyCityServiceCost : Nat × Nat => decide (fyCityServiceCost.1 ≥ 2004))
    (fun q => if temporary q.1 then 0 else q.2)⟩
def inauguralExpense : Article "CA:97.76" :=
  ⟨direct temporary (fun fy => if fy==2004 then 20040901 else 20051015)⟩
def protectBase : Article "CA:97.77" :=
  ⟨direct (fun dateDistrictBondPledgeAtExpenseOf72_73 : Date × Bool =>
   dateDistrictBondPledgeAtExpenseOf72_73.1.stamp ≥ 20040701 && dateDistrictBondPledgeAtExpenseOf72_73.1.stamp < 20060630 &&
     dateDistrictBondPledgeAtExpenseOf72_73.2)
    (fun _ => "Prohibited bond pledge on revenue otherwise dedicated to §§97.72 and 97.73 reductions")⟩
def fresno : Article "CA:97.78" :=
  ⟨direct (fun metropolitanFloodIn2007 : Bool => metropolitanFloodIn2007)
    (fun _ => (633000,"Reduce deemed prior ERAF. School districts and county offices only. Carry adjustment forward."))⟩
def equityCounty : Article "CA:97.81" :=
  ⟨direct (fun rank2006AndFiscalERAF : Nat × Nat × Nat =>
      rank2006AndFiscalERAF.1==2 && rank2006AndFiscalERAF.2.1 ≥ 2011)
    (fun (_,fy,fund) =>
      let amount := if fy==2011 then 100000 else 200000
      (amount,min amount fund,amount-fund,"Shortfall pro rata from nonexcess school districts"))⟩
end TaxLaw.Allot
