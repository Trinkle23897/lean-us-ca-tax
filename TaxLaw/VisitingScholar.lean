import TaxLaw.AlienTax
namespace TaxLaw.International
open Lean TaxCode.Individual

-- An F student: two federal day counts, a tax home for sale
-- sourcing and a separate California status for the entire period.
structure Scholar where
  confirmedFAllPresentDaysNoOtherExceptionOrElection : Bool
  actualDays : Nat
  priorExemptYears : Nat
  extensionProved : Bool
  counted2024 : Nat
  counted2023 : Nat
  singleEntireYearBothStatusesNoDualStatus : Bool
  hereCA : Residency.Facts
  presumption : Residency.Presumption
  taxHomeInUS : Bool
  exchangeStockNetLongPositive : Nat
  usServicesSalary : Nat
  ofWhichPerformedInCA : Nat
  ofWhichExcluded872orTreatyOnlyFederallyAsAlien : Nat
  foreignServicesSalary : Nat
  dividendUnqualifiedDomestic : Nat
  charityBoth : Nat
  authorizedSALTFederal : Nat
  accurateTimelyFilingAndNoOtherSpecialCases : Bool
  deriving Repr, ToJson, FromJson

def fCounted (s : Scholar) :=
  if Conform.exemptDay (.studentFMJQ true s.extensionProved s.priorExemptYears) then 0 else s.actualDays
def statusScholar (s : Scholar) : Conform.Annual :=
  ⟨fCounted s,s.counted2024,s.counted2023,false,false,false,false⟩
def worldScholar (x : Scholar) :=
  x.usServicesSalary+x.foreignServicesSalary+x.dividendUnqualifiedDomestic+x.exchangeStockNetLongPositive
def alienSalary (x : Scholar) := x.usServicesSalary-x.ofWhichExcluded872orTreatyOnlyFederallyAsAlien
def scholarNR (x : Scholar) : Nonresident :=
  let gain := x.exchangeStockNetLongPositive
  let here := forSales gain 0 false (.nonresidentAlien x.taxHomeInUS)
  ⟨true,x.actualDays,if here then gain else 0,0,
    ⟨.taxable,x.dividendUnqualifiedDomestic,3000⟩,alienSalary x-x.charityBoth-x.authorizedSALTFederal⟩

theorem two_clocks (p : Scholar) (prior : p.priorExemptYears < 5)
    (home : p.taxHomeInUS) (days : 183 ≤ p.actualDays) :
    fCounted p = 0 ∧ Conform.residentInYear (statusScholar p) = false ∧
    capital30 (scholarNR p) = 30*p.exchangeStockNetLongPositive := by
  have c : fCounted p = 0 := by simp [fCounted,Conform.exemptDay,prior]
  simp [statusScholar,Conform.residentInYear,Conform.satisfies,Conform.counted,
        c,scholarNR,forSales,capital30,capitalBasis,home,days]

structure Visits where
  daysForPresence : Nat
  actual : Nat
  federalResident : Bool
  stateResident : Bool
  federalAGI : Int
  graduated : Int
  capitalNECCents : Nat
  dividendNECCents : Nat
  netFederal : Int
  state : California.StateLine
  both : Int
  deriving Repr, ToJson
def eligibilityScholar (q : Scholar) :=
  q.confirmedFAllPresentDaysNoOtherExceptionOrElection && q.singleEntireYearBothStatusesNoDualStatus &&
  q.accurateTimelyFilingAndNoOtherSpecialCases && q.actualDays > 0 && q.actualDays ≤ 365 &&
  Conform.validAnnual (statusScholar q) &&
  q.ofWhichPerformedInCA ≤ q.usServicesSalary && q.usServicesSalary ≤ 80000 &&
  q.ofWhichExcluded872orTreatyOnlyFederallyAsAlien ≤ q.usServicesSalary && alienSalary q ≥ 37000 &&
  worldScholar q < 200000 && q.charityBoth ≥ 5706 &&
  2*q.charityBoth ≤ alienSalary q && q.authorizedSALTFederal ≤ 10000
def visitBoth (p : Scholar) : Except String Visits := do
  if !eligibilityScholar p then
    throw "Single independent age-30 F student. Verify full-year statuses, one tax home and ordinary salary, true return, net exchange stock gain without business situs, cash charity itemized in California and eligible state taxes. Exclude dual status, special visa or treaty rates, foreign tax, credits and AMT items."
  let some hereCA := Residency.finalStatus p.presumption p.hereCA | throw "Unresolved California residency."
  let wages := p.usServicesSalary+p.foreignServicesSalary
  let h : Household := {
    filing := .single,head := {age := 30},wages := wages,
    longTermGains := p.exchangeStockNetLongPositive,ordinaryDividends := p.dividendUnqualifiedDomestic,
    charitableCash := p.charityBoth,stateLocalTaxes := p.authorizedSALTFederal}
  let loc := if hereCA then California.Residence.resident else .nonresident ⟨p.ofWhichPerformedInCA,0⟩
  let base : California.Facts := {residence := loc,items := {propertyPaid := 0}}
  if Conform.residentInYear (statusScholar p) then
    if p.ofWhichExcluded872orTreatyOnlyFederallyAsAlien > 0 then
      throw "Resident return with foreign-employer or treaty item requires separate review."
    let t ← Personal.calculate {base := ⟨2025,[],h,base,none,some true⟩}
    let a := t.federal.line
    return ⟨fCounted p,p.actualDays,true,hereCA,a.agi,a.regularTax,0,0,a.netTax,t.california,t.netTax⟩
  let nonresident := scholarNR p
  let (ordinary,divs,gains) := taxesNR nonresident
  let agi := alienSalary p
  let ca := {base with adjustments := {otherAdditions := worldScholar p-agi}}
  let t ← California.calculateState ⟨2025,[],h,ca,agi,0,some true⟩
  let federal := ordinary+((gains+divs+50)/100 : Nat)
  return ⟨fCounted p,p.actualDays,false,hereCA,agi,ordinary,gains,divs,federal,t,t.netTax+federal⟩

def graduate (days : Nat) (home := true) (ca := false) (previous := 4) : Scholar :=
  ⟨true,days,previous,false,0,0,true,⟨.inside,false,false,some (!ca),.none,.ordinary⟩,
    ⟨false,false⟩,home,25000,60000,60000,0,10000,2000,8000,1700,true⟩
def fellowT : Scholar := {graduate 183 with ofWhichExcluded872orTreatyOnlyFederallyAsAlien := 5000}
end TaxLaw.International
