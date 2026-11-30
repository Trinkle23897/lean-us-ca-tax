import TaxLaw.WaterEdgeAverage
namespace TaxLaw.CompanyGroupLaw
open Lean
open Multistate (Member qualifiedEdge)
open California.Enterprise (Factor)

/-- One signed amount, already limited to the portion includible worldwide.
    Under §25110(a)(2),(4) and 18 CCR §25110(d)(2)(E), business,
    nonbusiness and each apportionment component must be handled separately.
    For overlapping activity the caller must establish, under the applicable
    coordination rules, a partition into U.S. books in full and a residual
    subject to the CFC ratio. Other valuation or sourcing disputes are open. -/
structure ForeignLine where
   item : Member
   verifiedResidual : Option Int
   deriving Repr,ToJson,FromJson

def cfcRatio (x : Member) : Factor :=
   if x.cfc && x.currentEP>0 then ⟨min x.caSubpartF x.currentEP.toNat,x.currentEP.toNat⟩
   else ⟨0,1⟩

theorem subpart_capped (x : Member) :
   (cfcRatio x).here≤(cfcRatio x).total ∧ 0<(cfcRatio x).total ∧
   ((cfcRatio x).here>0 ↔ x.cfc ∧ x.currentEP>0 ∧ x.caSubpartF>0) := by
   cases b : x.cfc <;> by_cases pos : x.currentEP>0 <;> simp [cfcRatio,b,pos] <;> omega

def coordinated (p : ForeignLine) :=
  p.verifiedResidual == some (p.item.worldwideItem-p.item.booksUSItem) ||
    (p.verifiedResidual.isNone && !p.item.usItemsOrFactors && p.item.booksUSItem==0 &&
      p.item.usProperty.here+p.item.usPayroll.here+p.item.usSales.here==0)

/-- Exact numerator, positive denominator. -/
def bothSources (x : Member) : Int × Nat :=
  let r := cfcRatio x
  (x.booksUSItem*r.total+(x.worldwideItem-x.booksUSItem)*r.here,r.total)

theorem no_duplicate_inclusion (x : Member) :
   (bothSources x).2>0 ∧
   (bothSources x).1+x.booksUSItem*(cfcRatio x).here =
     x.booksUSItem*(bothSources x).2+x.worldwideItem*(cfcRatio x).here := by
   refine ⟨(subpart_capped x).2.1,?_⟩
   simp only [bothSources,Int.sub_mul];omega

def lineAvailable (x : Member) :=
   qualifiedEdge x.groupFacts && 2006≤x.groupFacts.electionYear && x.groupFacts.electionYear≤2025

def edgeAmount (p : ForeignLine) : Option (Int × Nat) :=
   let x := p.item
   if !lineAvailable x then none
   else if !x.inWorldwide then some (0,1)
   else match allWithin x with
    | none => none
    | some true => some (x.worldwideItem,1)
    | some false =>
       if (cfcRatio x).here=0 then some (x.booksUSItem,1)
       else if coordinated p then some (bothSources x)
       else none

def ExtentOfLine (p : ForeignLine) (v : Int × Nat) :=
   let x := p.item
   let ratio := cfcRatio x
   x.groupFacts.activeUnder25113 ∧ x.groupFacts.taxpayerSubjectToPart11 ∧
   x.groupFacts.filedDiscoveryConsent ∧ x.groupFacts.dividendAgreement ∧
   2006≤x.groupFacts.electionYear ∧ x.groupFacts.electionYear≤2025 ∧
   ((¬x.inWorldwide ∧ v=(0,1)) ∨ (x.inWorldwide ∧
      ((allWithin x=some true ∧ v=(x.worldwideItem,1)) ∨
       (allWithin x=some false ∧
        ((ratio.here=0 ∧ v=(x.booksUSItem,1)) ∨
         (0<ratio.here ∧ coordinated p ∧ v.2=ratio.total ∧
          v.1=x.booksUSItem*ratio.total+(x.worldwideItem-x.booksUSItem)*ratio.here))))))

theorem domestic_and_controlled (p : ForeignLine) (v : Int × Nat) :
    edgeAmount p=some v ↔ ExtentOfLine p v := by
   have ready : lineAvailable p.item ↔ p.item.groupFacts.activeUnder25113 ∧
       p.item.groupFacts.taxpayerSubjectToPart11 ∧ p.item.groupFacts.filedDiscoveryConsent ∧
       p.item.groupFacts.dividendAgreement ∧ 2006≤p.item.groupFacts.electionYear ∧
        p.item.groupFacts.electionYear≤2025 := by simp [lineAvailable,qualifiedEdge,and_assoc]
   cases v
   cases c : allWithin p.item with
   | none => simp [edgeAmount,c,ExtentOfLine];grind
   | some whole =>
     cases whole <;> simp [edgeAmount,c,ExtentOfLine,bothSources] <;> grind

def twoStreams (ep : Int) (sub : Nat) : ForeignLine :=
  ⟨{Multistate.abroad 1500 false with cfc:=true,currentEP:=ep,caSubpartF:=sub},some 89000⟩
end TaxLaw.CompanyGroupLaw
