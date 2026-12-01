import TaxLaw.CheckCorporatePresumptions

namespace TaxLaw.CheckCorporate
open Lean StatutoryCheck

open ConstructionLaw (Invested AlienTrades TraderEffect wellFormed)

def investmentGap := "核实两项投资比率的分子分母及完整州内收入。该版适用于 1999 年起的税年"

def partnerSource (p : Invested) : Option TraderEffect :=
  if p.yearBegins < 1999 || !Situs.consistent p.distributing || !wellFormed p.security then none
  else
    let exclude := Conform.investmentHere (ConstructionLaw.asCorporate p)
    some ⟨exclude, false, if exclude then some 0 else if p.generalSourceEstablished then some p.amount else none⟩

theorem company_source_only (p : Invested) (e : TraderEffect) :
    partnerSource p = some e ↔ 1999 ≤ p.yearBegins ∧ Situs.consistent p.distributing ∧
      wellFormed p.security ∧
      (e.excludedSource = true ↔ ConstructionLaw.NoSource p) ∧
      e.notDoingBusinessUnderChapter2 = false ∧
      (e.excludedSource → e.sourcedHere = some 0) ∧
      (¬e.excludedSource → e.sourcedHere = if p.generalSourceEstablished then some p.amount else none) := by
  have t : Conform.investmentHere (ConstructionLaw.asCorporate p) ↔
      Situs.consistent p.distributing ∧ ConstructionLaw.NoSource p := by
    simp [Conform.investmentHere,ConstructionLaw.asCorporate,ConstructionLaw.NoSource,Situs.two_tests]
    grind
  cases e
  simp [partnerSource]
  grind

def investmentEx : Invested :=
  ⟨2025,false,⟨80,8,2,100,90,100⟩,.optionOn .currencyContract,true,false,false,true,950000⟩
def alienEx : AlienTrades :=
  ⟨2025,true,true,true,false,false,.otherAgent,true,-240000,true⟩

inductive HoldingQuestion where
  | instrument (asset : Situs.Asset)
  | corporatePartner (item : Invested)
  | ownAccount (item : AlienTrades)
  deriving Repr, ToJson, FromJson

inductive HoldingAnswer where
  | qualifyingSecurity (included : Bool)
  | sourceProtection (consequences : TraderEffect)
  deriving Repr, DecidableEq, ToJson

def assetRules := established investmentGap ConstructionLaw.investment_securities (.optionOn .bondOrDebt)
def companyInvestment := established investmentGap company_source_only investmentEx
def ownTrading := established investmentGap ConstructionLaw.two_consequences alienEx

def investmentSource : HoldingQuestion → Outcome HoldingAnswer
  | .instrument a => identified .qualifyingSecurity (assetRules.run a)
  | .corporatePartner p => identified .sourceProtection (companyInvestment.run p)
  | .ownAccount t => identified .sourceProtection (ownTrading.run t)

def SourceTreatment : HoldingQuestion → Outcome HoldingAnswer → Prop
  | .instrument a => Assigned .qualifyingSecurity (assetRules.law a)
  | .corporatePartner p => Assigned .sourceProtection (companyInvestment.law p)
  | .ownAccount t => Assigned .sourceProtection (ownTrading.law t)

theorem exclusions_and_nexus (h : HoldingQuestion) (y : Outcome HoldingAnswer) :
    investmentSource h = y ↔ SourceTreatment h y := by
  cases h with
  | instrument a => exact assigned (assetRules.agrees a) HoldingAnswer.qualifyingSecurity y
  | corporatePartner p => exact assigned (companyInvestment.agrees p) HoldingAnswer.sourceProtection y
  | ownAccount a => exact assigned (ownTrading.agrees a) HoldingAnswer.sourceProtection y

def investmentException := rule SourceTreatment investmentSource exclusions_and_nexus (.corporatePartner investmentEx)

theorem limits_on_other_source :
    let a := { alienEx with otherIncomeHereSelfOrUnitaryCorporation := true }
    investmentSource (.ownAccount a) = .ordinary (.sourceProtection ⟨false,true,some (-240000)⟩) ∧
    investmentSource (.ownAccount {a with dealer864 := true}) =
      .ordinary (.sourceProtection ⟨false,false,some (-240000)⟩) ∧
    partnerSource investmentEx = some ⟨true,false,some 0⟩ ∧
    partnerSource {investmentEx with thisCompanyManagesOrHasOtherIncomeHere := true} =
       some ⟨false,false,none⟩ := by decide +kernel
end TaxLaw.CheckCorporate
