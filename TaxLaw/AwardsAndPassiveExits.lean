import TaxLaw.CompanyBusinessTests
import TaxLaw.DamageAwards
import TaxLaw.ReserveTax
import TaxLaw.PassiveRules

namespace TaxLaw.CorporateEarningsLaw
open Lean (FromJson ToJson)
def awardAccountingRows (contract : Bool) (x : Accounts.Litigation) : List Finding :=
  let p := x.facts
  let relevant := if contract then Accounts.breach p else p.injury == .antitrust
  let s := (Accounts.litigation x).toOption.filter (fun _ => relevant)
  let yes := s.any (·.applies)
  let award := optionalAmount (s.map (·.collectible)) ++ optionalAmount (s.map (·.reduction)) ++
    reviewIf (relevant && s.isNone) "Check the 2025 award dates and attributable tax reconstructed for all periods."
  if contract then
    [award ++ optionalAmount (s.map (·.capOnAmount)),
     optionalAmount (s.map (·.propertyOperationLimit)) ++
       instructionIf yes "Restore former credits and deductions. Limit property items to actual operation income.",
     instructionIf (relevant && p.awardWhole < 3000) "Below the threshold for a contract or fiduciary award."]
  else
    [award ++ shareIf yes p.awardWhole (x.prior.map (·.months)).sum,
     instructionIf (relevant && min p.taxableYearEnd (min p.awardOrSettlementDay p.realizedDay) > 19610623)
       "Award or settlement, realization and year end follow June 23, 1961."]

def twoYearAntitrust : Accounts.Litigation :=
  ⟨⟨.antitrust,false,false,true,true,true,20250307,20250402,20251231,72000,0,0⟩,
   [⟨2023,6,24000,1600⟩,⟨2024,12,48000,3600⟩],6365,true⟩

theorem award_and_settlement_limits :
    ((Accounts.litigation (Accounts.damages 2999 true)).toOption.map (·.collectible),
     (Accounts.litigation (Accounts.damages 3000 true)).toOption.map (·.collectible),
     (Accounts.litigation twoYearAntitrust).toOption.map (·.collectible)) =
    (some 221,some 97,some 5200) := by decide +kernel

structure StateReserveFact where
  fund : Accounts.ReturnOfFund
  year : Nat
  shortfallFrom1985And1986 : Nat
  requiredContributionPaid : Nat
  deriving Repr, ToJson, FromJson

def stateReserveRows (nuclear : Bool) (q : StateReserveFact) : List Finding :=
  let k := if nuclear then Accounts.TypeOfFund.nuclear else .designated
  let m := (Accounts.assessFund q.fund).filter (·.kind == k)
  let v := m.filter (fun _ => q.year == 2025)
  [optionalAmount (v.map (·.passedFundLimit)) ++ optionalAmount (v.map (·.ownerEligibleExpenses)) ++
    reviewIf m.isNone "Verify election, limits, payments and eligible fund."] ++
    (if nuclear then [amountIf (m.isSome && q.year == 1987)
       (min q.shortfallFrom1985And1986 q.requiredContributionPaid)] else []) ++
    [optionalAmount (v.map (·.caFundTax)) ++
      instructionIf m.isSome "One §23501-rate fund levy in lieu of other taxes under Parts 10 and 11 on this income." ++
      reviewIf (m.isSome && q.year != 2025) "Check the rate for the actual year."]

def specialFundHere (n : Bool) : StateReserveFact := ⟨Accounts.fundCase n,2025,0,0⟩

structure StatePassiveAccount where
  sale : Passive.Exit
  taxableYear : Nat
  subjectTo469 : Bool
  rentalRealProperty : Bool
  realtyProfessional : Bool
  materialParticipation : Bool
  research : Nat
  targetedWages : Nat
  clinical : Nat
  housing : Nat
  deriving Repr, ToJson, FromJson

def fullReleaseCA (x : StatePassiveAccount) : Option Passive.Release := do
  guard x.subjectTo469
  match x.sale.mode with
  | .taxable .. => Passive.transfer true x.sale
  | _ => none

def passiveAccountRows (co : Bool) (q : StatePassiveAccount) : List Finding :=
  let use := q.subjectTo469
  let x := q.sale
  let r := fullReleaseCA q
  let ok := r.isSome
  let gain := x.dispositionNet-Passive.restoration x
  let totalLoss := x.currentPlusCarriedLoss+(-gain).toNat
  let other := if x.publiclyTraded then 0 else x.otherPassiveNet
  let net := (other+gain.toNat+x.priorIncomeRequiredByAntiavoidance).toNat
  let release := optionalAmount (r.map (·.nonpassiveExcess))
  let credit := fun (k : Passive.Credit) n => amountIf (use && Passive.listed true k) n
  let job := credit .targetedJobs q.targetedWages
  let clinical := credit .clinical q.clinical
  let housing := credit .housing q.housing
  (if co then [instructionIf use "Apply §469 with state modifications."] else []) ++
  [instructionIf (use && q.rentalRealProperty && q.realtyProfessional &&
     Passive.isPassive true true false q.materialParticipation) "The federal real-property professional exception is omitted.",
   amountIf use (q.research + q.clinical + q.housing + q.targetedWages),
   credit .research q.research] ++ (if co then [clinical,housing,job] else [job,clinical,housing]) ++
  [instructionIf ok "Full taxable disposition of a passive or formerly passive interest.",
   amountIf ok totalLoss,amountIf ok x.currentPlusCarriedLoss,amountIf ok (-gain).toNat] ++
   (if co then [amountIf ok net ++ release] else [amountIf ok net, release]) ++
  [amountIf (use && q.taxableYear ≥ 2020) q.housing ++
     instructionIf (use && q.taxableYear ≥ 2020 && q.housing > 0) "Remove the §469(i)(2) dollar limit on the housing credit.",
   instructionIf (q.taxableYear ≥ 2020) "Apply the new credit rule.",
   instructionIf use "Apply 1986 Act §502.",
   instructionIf (use && x.publiclyTraded && q.taxableYear ≥ 1987) "Apply the separate publicly traded partnership rules."] ++
   (if co then [instructionIf (use && x.publiclyTraded && q.taxableYear ≥ 1990)
     "Apply the 1988 amendments to §469(k)."] else [])

def rentSaleBook (related : Bool) : StatePassiveAccount :=
  let sale := Passive.caseExit (.taxable true related false)
  ⟨{sale with dispositionNet := 12000, otherPassiveNet := -7000},2025,true,true,true,true,0,0,0,32000⟩

theorem separate_passive_disposal_totals :
    (fullReleaseCA (rentSaleBook false)).map (·.nonpassiveExcess) = some 25000 ∧
    (Passive.transfer false (rentSaleBook false).sale).map (·.nonpassiveExcess) = some 18000 ∧
    fullReleaseCA (rentSaleBook true) = none := by decide +kernel
end TaxLaw.CorporateEarningsLaw
