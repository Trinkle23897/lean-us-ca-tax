import TaxLaw.GuardApplication
import TaxLaw.Publishers
import TaxLaw.CorporateReturn
namespace TaxLaw.Conditional
open Lean
def us455 : Rule := ⟨.exactlyIf,
  "the taxpayer makes an election under this section with respect to the trade or business in connection with which such income is received",
  "This section shall apply to prepaid subscription income"⟩

def ca24676 : Rule := ⟨.exactlyIf,
  "the taxpayer makes an election under this section with respect to the trade or business in connection with which such income is received",
  "This section shall apply to prepaid subscription income"⟩

def us456 : Rule := ⟨.exactlyIf,
  "the taxpayer makes an election under this section with respect to the trade or business in connection with which such income is received",
  "This section shall apply to prepaid dues income"⟩

def noCashUS : Rule := ⟨.ifTrailing,
  "in computing taxable income the cash receipts and disbursements method of accounting is used with respect to such trade or business",
  "No election may be made with respect to a trade or business"⟩

def noCashCA : Rule := ⟨.ifTrailing,
  "in computing net income the cash receipts and disbursements method of accounting is used with respect to such trade or business",
  "No election may be made with respect to a trade or business"⟩

def noCashDues : Rule := ⟨.ifTrailing,
  "in computing taxable income the cash receipts and disbursements method of accounting is used with respect to such trade or business",
  "No election may be made with respect to a trade or business"⟩

def liabilityEndUS : Rule := ⟨.ifLeading,
  "the liability described in subsection (d)(2) ends",
  "then so much of such income as was not includible in gross income under subsection (a) for preceding taxable years shall be included in gross income for the taxable year in which the liability ends"⟩

def liabilityEndCA : Rule := ⟨.ifLeading,
  "the liability described in subsection (d)(2) ends",
  "then so much of such income as was not includable in gross income under subsection (a) for preceding taxable years shall be included in gross income for the taxable year in which the liability ends"⟩

def liabilityEndDues : Rule := ⟨.ifLeading,
  "the liability described in subsection (e)(2) ends",
  "then so much of such income as was not includible in gross income under subsection (a) for preceding taxable years shall be included in gross income for the taxable year in which the liability ends"⟩

def taxpayerCeasesDues : Rule := ⟨.ifLeading,
  "the taxpayer ceases to exist",
  "then so much of such income as was not includible in gross income under subsection (a) for preceding taxable years shall be included in gross income for the taxable year in which such cessation of existence occurs"⟩

def taxpayerCeasesState : Rule := ⟨.ifLeading,
  "the taxpayer ceases to be subject to tax measured by net income imposed under Chapter 2 (commencing at Section 23101) or Chapter 3 (commencing at Section 23501) of this part",
  "then so much of such income as was not includable in gross income under subsection (a) for preceding taxable years shall be included in the measure of tax for the last year in which the taxpayer is subject to the tax measured by net income imposed under Chapter 2 or Chapter 3 of this part"⟩

def taxpayerCeasesUS : Rule := ⟨.ifLeading,
  "the taxpayer dies or ceases to exist",
  "then so much of such income as was not includible in gross income under subsection (a) for preceding taxable years shall be included in gross income for the taxable year in which such death, or such cessation of existence, occurs"⟩
end TaxLaw.Conditional
