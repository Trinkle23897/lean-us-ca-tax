import TaxLaw.ReadingInventoryFromAssets
namespace TaxLaw.AssetCharacterLaw
open Lean
-- Compare complete normalized bodies. Only the listed questions have semantics here.
inductive Code where
  | kind
  | netting
  | specialAssets
  | companyAssets
  | patents
  | related
  | ip
  | cancelled
  | brand
  | exchange
  | acreage
  | parcel
  | equipment
  | individual
  | corporate
  | realty
  | rehabilitation
  | localDates
  | soil
  | shared
  | natural
  | terrain
  | across
  | acrossCA
  | defaultCA
  | preferred
  | preferredCompany
  | foreignFund
  | foreignFirm
  | smallFirm
  | reading
  | move
  | legacy
  | event
  | exempt
  | exemptBusiness
  | discount
  | insufficient
  | belowPersonal
  | belowCorporate
  | oldMachine
  deriving DecidableEq,Repr,ToJson,FromJson
def Code.words : Code → List String
  -- US:1221
  | .kind =>
    ["For purposes of this subtitle, the term “capital asset” means property held by the taxpayer (whether or not connected with his trade or business), but does not include—",
     "stock in trade of the taxpayer or other property of a kind which would properly be included in the inventory of the taxpayer if on hand at the close of the taxable year, or property held by the taxpayer primarily for sale to customers in the ordinary course of his trade or business;",
     "property, used in his trade or business, of a character which is subject to the allowance for depreciation provided in section 167, or real property used in his trade or business;",
     "a patent, invention, model or design (whether or not patented), a secret formula or process, a copyright, a literary, musical, or artistic composition, a letter or memorandum, or similar property, held by—",
     "a taxpayer whose personal efforts created such property,",
     "in the case of a letter, memorandum, or similar property, a taxpayer for whom such property was prepared or produced, or",
     "a taxpayer in whose hands the basis of such property is determined, for purposes of determining gain from a sale or exchange, in whole or part by reference to the basis of such property in the hands of a taxpayer described in subparagraph (A) or (B);",
     "accounts or notes receivable acquired in the ordinary course of trade or business for services rendered or from the sale of property described in paragraph (1);",
     "a publication of the United States Government (including the Congressional Record) which is received from the United States Government or any agency thereof, other than by purchase at the price at which it is offered for sale to the public, and which is held by—",
     "a taxpayer who so received such publication, or",
     "a taxpayer in whose hands the basis of such publication is determined, for purposes of determining gain from a sale or exchange, in whole or in part by reference to the basis of such publication in the hands of a taxpayer described in subparagraph (A);",
     "any commodities derivative financial instrument held by a commodities derivatives dealer, unless—",
     "it is established to the satisfaction of the Secretary that such instrument has no connection to the activities of such dealer as a dealer, and",
     "such instrument is clearly identified in such dealer’s records as being described in subparagraph (A) before the close of the day on which it was acquired, originated, or entered into (or such other time as the Secretary may by regulations prescribe);",
     "any hedging transaction which is clearly identified as such before the close of the day on which it was acquired, originated, or entered into (or such other time as the Secretary may by regulations prescribe); or",
     "supplies of a type regularly used or consumed by the taxpayer in the ordinary course of a trade or business of the taxpayer.",
     "For purposes of subsection (a)(6)—",
     "The term “commodities derivatives dealer” means a person which 1 1 So in original. Probably should be “who”. regularly offers to enter into, assume, offset, assign, or terminate positions in commodities derivative financial instruments with customers in the ordinary course of a trade or business.",
     "The term “commodities derivative financial instrument” means any contract or financial instrument with respect to commodities (other than a share of stock in a corporation, a beneficial interest in a partnership or trust, a note, bond, debenture, or other evidence of indebtedness, or a section 1256 contract (as defined in section 1256(b))), the value or settlement price of which is calculated by or determined by reference to a specified index.",
     "The term “specified index” means any one or more or any combination of—",
     "a fixed rate, price, or amount, or",
     "a variable rate, price, or amount,",
     "which is based on any current, objectively determinable financial or economic information with respect to commodities which is not within the control of any of the parties to the contract or instrument and is not unique to any of the parties’ circumstances.",
     "For purposes of this section, the term “hedging transaction” means any transaction entered into by the taxpayer in the normal course of the taxpayer’s trade or business primarily—",
     "to manage risk of price changes or currency fluctuations with respect to ordinary property which is held or to be held by the taxpayer,",
     "to manage risk of interest rate or price changes or currency fluctuations with respect to borrowings made or to be made, or ordinary obligations incurred or to be incurred, by the taxpayer, or",
     "to manage such other risks as the Secretary may prescribe in regulations.",
     "Notwithstanding subsection (a)(7), the Secretary shall prescribe regulations to properly characterize any income, gain, expense, or loss arising from a transaction—",
     "which is a hedging transaction but which was not identified as such in accordance with subsection (a)(7), or",
     "which was so identified but is not a hedging transaction.",
     "At the election of the taxpayer, paragraphs (1) and (3) of subsection (a) shall not apply to musical compositions or copyrights in musical works sold or exchanged by a taxpayer described in subsection (a)(3).",
     "The Secretary shall prescribe such regulations as are appropriate to carry out the purposes of paragraph (6) and (7) of subsection (a) in the case of transactions involving related parties."]
  -- US:1231
  | .netting =>
    ["If—",
     "the section 1231 gains for any taxable year, exceed",
     "the section 1231 losses for such taxable year,",
     "such gains and losses shall be treated as long-term capital gains or long-term capital losses, as the case may be.",
     "If—",
     "the section 1231 gains for any taxable year, do not exceed",
     "the section 1231 losses for such taxable year,",
     "such gains and losses shall not be treated as gains and losses from sales or exchanges of capital assets.",
     "For purposes of this subsection—",
     "The term “section 1231 gain” means—",
     "any recognized gain on the sale or exchange of property used in the trade or business, and",
     "any recognized gain from the compulsory or involuntary conversion (as a result of destruction in whole or in part, theft or seizure, or an exercise of the power of requisition or condemnation or the threat or imminence thereof) into other property or money of—",
     "property used in the trade or business, or",
     "any capital asset which is held for more than 1 year and is held in connection with a trade or business or a transaction entered into for profit.",
     "The term “section 1231 loss” means any recognized loss from a sale or exchange or conversion described in subparagraph (A).",
     "For purposes of this subsection—",
     "In determining under this subsection whether gains exceed losses—",
     "the section 1231 gains shall be included only if and to the extent taken into account in computing gross income, and",
     "the section 1231 losses shall be included only if and to the extent taken into account in computing taxable income, except that section 1211 shall not apply.",
     "Losses (including losses not compensated for by insurance or otherwise) on the destruction, in whole or in part, theft or seizure, or requisition or condemnation of—",
     "property used in the trade or business, or",
     "capital assets which are held for more than 1 year and are held in connection with a trade or business or a transaction entered into for profit,",
     "shall be treated as losses from a compulsory or involuntary conversion.",
     "In the case of any involuntary conversion (subject to the provisions of this subsection but for this sentence) arising from fire, storm, shipwreck, or other casualty, or from theft, of any—",
     "property used in the trade or business, or",
     "any capital asset which is held for more than 1 year and is held in connection with a trade or business or a transaction entered into for profit,",
     "this subsection shall not apply to such conversion (whether resulting in gain or loss) if during the taxable year the recognized losses from such conversions exceed the recognized gains from such conversions.",
     "For purposes of this section—",
     "The term “property used in the trade or business” means property used in the trade or business, of a character which is subject to the allowance for depreciation provided in section 167, held for more than 1 year, and real property used in the trade or business, held for more than 1 year, which is not—",
     "property of a kind which would properly be includible in the inventory of the taxpayer if on hand at the close of the taxable year,",
     "property held by the taxpayer primarily for sale to customers in the ordinary course of his trade or business,",
     "a patent, invention, model or design (whether or not patented), a secret formula or process, a copyright, a literary, musical, or artistic composition, a letter or memorandum, or similar property, held by a taxpayer described in paragraph (3) of section 1221(a), or",
     "a publication of the United States Government (including the Congressional Record) which is received from the United States Government, or any agency thereof, other than by purchase at the price at which it is offered for sale to the public, and which is held by a taxpayer described in paragraph (5) of section 1221(a).",
     "Such term includes timber, coal, and iron ore with respect to which section 631 applies.",
     "Such term includes—",
     "cattle and horses, regardless of age, held by the taxpayer for draft, breeding, dairy, or sporting purposes, and held by him for 24 months or more from the date of acquisition, and",
     "other livestock, regardless of age, held by the taxpayer for draft, breeding, dairy, or sporting purposes, and held by him for 12 months or more from the date of acquisition.",
     "Such term does not include poultry.",
     "In the case of an unharvested crop on land used in the trade or business and held for more than 1 year, if the crop and the land are sold or exchanged (or compulsorily or involuntarily converted) at the same time and to the same person, the crop shall be considered as “property used in the trade or business.”",
     "The net section 1231 gain for any taxable year shall be treated as ordinary income to the extent such gain does not exceed the non-recaptured net section 1231 losses.",
     "For purposes of this subsection, the term “non-recaptured net section 1231 losses” means the excess of—",
     "the aggregate amount of the net section 1231 losses for the 5 most recent preceding taxable years, over",
     "the portion of such losses taken into account under paragraph (1) for such preceding taxable years.",
     "For purposes of this subsection, the term “net section 1231 gain” means the excess of—",
     "the section 1231 gains, over",
     "the section 1231 losses.",
     "For purposes of this subsection, the term “net section 1231 loss” means the excess of—",
     "the section 1231 losses, over",
     "the section 1231 gains.",
     "For purposes of determining the amount of the net section 1231 gain or loss for any taxable year, the rules of paragraph (4) of subsection (a) shall apply."]
  -- CA:18151.9@RTC18151.9.202523162
  | .specialAssets =>
    ["The amendments made to Sections 1221(a)(3) and 1231(b)(1)(C) of the Internal Revenue Code by Section 13314 of Public Law 115-97, relating to certain self-created property not treated as a capital asset, shall not apply."]
  -- CA:24990.9@RTC24990.9.2025231119
  | .companyAssets =>
    ["The amendments made to Sections 1221(a)(3) and 1231(b)(1)(C) of the Internal Revenue Code by Section 13314 of Public Law 115-97, relating to certain self-created property not treated as a capital asset, shall not apply."]
  -- US:1235
  | .patents =>
    ["A transfer (other than by gift, inheritance, or devise) of property consisting of all substantial rights to a patent, or an undivided interest therein which includes a part of all such rights, by any holder shall be considered the sale or exchange of a capital asset held for more than 1 year, regardless of whether or not payments in consideration of such transfer are—",
     "payable periodically over a period generally coterminous with the transferee’s use of the patent, or",
     "contingent on the productivity, use, or disposition of the property transferred.",
     "For purposes of this section, the term “holder” means—",
     "any individual whose efforts created such property, or",
     "any other individual who has acquired his interest in such property in exchange for consideration in money or money’s worth paid to such creator prior to actual reduction to practice of the invention covered by the patent, if such individual is neither—",
     "the employer of such creator, nor",
     "related to such creator (within the meaning of subsection (c)).",
     "Subsection (a) shall not apply to any transfer, directly or indirectly, between persons specified within any one of the paragraphs of section 267(b) or persons described in section 707(b); except that, in applying section 267(b) and (c) and section 707(b) for purposes of this section—",
     "the phrase “25 percent or more” shall be substituted for the phrase “more than 50 percent” each place it appears in section 267(b) or 707(b), and",
     "paragraph (4) of section 267(c) shall be treated as providing that the family of an individual shall include only his spouse, ancestors, and lineal descendants.",
     "For special rule relating to nonresident aliens, see section 871(a)."]
  -- US:1239
  | .related =>
    ["In the case of a sale or exchange of property, directly or indirectly, between related persons, any gain recognized to the transferor shall be treated as ordinary income if such property is, in the hands of the transferee, of a character which is subject to the allowance for depreciation provided in section 167.",
     "For purposes of subsection (a), the term “related persons” means—",
     "a person and all entities which are controlled entities with respect to such person,",
     "a taxpayer and any trust in which such taxpayer (or his spouse) is a beneficiary, unless such beneficiary’s interest in the trust is a remote contingent interest (within the meaning of section 318(a)(3)(B)(i)), and",
     "except in the case of a sale or exchange in satisfaction of a pecuniary bequest, an executor of an estate and a beneficiary of such estate.",
     "For purposes of this section, the term “controlled entity” means, with respect to any person—",
     "a corporation more than 50 percent of the value of the outstanding stock of which is owned (directly or indirectly) by or for such person,",
     "a partnership more than 50 percent of the capital interest or profits interest in which is owned (directly or indirectly) by or for such person, and",
     "any entity which is a related person to such person under paragraph (3), (10), (11), or (12) of section 267(b).",
     "For purposes of this section, ownership shall be determined in accordance with rules similar to the rules under section 267(c) (other than paragraph (3) thereof).",
     "For purposes of subsection (a), the term “related person” also includes—",
     "an employer and any person related to the employer (within the meaning of subsection (b)), and",
     "a welfare benefit fund (within the meaning of section 419(e)) which is controlled directly or indirectly by persons referred to in paragraph (1).",
     "For purposes of this section, a patent application shall be treated as property which, in the hands of the transferee, is of a character which is subject to the allowance for depreciation provided in section 167."]
  -- US:1249
  | .ip =>
    ["Gain from the sale or exchange of a patent, an invention, model, or design (whether or not patented), a copyright, a secret formula or process, or any other similar property right to any foreign corporation by any United States person (as defined in section 7701(a)(30)) which controls such foreign corporation shall, if such gain would (but for the provisions of this subsection) be gain from the sale or exchange of a capital asset or of property described in section 1231, be considered as ordinary income.",
     "For purposes of subsection (a), control means, with respect to any foreign corporation, the ownership, directly or indirectly, of stock possessing more than 50 percent of the total combined voting power of all classes of stock entitled to vote. For purposes of this subsection, the rules for determining ownership of stock prescribed by section 958 shall apply."]
  -- US:1241
  | .cancelled =>
    ["Amounts received by a lessee for the cancellation of a lease, or by a distributor of goods for the cancellation of a distributor’s agreement (if the distributor has a substantial capital investment in the distributorship), shall be considered as amounts received in exchange for such lease or agreement."]
  -- US:1253
  | .brand =>
    ["A transfer of a franchise, trademark, or trade name shall not be treated as a sale or exchange of a capital asset if the transferor retains any significant power, right, or continuing interest with respect to the subject matter of the franchise, trademark, or trade name.",
     "For purposes of this section—",
     "The term “franchise” includes an agreement which gives one of the parties to the agreement the right to distribute, sell, or provide goods, services, or facilities, within a specified area.",
     "The term “significant power, right, or continuing interest” includes, but is not limited to, the following rights with respect to the interest transferred:",
     "A right to disapprove any assignment of such interest, or any part thereof.",
     "A right to terminate at will.",
     "A right to prescribe the standards of quality of products used or sold, or of services furnished, and of the equipment and facilities used to promote such products or services.",
     "A right to require that the transferee sell or advertise only products or services of the transferor.",
     "A right to require that the transferee purchase substantially all of his supplies and equipment from the transferor.",
     "A right to payments contingent on the productivity, use, or disposition of the subject matter of the interest transferred, if such payments constitute a substantial element under the transfer agreement.",
     "The term “transfer” includes the renewal of a franchise, trademark, or trade name.",
     "Amounts received or accrued on account of a transfer, sale, or other disposition of a franchise, trademark, or trade name which are contingent on the productivity, use, or disposition of the franchise, trademark, or trade name transferred shall be treated as amounts received or accrued from the sale or other disposition of property which is not a capital asset.",
     "Any amount described in subparagraph (B) which is paid or incurred during the taxable year on account of a transfer, sale, or other disposition of a franchise, trademark, or trade name shall be allowed as a deduction under section 162(a) (relating to trade or business expenses).",
     "An amount is described in this subparagraph if it—",
     "is contingent on the productivity, use, or disposition of the franchise, trademark, or trade name, and",
     "is paid as part of a series of payments—",
     "which are payable not less frequently than annually throughout the entire term of the transfer agreement, and",
     "which are substantially equal in amount (or payable under a fixed formula).",
     "Any amount paid or incurred on account of a transfer, sale, or other disposition of a franchise, trademark, or trade name to which paragraph (1) does not apply shall be treated as an amount chargeable to capital account.",
     "For purposes of determining the term of a transfer agreement under this section, there shall be taken into account all renewal options (and any other period for which the parties reasonably expect the agreement to be renewed)."]
  -- US:1236
  | .exchange =>
    ["Gain by a dealer in securities from the sale or exchange of any security shall in no event be considered as gain from the sale or exchange of a capital asset unless—",
     "the security was, before the close of the day on which it was acquired (or such earlier time as the Secretary may prescribe by regulations), clearly identified in the dealer’s records as a security held for investment; and",
     "the security was not, at any time after the close of such day (or such earlier time), held by such dealer primarily for sale to customers in the ordinary course of his trade or business.",
     "Loss by a dealer in securities from the sale or exchange of any security shall, except as otherwise provided in section 582(c), (relating to bond, etc., losses of banks), in no event be considered as ordinary loss if at any time the security was clearly identified in the dealer’s records as a security held for investment.",
     "For purposes of this section, the term “security” means any share of stock in any corporation, certificate of stock or interest in any corporation, note, bond, debenture, or evidence of indebtedness, or any evidence of an interest in or right to subscribe to or purchase any of the foregoing.",
     "In the case of a floor specialist (but only with respect to acquisitions, in connection with his duties on an exchange, of stock in which the specialist is registered with the exchange), subsection (a) shall be applied—",
     "by inserting “the 7th business day following” before “the day” the first place it appears in paragraph (1) and by inserting “7th business” before “day” in paragraph (2), and",
     "by striking the parenthetical phrase in paragraph (1).",
     "The term “floor specialist” means a person who is—",
     "a member of a national securities exchange,",
     "is registered as a specialist with the exchange, and",
     "meets the requirements for specialists established by the Securities and Exchange Commission.",
     "For purposes of subsection (a), any security acquired by a dealer pursuant to an option held by such dealer may be treated as held for investment only if the dealer, before the close of the day on which the option was acquired, clearly identified the option on his records as held for investment. For purposes of the preceding sentence, the term “option” includes the right to subscribe to or purchase any security."]
  -- US:1237
  | .acreage =>
    ["Any lot or parcel which is part of a tract of real property in the hands of a taxpayer other than a C corporation shall not be deemed to be held primarily for sale to customers in the ordinary course of trade or business at the time of sale solely because of the taxpayer having subdivided such tract for purposes of sale or because of any activity incident to such subdivision or sale, if—",
     "such tract, or any lot or parcel thereof, had not previously been held by such taxpayer primarily for sale to customers in the ordinary course of trade or business (unless such tract at such previous time would have been covered by this section) and, in the same taxable year in which the sale occurs, such taxpayer does not so hold any other real property; and",
     "no substantial improvement that substantially enhances the value of the lot or parcel sold is made by the taxpayer on such tract while held by the taxpayer or is made pursuant to a contract of sale entered into between the taxpayer and the buyer. For purposes of this paragraph, an improvement shall be deemed to be made by the taxpayer if such improvement was made by—",
     "the taxpayer or members of his family (as defined in section 267(c)(4)), by a corporation controlled by the taxpayer, an S corporation which included the taxpayer as a shareholder, or by a partnership which included the taxpayer as a partner; or",
     "a lessee, but only if the improvement constitutes income to the taxpayer; or",
     "Federal, State, or local government, or political subdivision thereof, but only if the improvement constitutes an addition to basis for the taxpayer; and",
     "such lot or parcel, except in the case of real property acquired by inheritance or devise, is held by the taxpayer for a period of 5 years.",
     "If more than 5 lots or parcels contained in the same tract of real property are sold or exchanged, gain from any sale or exchange (which occurs in or after the taxable year in which the sixth lot or parcel is sold or exchanged) of any lot or parcel which comes within the provisions of paragraphs (1), (2) and (3) of subsection (a) of this section shall be deemed to be gain from the sale of property held primarily for sale to customers in the ordinary course of the trade or business to the extent of 5 percent of the selling price.",
     "For the purpose of computing gain under paragraph (1) of this subsection, expenditures incurred in connection with the sale or exchange of any lot or parcel shall neither be allowed as a deduction in computing taxable income, nor treated as reducing the amount realized on such sale or exchange; but so much of such expenditures as does not exceed the portion of gain deemed under paragraph (1) of this subsection to be gain from the sale of property held primarily for sale to customers in the ordinary course of trade or business shall be so allowed as a deduction, and the remainder, if any, shall be treated as reducing the amount realized on such sale or exchange.",
     "No improvement shall be deemed a substantial improvement for purposes of subsection (a) if the lot or parcel is held by the taxpayer for a period of 10 years and if—",
     "such improvement is the building or installation of water, sewer, or drainage facilities or roads (if such improvement would except for this paragraph constitute a substantial improvement);",
     "it is shown to the satisfaction of the Secretary that the lot or parcel, the value of which was substantially enhanced by such improvement, would not have been marketable at the prevailing local price for similar building sites without such improvement; and",
     "the taxpayer elects, in accordance with regulations prescribed by the Secretary, to make no adjustment to basis of the lot or parcel, or of any other property owned by the taxpayer, on account of the expenditures for such improvements. Such election shall not make any item deductible which would not otherwise be deductible.",
     "For purposes of this section, the term “tract of real property” means a single piece of real property, except that 2 or more pieces of real property shall be considered a tract if at any time they were contiguous in the hands of the taxpayer or if they would be contiguous except for the interposition of a road, street, railroad, stream, or similar property. If, following the sale or exchange of any lot or parcel from a tract of real property, no further sales or exchanges of any other lots or parcels from the remainder of such tract are made for a period of 5 years, such remainder shall be deemed a tract."]
  -- CA:24990.4@RTC24990.4.2000862211
  | .parcel =>
    ["For taxable years beginning on or after January 1, 1997:",
     "(a) Section 1237(a) of the Internal Revenue Code, relating to real property subdivided for sale, is modified to provide that the term “other than a corporation” in the material preceding Section 1237(a)(1) of the Internal Revenue Code shall instead mean “other than a C corporation.”",
     "(b) Section 1237(a)(2)(A) of the Internal Revenue Code, relating to real property subdivided for sale, is modified to provide that an improvement shall be deemed to be made by the taxpayer if that improvement was made by an “S corporation” that included the taxpayer as a shareholder."]
  -- US:1245
  | .equipment =>
    ["Except as otherwise provided in this section, if section 1245 property is disposed of the amount by which the lower of—",
     "the recomputed basis of the property, or",
     "in the case of a sale, exchange, or involuntary conversion, the amount realized, or",
     "in the case of any other disposition, the fair market value of such property,",
     "exceeds the adjusted basis of such property shall be treated as ordinary income. Such gain shall be recognized notwithstanding any other provision of this subtitle.",
     "For purposes of this section—",
     "The term “recomputed basis” means, with respect to any property, its adjusted basis recomputed by adding thereto all adjustments reflected in such adjusted basis on account of deductions (whether in respect of the same or other property) allowed or allowable to the taxpayer or to any other person for depreciation or amortization.",
     "For purposes of subparagraph (A), if the taxpayer can establish by adequate records or other sufficient evidence that the amount allowed for depreciation or amortization for any period was less than the amount allowable, the amount added for such period shall be the amount allowed.",
     "Any deduction allowable under section 179, 179B, 179C, 179D, 179E, 181, 190, 193, or 194 shall be treated as if it were a deduction allowable for amortization.",
     "For purposes of this section, the term “section 1245 property” means any property which is or has been property of a character subject to the allowance for depreciation provided in section 167 and is either—",
     "personal property,",
     "other property (not including a building or its structural components) but only if such other property is tangible and has an adjusted basis in which there are reflected adjustments described in paragraph (2) for a period in which such property (or other property)—",
     "was used as an integral part of manufacturing, production, or extraction or of furnishing transportation, communications, electrical energy, gas, water, or sewage disposal services,",
     "constituted a research facility used in connection with any of the activities referred to in clause (i), or",
     "constituted a facility used in connection with any of the activities referred to in clause (i) for the bulk storage of fungible commodities (including commodities in a liquid or gaseous state),",
     "so much of any real property (other than any property described in subparagraph (B)) which has an adjusted basis in which there are reflected adjustments for amortization under section 169, 179, 179B, 179C, 179D, 179E, 188 (as in effect before its repeal by the Revenue Reconciliation Act of 1990), 190, 193, or 194 1 1 So in original. Probably should be followed by a comma.",
     "a single purpose agricultural or horticultural structure (as defined in section 168(i)(13)),",
     "a storage facility (not including a building or its structural components) used in connection with the distribution of petroleum or any primary product of petroleum,",
     "any railroad grading or tunnel bore (as defined in section 168(e)(4)), or",
     "any qualified production property (as defined in section 168(n)(2)).",
     "Subsection (a) shall not apply to a disposition by gift.",
     "Except as provided in section 691 (relating to income in respect of a decedent), subsection (a) shall not apply to a transfer at death.",
     "If the basis of property in the hands of a transferee is determined by reference to its basis in the hands of the transferor by reason of the application of section 332, 351, 361, 721, or 731, then the amount of gain taken into account by the transferor under subsection (a)(1) shall not exceed the amount of gain recognized to the transferor on the transfer of such property (determined without regard to this section). Except as provided in paragraph (6), this paragraph shall not apply to a disposition to an organization (other than a cooperative described in section 521) which is exempt from the tax imposed by this chapter.",
     "If property is disposed of and gain (determined without regard to this section) is not recognized in whole or in part under section 1031 or 1033, then the amount of gain taken into account by the transferor under subsection (a)(1) shall not exceed the sum of—",
     "the amount of gain recognized on such disposition (determined without regard to this section), plus",
     "the fair market value of property acquired which is not section 1245 property and which is not taken into account under subparagraph (A).",
     "For purposes of this section, the basis of section 1245 property distributed by a partnership to a partner shall be deemed to be determined by reference to the adjusted basis of such property to the partnership.",
     "In the case of any property described in subparagraph (A), for purposes of computing the recomputed basis of such property the amount of the adjustments added back for periods before the distribution by the partnership shall be—",
     "the amount of the gain to which subsection (a) would have applied if such property had been sold by the partnership immediately before the distribution at its fair market value at such time, reduced by",
     "the amount of such gain to which section 751(b) applied.",
     "The second sentence of paragraph (3) shall not apply to a disposition of section 1245 property to an organization described in section 511(a)(2) or 511(b)(2) if, immediately after such disposition, such organization uses such property in an unrelated trade or business (as defined in section 513).",
     "If any property with respect to the disposition of which gain is not recognized by reason of subparagraph (A) ceases to be used in an unrelated trade or business of the organization acquiring such property, such organization shall be treated for purposes of this section as having disposed of such property on the date of such cessation.",
     "In determining, under subsection (a)(2), the recomputed basis of property with respect to which a deduction under section 194 was allowed for any taxable year, the taxpayer shall not take into account adjustments under section 194 to the extent such adjustments are attributable to the amortizable basis of the taxpayer acquired before the 10th taxable year preceding the taxable year in which gain with respect to the property is recognized.",
     "If a taxpayer disposes of more than 1 amortizable section 197 intangible (as defined in section 197(c)) in a transaction or a series of related transactions, all such amortizable 197 intangibles shall be treated as 1 section 1245 property for purposes of this section.",
     "Subparagraph (A) shall not apply to any amortizable section 197 intangible (as so defined) with respect to which the adjusted basis exceeds the fair market value.",
     "The Secretary shall prescribe such regulations as he may deem necessary to provide for adjustments to the basis of property to reflect gain recognized under subsection (a).",
     "This section shall apply notwithstanding any other provision of this subtitle."]
  -- CA:18165@RTC18165.20101440
  | .individual =>
    ["(a) Section 1245(a)(2)(C) of the Internal Revenue Code, relating to certain deductions treated as amortization, is modified to also refer to Sections 17252.5, 17265, and 17266.",
     "(b) Section 1245(b)(8) of the Internal Revenue Code, relating to disposition of amortizable Section 197 intangibles, shall apply to dispositions of property on or after January 1, 2010."]
  -- CA:24990.6@RTC24990.6.20101483
  | .corporate =>
    ["(a) Section 1245(a)(2)(C) of the Internal Revenue Code, relating to certain deductions treated as amortization, is modified to also refer to Sections 24356.2, 24356.3, and 24356.4.",
     "(b) Section 1245(b)(8) of the Internal Revenue Code, relating to disposition of amortizable Section 197 intangibles, shall apply to dispositions of property on or after January 1, 2010."]
  -- US:1250
  | .realty =>
    ["Except as otherwise provided in this section—",
     "If section 1250 property is disposed of after December 31, 1975 , then the applicable percentage of the lower of—",
     "that portion of the additional depreciation (as defined in subsection (b)(1) or (4)) attributable to periods after December 31, 1975 , in respect of the property, or",
     "the excess of the amount realized (in the case of a sale, exchange, or involuntary conversion), or the fair market value of such property (in the case of any other disposition), over the adjusted basis of such property,",
     "shall be treated as gain which is ordinary income. Such gain shall be recognized notwithstanding any other provision of this subtitle.",
     "For purposes of subparagraph (A), the term “applicable percentage” means—",
     "in the case of section 1250 property with respect to which a mortgage is insured under section 221(d)(3) or 236 of the National Housing Act, or housing financed or assisted by direct loan or tax abatement under similar provisions of State or local laws and with respect to which the owner is subject to the restrictions described in section 1039(b)(1)(B) (as in effect on the day before the date of the enactment of the Revenue Reconciliation Act of 1990), 100 percent minus 1 percentage point for each full month the property was held after the date the property was held 100 full months;",
     "in the case of dwelling units which, on the average, were held for occupancy by families or individuals eligible to receive subsidies under section 8 of the United States Housing Act of 1937, as amended, or under the provisions of State or local law authorizing similar levels of subsidy for lower-income families, 100 percent minus 1 percentage point for each full month the property was held after the date the property was held 100 full months;",
     "in the case of section 1250 property with respect to which a depreciation deduction for rehabilitation expenditures was allowed under section 167(k), 100 percent minus 1 percentage point for each full month in excess of 100 full months after the date on which such property was placed in service;",
     "in the case of section 1250 property with respect to which a loan is made or insured under title V of the Housing Act of 1949, 100 percent minus 1 percentage point for each full month the property was held after the date the property was held 100 full months; and",
     "in the case of all other section 1250 property, 100 percent.",
     "In the case of a building (or a portion of a building devoted to dwelling units), if, on the average, 85 percent or more of the dwelling units contained in such building (or portion thereof) are units described in clause (ii), such building (or portion thereof) shall be treated as property described in clause (ii). Clauses (i), (ii), and (iv) shall not apply with respect to the additional depreciation described in subsection (b)(4) which was allowed under section 167(k).",
     "If section 1250 property is disposed of after December 31, 1969 , and the amount determined under paragraph (1)(A)(ii) exceeds the amount determined under paragraph (1)(A)(i), then the applicable percentage of the lower of—",
     "that portion of the additional depreciation attributable to periods after December 31, 1969 , and before January 1, 1976 , in respect of the property, or",
     "the excess of the amount determined under paragraph (1)(A)(ii) over the amount determined under paragraph (1)(A)(i),",
     "shall also be treated as gain which is ordinary income. Such gain shall be recognized notwithstanding any other provision of this subtitle.",
     "For purposes of subparagraph (A), the term “applicable percentage” means—",
     "in the case of section 1250 property disposed of pursuant to a written contract which was, on July 24, 1969 , and at all times thereafter, binding on the owner of the property, 100 percent minus 1 percentage point for each full month the property was held after the date the property was held 20 full months;",
     "in the case of section 1250 property with respect to which a mortgage is insured under section 221(d)(3) or 236 of the National Housing Act, or housing financed or assisted by direct loan or tax abatement under similar provisions of State or local laws, and with respect to which the owner is subject to the restrictions described in section 1039(b)(1)(B) (as in effect on the day before the date of the enactment of the Revenue Reconciliation Act of 1990), 100 percent minus 1 percentage point for each full month the property was held after the date the property was held 20 full months;",
     "in the case of residential rental property (as defined in section 167(j)(2)(B)) other than that covered by clauses (i) and (ii), 100 percent minus 1 percentage point for each full month the property was held after the date the property was held 100 full months;",
     "in the case of section 1250 property with respect to which a depreciation deduction for rehabilitation expenditures was allowed under section 167(k), 100 percent minus 1 percentage point for each full month in excess of 100 full months after the date on which such property was placed in service; and",
     "in the case of all other section 1250 property, 100 percent.",
     "Clauses (i), (ii), and (iii) shall not apply with respect to the additional depreciation described in subsection (b)(4).",
     "If section 1250 property is disposed of after December 31, 1963 , and the amount determined under paragraph (1)(A)(ii) exceeds the sum of the amounts determined under paragraphs (1)(A)(i) and (2)(A)(i), then the applicable percentage of the lower of—",
     "that portion of the additional depreciation attributable to periods before January 1, 1970 , in respect of the property, or",
     "the excess of the amount determined under paragraph (1)(A)(ii) over the sum of the amounts determined under paragraphs (1)(A)(i) and (2)(A)(i),",
     "shall also be treated as gain which is ordinary income. Such gain shall be recognized notwithstanding any other provision of this subtitle.",
     "For purposes of subparagraph (A), the term “applicable percentage” means 100 percent minus 1 percentage point for each full month the property was held after the date on which the property was held for 20 full months.",
     "For purposes of this subsection, any reference to section 167(k) or 167(j)(2)(B) shall be treated as a reference to such section as in effect on the day before the date of the enactment of the Revenue Reconciliation Act of 1990.",
     "For reduction in the case of corporations on capital gain treatment under this section, see section 291(a)(1).",
     "For purposes of this section—",
     "The term “additional depreciation” means, in the case of any property, the depreciation adjustments in respect of such property; except that, in the case of property held more than one year, it means such adjustments only to the extent that they exceed the amount of the depreciation adjustments which would have resulted if such adjustments had been determined for each taxable year under the straight line method of adjustment.",
     "In the case of a lessee, in determining the depreciation adjustments which would have resulted in respect of any building erected (or other improvement made) on the leased property, or in respect of any cost of acquiring the lease, the lease period shall be treated as including all renewal periods. For purposes of the preceding sentence—",
     "the term “renewal period” means any period for which the lease may be renewed, extended, or continued pursuant to an option exercisable by the lessee, but",
     "the inclusion of renewal periods shall not extend the period taken into account by more than ⅔ of the period on the basis of which the depreciation adjustments were allowed.",
     "The term “depreciation adjustments” means, in respect of any property, all adjustments attributable to periods after December 31, 1963 , reflected in the adjusted basis of such property on account of deductions (whether in respect of the same or other property) allowed or allowable to the taxpayer or to any other person for exhaustion, wear and tear, obsolescence, or amortization (other than amortization under section 168 (as in effect before its repeal by the Tax Reform Act of 1976), 169, 185 (as in effect before its repeal by the Tax Reform Act of 1986), 188 (as in effect before its repeal by the Revenue Reconciliation Act of 1990), 190, or 193). For purposes of the preceding sentence, if the taxpayer can establish by adequate records or other sufficient evidence that the amount allowed as a deduction for any period was less than the amount allowable, the amount taken into account for such period shall be the amount allowed.",
     "The term “additional depreciation” also means, in the case of section 1250 property with respect to which a depreciation or amortization deduction for rehabilitation expenditures was allowed under section 167(k) (as in effect on the day before the date of the enactment of the Revenue Reconciliation Act of 1990) or 191 (as in effect before its repeal by the Economic Recovery Tax Act of 1981), the depreciation or amortization adjustments allowed under such section to the extent attributable to such property, except that, in the case of such property held for more than one year after the rehabilitation expenditures so allowed were incurred, it means such adjustments only to the extent that they exceed the amount of the depreciation adjustments which would have resulted if such adjustments had been determined under the straight line method of adjustment without regard to the useful life permitted under section 167(k) (as in effect on the day before the date of the enactment of the Revenue Reconciliation Act of 1990) or 191 (as in effect before its repeal by the Economic Recovery Tax Act of 1981).",
     "For purposes of paragraph (1), the depreciation adjustments which would have resulted for any taxable year under the straight line method shall be determined—",
     "in the case of property to which section 168 applies, by determining the adjustments which would have resulted for such year if the taxpayer had elected the straight line method for such year using the recovery period applicable to such property, and",
     "in the case any property to which section 168 does not apply, if a useful life (or salvage value) was used in determining the amount allowable as a deduction for any taxable year, by using such life (or value).",
     "For purposes of this section, the term “section 1250 property” means any real property (other than section 1245 property, as defined in section 1245(a)(3)) which is or has been property of a character subject to the allowance for depreciation provided in section 167.",
     "Subsection (a) shall not apply to a disposition by gift.",
     "Except as provided in section 691 (relating to income in respect of a decedent), subsection (a) shall not apply to a transfer at death.",
     "If the basis of property in the hands of a transferee is determined by reference to its basis in the hands of the transferor by reason of the application of section 332, 351, 361, 721, or 731, then the amount of gain taken into account by the transferor under subsection (a) shall not exceed the amount of gain recognized to the transferor on the transfer of such property (determined without regard to this section). Except as provided in paragraph (6), this paragraph shall not apply to a disposition to an organization (other than a cooperative described in section 521) which is exempt from the tax imposed by this chapter.",
     "If property is disposed of and gain (determined without regard to this section) is not recognized in whole or in part under section 1031 or 1033, then the amount of gain taken into account by the transferor under subsection (a) shall not exceed the greater of the following:",
     "the amount of gain recognized on the disposition (determined without regard to this section), increased as provided in subparagraph (B), or",
     "the amount determined under subparagraph (C).",
     "With respect to any transaction, the increase provided by this subparagraph is the amount equal to the fair market value of any stock purchased in a corporation which (but for this paragraph) would result in nonrecognition of gain under section 1033(a)(2)(A).",
     "With respect to any transaction, the amount determined under this subparagraph shall be the excess of—",
     "the amount of gain which would (but for this paragraph) be taken into account under subsection (a), over",
     "the fair market value (or cost in the case of a transaction described in section 1033(a)(2)) of the section 1250 property acquired in the transaction.",
     "In the case of property purchased by the taxpayer in a transaction described in section 1033(a)(2), in applying section 1033(b)(2), such sentence 1 1 See References in Text note below. shall be applied—",
     "first solely to section 1250 properties and to the amount of gain not taken into account under subsection (a) by reason of this paragraph, and",
     "then to all purchased properties to which such sentence applies and to the remaining gain not recognized on the transaction as if the cost of the section 1250 properties were the basis of such properties computed under clause (i).",
     "In the case of property acquired in any other transaction to which this paragraph applies, rules consistent with the preceding sentence shall be applied under regulations prescribed by the Secretary.",
     "In the case of any transaction described in section 1031 or 1033, the additional depreciation in respect of the section 1250 property acquired which is attributable to the section 1250 property disposed of shall be an amount equal to the amount of the gain which was not taken into account under subsection (a) by reason of the application of this paragraph.",
     "For purposes of this section, the basis of section 1250 property distributed by a partnership to a partner shall be deemed to be determined by reference to the adjusted basis of such property to the partnership.",
     "In respect of any property described in subparagraph (A), the additional depreciation attributable to periods before the distribution by the partnership shall be—",
     "the amount of the gain to which subsection (a) would have applied if such property had been sold by the partnership immediately before the distribution at its fair market value at such time and the applicable percentage for the property had been 100 percent, reduced by",
     "if section 751(b) applied to any part of such gain, the amount of such gain to which section 751(b) would have applied if the applicable percentage for the property had been 100 percent.",
     "The second sentence of paragraph (3) shall not apply to a disposition of section 1250 property to an organization described in section 511(a)(2) or 511(b)(2) if, immediately after such disposition, such organization uses such property in an unrelated trade or business (as defined in section 513).",
     "If any property with respect to the disposition of which gain is not recognized by reason of subparagraph (A) ceases to be used in an unrelated trade or business of the organization acquiring such property, such organization shall be treated for purposes of this section as having disposed of such property on the date of such cessation.",
     "If any section 1250 property is disposed of by the taxpayer pursuant to a bid for such property at foreclosure or by operation of an agreement or of process of law after there was a default on indebtedness which such property secured, the applicable percentage referred to in paragraph (1)(B), (2)(B), or (3)(B) of subsection (a), as the case may be, shall be determined as if the taxpayer ceased to hold such property on the date of the beginning of the proceedings pursuant to which the disposition occurred, or, in the event there are no proceedings, such percentage shall be determined as if the taxpayer ceased to hold such property on the date, determined under regulations prescribed by the Secretary, on which such operation of an agreement or process of law, pursuant to which the disposition occurred, began.",
     "For purposes of determining the applicable percentage under this section, the provisions of section 1223 shall not apply, and the holding period of section 1250 property shall be determined under the following rules:",
     "The holding period of section 1250 property shall be deemed to begin—",
     "in the case of property acquired by the taxpayer, on the day after the date of acquisition, or",
     "in the case of property constructed, reconstructed, or erected by the taxpayer, on the first day of the month during which the property is placed in service.",
     "If the basis of property acquired in a transaction described in paragraph (1), (2), or (3) of subsection (d) is determined by reference to its basis in the hands of the transferor, then the holding period of the property in the hands of the transferee shall include the holding period of the property in the hands of the transferor.",
     "If, in the case of a disposition of section 1250 property, the property is treated as consisting of more than one element by reason of paragraph (3), then the amount taken into account under subsection (a) in respect of such section 1250 property as ordinary income shall be the sum of the amounts determined under paragraph (2).",
     "For purposes of paragraph (1), the amount taken into account for any element shall be the sum of a series of amounts determined for the periods set forth in subsection (a), with the amount for any such period being determined by multiplying—",
     "the amount which bears the same ratio to the lower of the amounts specified in clause (i) or (ii) of subsection (a)(1)(A), in clause (i) or (ii) of subsection (a)(2)(A), or in clause (i) or (ii) of subsection (a)(3)(A), as the case may be, for the section 1250 property as the additional depreciation for such element attributable to such period bears to the sum of the additional depreciation for all elements attributable to such period, by",
     "the applicable percentage for such element for such period.",
     "For purposes of this paragraph, determinations with respect to any element shall be made as if it were a separate property.",
     "In applying this subsection in the case of any section 1250 property, there shall be treated as a separate element—",
     "each separate improvement,",
     "if, before completion of section 1250 property, units thereof (as distinguished from improvements) were placed in service, each such unit of section 1250 property, and",
     "the remaining property which is not taken into account under subparagraphs (A) and (B).",
     "For purposes of this subsection—",
     "The term “separate improvement” means each improvement added during the 36–month period ending on the last day of any taxable year to the capital account for the property, but only if the sum of the amounts added to such account during such period exceeds the greatest of—",
     "25 percent of the adjusted basis of the property,",
     "10 percent of the adjusted basis of the property, determined without regard to the adjustments provided in paragraphs (2) and (3) of section 1016(a), or",
     "$5,000.",
     "For purposes of clauses (i) and (ii), the adjusted basis of the property shall be determined as of the beginning of the first day of such 36–month period, or of the holding period of the property (within the meaning of subsection (e)), whichever is the later.",
     "Improvements in any taxable year shall be taken into account for purposes of subparagraph (A) only if the sum of the amounts added to the capital account for the property for such taxable year exceeds the greater of—",
     "$2,000, or",
     "one percent of the adjusted basis referred to in subparagraph (A)(ii), determined, however, as of the beginning of such taxable year.",
     "For purposes of this section, if the amount added to the capital account for any separate improvement does not exceed the greater of clause (i) or (ii), such improvement shall be treated as placed in service on the first day, of a calendar month, which is closest to the middle of the taxable year.",
     "The term “improvement” means, in the case of any section 1250 property, any addition to capital account for such property after the initial acquisition or after completion of the property.",
     "The Secretary shall prescribe such regulations as he may deem necessary to provide for adjustments to the basis of property to reflect gain recognized under subsection (a).",
     "This section shall apply notwithstanding any other provision of this subtitle."]
  -- CA:18171@RTC18171.200318525
  | .rehabilitation =>
    ["Section 1250(b) of the Internal Revenue Code, relating to additional depreciation, is modified as follows:",
     "(a) “Depreciation adjustments,” as defined in Section 1250(b)(3) of the Internal Revenue Code, do not include the following:",
     "(1) For taxable years beginning on or after January 1, 1983, amortization under Section 17251 or under Section 188 of the Internal Revenue Code.",
     "(2) For taxable years beginning prior to January 1, 1983, amortization under former Section 17226, relating to pollution control facilities, or former Section 17227, relating to trademarks.",
     "(b) “Additional depreciation,” as defined in Section 1250(b)(4) of the Internal Revenue Code, includes the following:",
     "(1) For taxable years beginning on or after January 1, 1983, amortization under Section 167(k) of the Internal Revenue Code.",
     "(2) For taxable years beginning before January 1, 1983, amortization under former Section 17211.7, relating to low-income rental housing, or former Section 17228.5, relating to certified historic structures."]
  -- CA:18171.5@RTC18171.5.200318526
  | .localDates =>
    ["Section 1250(a) of the Internal Revenue Code is modified as follows:",
     "(a) The date “December 31, 1970” is substituted for “July 24, 1969,” and “December 31, 1969.”",
     "(b) The date “January 1, 1971” is substituted for “January 1, 1970.”",
     "(c) The date “December 31, 1976” is substituted for “December 31, 1975.”",
     "(d) The date “January 1, 1977” is substituted for “January 1, 1976.”"]
  -- US:1252
  | .soil =>
    ["Except as otherwise provided in this section, if farm land which the taxpayer has held for less than 10 years is disposed of, the lower of—",
     "the applicable percentage of the aggregate of the deductions allowed under section 175 (relating to soil and water conservation expenditures) for expenditures made by the taxpayer with respect to the farm land or",
     "the excess of—",
     "the amount realized (in the case of a sale, exchange, or involuntary conversion), or the fair market value of the farm land (in the case of any other disposition), over",
     "the adjusted basis of such land,",
     "shall be treated as ordinary income. Such gain shall be recognized notwithstanding any other provision of this subtitle.",
     "For purposes of this section, the term “farm land” means any land with respect to which deductions have been allowed under section 175 (relating to soil and water conservation expenditures).",
     "For purposes of this section— If the farm land is disposed of— The applicable percentage is— Within 5 years after the date it was acquired 100 percent. Within the sixth year after it was acquired 80 percent. Within the seventh year after it was acquired 60 percent. Within the eighth year after it was acquired 40 percent. Within the ninth year after it was acquired 20 percent. 10 years or more years after it was acquired 0 percent.",
     "Under regulations prescribed by the Secretary, rules similar to the rules of section 1245 shall be applied for purposes of this section."]
  -- US:1255
  | .shared =>
    ["Except as otherwise provided in this section, if section 126 property is disposed of, the lower of—",
     "the applicable percentage of the aggregate payments, with respect to such property, excluded from gross income under section 126, or",
     "the excess of—",
     "the amount realized (in the case of a sale, exchange, or involuntary conversion), or the fair market value of such section 126 property (in the case of any other disposition), over",
     "the adjusted basis of such property,",
     "shall be treated as ordinary income. Such gain shall be recognized notwithstanding any other provision of this subtitle, except that this section shall not apply to the extent such gain is recognized as ordinary income under any other provision of this part.",
     "For purposes of this section, “section 126 property” means any property acquired, improved, or otherwise modified by the application of payments excluded from gross income under section 126.",
     "For purposes of this section, if section 126 property is disposed of less than 10 years after the date of receipt of payments excluded from gross income under section 126, the applicable percentage is 100 percent. If section 126 property is disposed of more than 10 years after such date, the applicable percentage is 100 percent reduced (but not below zero) by 10 percent for each year or part thereof in excess of 10 years such property was held after the date of receipt of the payments.",
     "Under regulations prescribed by the Secretary—",
     "rules similar to the rules applicable under section 1245 shall be applied for purposes of this section, and",
     "for purposes of sections 170(e) and 751(c), amounts treated as ordinary income under this section shall be treated in the same manner as amounts treated as ordinary income under section 1245."]
  -- US:1254
  | .natural =>
    ["If any section 1254 property is disposed of, the lesser of—",
     "the aggregate amount of—",
     "expenditures which have been deducted by the taxpayer or any person under section 263, 616, or 617 with respect to such property and which, but for such deduction, would have been included in the adjusted basis of such property, and",
     "the deductions for depletion under section 611 which reduced the adjusted basis of such property, or",
     "the excess of—",
     "in the case of—",
     "a sale, exchange, or involuntary conversion, the amount realized, or",
     "in the case of any other disposition, the fair market value of such property, over",
     "the adjusted basis of such property,",
     "shall be treated as gain which is ordinary income. Such gain shall be recognized notwithstanding any other provision of this subtitle.",
     "For purposes of paragraph (1)—",
     "In the case of the disposition of a portion of section 1254 property (other than an undivided interest), the entire amount of the aggregate expenditures or deductions described in paragraph (1)(A) with respect to such property shall be treated as allocable to such portion to the extent of the amount of the gain to which paragraph (1) applies.",
     "In the case of the disposition of an undivided interest in a section 1254 property (or a portion thereof), a proportionate part of the expenditures or deductions described in paragraph (1)(A) with respect to such property shall be treated as allocable to such undivided interest to the extent of the amount of the gain to which paragraph (1) applies.",
     "This paragraph shall not apply to any expenditures to the extent the taxpayer establishes to the satisfaction of the Secretary that such expenditures do not relate to the portion (or interest therein) disposed of.",
     "The term “section 1254 property” means any property (within the meaning of section 614) if—",
     "any expenditures described in paragraph (1)(A) are properly chargeable to such property, or",
     "the adjusted basis of such property includes adjustments for deductions for depletion under section 611.",
     "The amount of the expenditures referred to in paragraph (1)(A)(i) shall be properly adjusted for amounts included in gross income under section 617(b)(1)(A).",
     "Under regulations prescribed by the Secretary—",
     "rules similar to the rule of subsection (g) of section 617 and to the rules of subsections (b) and (c) of section 1245 shall be applied for purposes of this section; and",
     "in the case of the sale or exchange of stock in an S corporation, rules similar to the rules of section 751 shall be applied to that portion of the excess of the amount realized over the adjusted basis of the stock which is attributable to expenditures referred to in subsection (a)(1)(A) of this section."]
  -- US:1257
  | .terrain =>
    ["Any gain on the disposition of converted wetland or highly erodible cropland shall be treated as ordinary income. Such gain shall be recognized notwithstanding any other provision of this subtitle, except that this section shall not apply to the extent such gain is recognized as ordinary income under any other provision of this part.",
     "Any loss recognized on the disposition of converted wetland or highly erodible cropland shall be treated as a long-term capital loss.",
     "For purposes of this section—",
     "The term “converted wetland” means any converted wetland (as defined in section 1201(a)(7) of the Food Security Act of 1985 ( 16 U.S.C. 3801(7) )) held—",
     "by the person whose activities resulted in such land being converted wetland, or",
     "by any other person who at any time used such land for farming purposes.",
     "The term “highly erodible cropland” means any highly erodible cropland (as defined in section 1201(a)(10) of the Food Security Act of 1985 ( 16 U.S.C. 3801(10) )), if at any time the taxpayer used such land for farming purposes (other than the grazing of animals).",
     "If any land is converted wetland or highly erodible cropland in the hands of any person, such land shall be treated as converted wetland or highly erodible cropland in the hands of any other person whose adjusted basis in such land is determined (in whole or in part) by reference to the adjusted basis of such land in the hands of such person.",
     "Under regulations prescribed by the Secretary, rules similar to the rules applicable under section 1245 shall apply for purposes of subsection (a). For purposes of sections 170(e) and 751(c), amounts treated as ordinary income under subsection (a) shall be treated in the same manner as amounts treated as ordinary income under section 1245."]
  -- US:1248
  | .across =>
    ["If—",
     "a United States person sells or exchanges stock in a foreign corporation, and",
     "such person owns, within the meaning of section 958(a), or is considered as owning by applying the rules of ownership of section 958(b), 10 percent or more of the total combined voting power of all classes of stock entitled to vote of such foreign corporation at any time during the 5-year period ending on the date of the sale or exchange when such foreign corporation was a controlled foreign corporation (as defined in section 957),",
     "then the gain recognized on the sale or exchange of such stock shall be included in the gross income of such person as a dividend, to the extent of the earnings and profits of the foreign corporation attributable (under regulations prescribed by the Secretary) to such stock which were accumulated in taxable years of such foreign corporation beginning after December 31, 1962 , and during the period or periods the stock sold or exchanged was held by such person while such foreign corporation was a controlled foreign corporation. For purposes of this section, a United States person shall be treated as having sold or exchanged any stock if, under any provision of this subtitle, such person is treated as realizing gain from the sale or exchange of such stock.",
     "In the case of an individual, if the stock sold or exchanged is a capital asset (within the meaning of section 1221) and has been held for more than 1 year, the tax attributable to an amount included in gross income as a dividend under subsection (a) shall not be greater than a tax equal to the sum of—",
     "a pro rata share of the excess of—",
     "the taxes that would have been paid by the foreign corporation with respect to its income had it been taxed under this chapter as a domestic corporation (but without allowance for deduction of, or credit for, taxes described in subparagraph (B)), for the period or periods the stock sold or exchanged was held by the United States person in taxable years beginning after December 31, 1962 , while the foreign corporation was a controlled foreign corporation, adjusted for distributions and amounts previously included in gross income of a United States shareholder under section 951, over",
     "the income, war profits, or excess profits taxes paid by the foreign corporation with respect to such income; and",
     "an amount equal to the tax that would result by including in gross income, as gain from the sale or exchange of a capital asset held for more than 1 year, an amount equal to the excess of (A) the amount included in gross income as a dividend under subsection (a), over (B) the amount determined under paragraph (1).",
     "Except as provided in section 312(k)(4), for purposes of this section, the earnings and profits of any foreign corporation for any taxable year shall be determined according to rules substantially similar to those applicable to domestic corporations, under regulations prescribed by the Secretary.",
     "If—",
     "subsection (a) or (f) applies to a sale, exchange, or distribution by a United States person of stock of a foreign corporation and, by reason of the ownership of the stock sold or exchanged, such person owned within the meaning of section 958(a)(2) stock of any other foreign corporation; and",
     "such person owned, within the meaning of section 958(a), or was considered as owning by applying the rules of ownership of section 958(b), 10 percent or more of the total combined voting power of all classes of stock entitled to vote of such other foreign corporation at any time during the 5-year period ending on the date of the sale or exchange when such other foreign corporation was a controlled foreign corporation (as defined in section 957),",
     "then, for purposes of this section, the earnings and profits of the foreign corporation the stock of which is sold or exchanged which are attributable to the stock sold or exchanged shall be deemed to include the earnings and profits of such other foreign corporation which—",
     "are attributable (under regulations prescribed by the Secretary) to the stock of such other foreign corporation which such person owned within the meaning of section 958(a)(2) (by reason of his ownership within the meaning of section 958(a)(1)(A) of the stock sold or exchanged) on the date of such sale or exchange (or on the date of any sale or exchange of the stock of such other foreign corporation occurring during the 5-year period ending on the date of the sale or exchange of the stock of such foreign corporation, to the extent not otherwise taken into account under this section but not in excess of the fair market value of the stock of such other foreign corporation sold or exchanged over the basis of such stock (for determining gain) in the hands of the transferor); and",
     "were accumulated in taxable years of such other corporation beginning after December 31, 1962 , and during the period or periods—",
     "such other corporation was a controlled foreign corporation, and",
     "such person owned within the meaning of section 958(a) the stock of such other foreign corporation.",
     "For purposes of this section, the following amounts shall be excluded, with respect to any United States person, from the earnings and profits of a foreign corporation:",
     "Earnings and profits of the foreign corporation attributable to any amount previously included in the gross income of such person under section 951, with respect to the stock sold or exchanged, but only to the extent the inclusion of such amount did not result in an exclusion of an amount from gross income under section 959.",
     "",
     "Earnings and profits of a foreign corporation which were accumulated during any taxable year beginning before January 1, 1976 , while such corporation was a less developed country corporation under section 902(d) as in effect before the enactment of the Tax Reduction Act of 1975.",
     "Any item includible in gross income of the foreign corporation under this chapter—",
     "for any taxable year beginning before January 1, 1967 , as income derived from sources within the United States of a foreign corporation engaged in trade or business within the United States, or",
     "for any taxable year beginning after December 31, 1966 , as income effectively connected with the conduct by such corporation of a trade or business within the United States.",
     "This paragraph shall not apply with respect to any item which is exempt from taxation (or is subject to a reduced rate of tax) pursuant to a treaty obligation of the United States.",
     "Earnings and profits of the foreign corporation attributable to foreign trade income of a FSC (as defined in section 922) other than foreign trade income which—",
     "is section 923(a)(2) non-exempt income (within the meaning of section 927(d)(6)), or",
     "would not (but for section 923(a)(4)) be treated as exempt foreign trade income.",
     "For purposes of the preceding sentence, the terms “foreign trade income” and “exempt foreign trade income” have the respective meanings given such terms by section 923. Any reference in this paragraph to section 922, 923, or 927 shall be treated as a reference to such section as in effect before its repeal by the FSC Repeal and Extraterritorial Income Exclusion Act of 2000.",
     "Earnings and profits of the foreign corporation attributable to any amount previously included in the gross income of such person under section 1293 with respect to the stock sold or exchanged, but only to the extent the inclusion of such amount did not result in an exclusion of an amount under section 1293(c).",
     "Except as provided in regulations prescribed by the Secretary, if—",
     "a United States person sells or exchanges stock of a domestic corporation, and",
     "such domestic corporation was formed or availed of principally for the holding, directly or indirectly, of stock of one or more foreign corporations,",
     "such sale or exchange shall, for purposes of this section, be treated as a sale or exchange of the stock of the foreign corporation or corporations held by the domestic corporation.",
     "Except as provided in regulations prescribed by the Secretary—",
     "If—",
     "a domestic corporation satisfies the stock ownership requirements of subsection (a)(2) with respect to a foreign corporation, and",
     "such domestic corporation distributes stock of such foreign corporation in a distribution to which section 311(a), 337, 355(c)(1), or 361(c)(1) applies,",
     "then, notwithstanding any other provision of this subtitle, an amount equal to the excess of the fair market value of such stock over its adjusted basis in the hands of the domestic corporation shall be included in the gross income of the domestic corporation as a dividend to the extent of the earnings and profits of the foreign corporation attributable (under regulations prescribed by the Secretary) to such stock which were accumulated in taxable years of such foreign corporation beginning after December 31, 1962 , and during the period or periods the stock was held by such domestic corporation while such foreign corporation was a controlled foreign corporation. For purposes of subsections (c)(2), (d), and (h), a distribution of stock to which this subsection applies shall be treated as a sale of stock to which subsection (a) applies.",
     "In the case of any distribution of stock of a foreign corporation, paragraph (1) shall not apply if such distribution is to a domestic corporation—",
     "which is treated under this section as holding such stock for the period for which the stock was held by the distributing corporation, and",
     "which, immediately after the distribution, satisfies the stock ownership requirements of subsection (a)(2) with respect to such foreign corporation.",
     "To the extent that earnings and profits are taken into account under this subsection, they shall be excluded and not taken into account for purposes of subsection (e).",
     "This section shall not apply to—",
     "distributions to which section 303 (relating to distributions in redemption of stock to pay death taxes) applies; or",
     "any amount to the extent that such amount is, under any other provision of this title, treated as—",
     "a dividend (other than an amount treated as a dividend under subsection (f)),",
     "ordinary income, or",
     "gain from the sale of an asset held for not more than 1 year.",
     "Unless the taxpayer establishes the amount of the earnings and profits of the foreign corporation to be taken into account under subsection (a) or (f), all gain from the sale or exchange shall be considered a dividend under subsection (a) or (f), and unless the taxpayer establishes the amount of foreign taxes to be taken into account under subsection (b), the limitation of such subsection shall not apply.",
     "If any shareholder of a 10-percent corporate shareholder of a foreign corporation exchanges stock of the 10-percent corporate shareholder for stock of the foreign corporation, such 10-percent corporate shareholder shall recognize gain in the same manner as if the stock of the foreign corporation received in such exchange had been—",
     "issued to the 10-percent corporate shareholder, and",
     "then distributed by the 10-percent corporate shareholder to such shareholder in redemption or liquidation (whichever is appropriate).",
     "The amount of gain recognized by such 10-percent corporate shareholder under the preceding sentence shall not exceed the amount treated as a dividend under this section.",
     "For purposes of this subsection, the term “10-percent corporate shareholder” means any domestic corporation which, as of the day before the exchange referred to in paragraph (1), satisfies the stock ownership requirements of subsection (a)(2) with respect to the foreign corporation.",
     "In the case of the sale or exchange by a domestic corporation of stock in a foreign corporation held for 1 year or more, any amount received by the domestic corporation which is treated as a dividend by reason of this section shall be treated as a dividend for purposes of applying section 245A.",
     "For provision excluding amounts previously taxed under this section from gross income when subsequently distributed, see section 959(e)."]
  -- CA:24990.7@RTC24990.7.2000862212
  | .acrossCA =>
    ["The provisions of Section 1248 of the Internal Revenue Code, relating to gain from certain sales or exchanges of stock in certain foreign corporations, shall not apply to transactions occurring after August 20, 1990, in taxable years beginning on or after January 1, 1990."]
  -- CA:24990@RTC24990.199387347
  | .defaultCA =>
    ["Subchapter P of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to capital gains and losses, shall apply, except as otherwise provided."]
  -- CA:18151.5@RTC18151.5.20101438
  | .preferred =>
    ["Section 301 of Title III of Division A of the Emergency Economic Stabilization Act of 2008 (Public Law 110-343), relating to gain or loss from sale of certain preferred stock, shall not apply."]
  -- CA:24990.2@RTC24990.2.20101482
  | .preferredCompany =>
    ["Section 301 of Title III of Division A of the Emergency Economic Stabilization Act of 2008 (Public Law 110-343), relating to gain or loss from sale of certain preferred stock, shall not apply."]
  -- CA:18181@RTC18181.200569140.5
  | .foreignFund =>
    ["Part VI of Subchapter P of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to treatment of certain passive foreign investment companies, shall not apply."]
  -- CA:24995@RTC24995.1988146556
  | .foreignFirm =>
    ["The provisions of Part VI of Subchapter P of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to treatment of certain passive foreign investment companies, shall not be applicable."]
  -- CA:24990.1@RTC24990.1.2025231117
  | .smallFirm =>
    ["The amendments made by Section 126(a) of the Consolidated Appropriations Act, 2016 (Public Law 114-113) to Section 1202(a)(4) of the Internal Revenue Code, relating to 100 percent exclusion for stock acquired during certain periods in 2010 and thereafter, shall not apply."]
  -- CA:18155.6@RTC18155.6.20101439
  | .reading =>
    ["For taxable years beginning on or after January 1, 2010, specific reference to Sections 1223(4) to (16), inclusive, of the Internal Revenue Code in this part shall instead be treated as a reference to Sections 1223(3) to (15), inclusive, of the Internal Revenue Code, respectively."]
  -- CA:24990.8@RTC24990.8.20101484
  | .move =>
    ["For taxable years beginning on or after January 1, 2010, specific reference to Section 1223(4) to (16), inclusive, of the Internal Revenue Code in this part shall instead be treated as a reference to Section 1223(3) to (15), inclusive, of the Internal Revenue Code, respectively."]
  -- CA:18155.5@RTC18155.5.200318524
  | .legacy =>
    ["Section 1223 of the Internal Revenue Code, relating to holding period of property, is modified to additionally provide that in determining the period for which the taxpayer has held property the acquisition of which resulted under Section 18038.5 in the nonrecognition of any part of the gain realized on the sale of other property, there shall be included the period for which that other property has been held as of the date of the sale."]
  -- CA:18154@RTC18154.2011183
  | .event =>
    ["Notwithstanding any other law, for purposes of this part, the natural gas transmission line explosion on September 9, 2010, in San Bruno, California, shall be treated as a federally declared disaster within the meaning of Section 1033 of the Internal Revenue Code."]
  -- CA:18177@RTC18177.200318527
  | .exempt =>
    ["Section 1275(a)(3) of the Internal Revenue Code, relating to the definition of tax-exempt obligations, does not apply but instead the term “tax-exempt obligation” means an obligation the interest on which is exempt from tax under this part."]
  -- CA:24991@RTC24991.200318540
  | .exemptBusiness =>
    ["Section 1275(a)(3) of the Internal Revenue Code, relating to the definition of tax-exempt obligation, does not apply but instead the term “tax-exempt obligation” means an obligation the interest on which is exempt from tax under this part."]
  -- CA:18178@RTC18178.199832242
  | .discount =>
    ["Section 1272 of the Internal Revenue Code shall be modified as follows:",
     "(a) For taxable years beginning on or after January 1, 1987, and before the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed, the amount included in gross income under this part shall be the same as the amount included in gross income on the federal tax return.",
     "(b) The difference between the amount included in gross income on the federal return and the amount included in gross income under this part, with respect to obligations issued after December 31, 1984, for taxable years beginning before January 1, 1987, shall be included in gross income in the taxable year in which the debt obligation matures or is sold, exchanged, or otherwise disposed.",
     "(c) Section 1004(b) of the Taxpayer Relief Act of 1997 (P.L. 105-34), relating to the effective date for determination of original issue discount where pooled debt obligations are subject to acceleration, is modified to provide that the changes to Section 1272(a)(6) of the Internal Revenue Code made by the act adding this subdivision shall apply to taxable years beginning on or after January 1, 1998, and the amount taken into account under Section 481 of the Internal Revenue Code shall be taken into account ratably over the four-taxable-year period beginning with the first taxable year beginning on or after January 1, 1998."]
  -- US:7872
  | .insufficient =>
    ["For purposes of this title, in the case of any below-market loan to which this section applies and which is a gift loan or a demand loan, the forgone interest shall be treated as—",
     "transferred from the lender to the borrower, and",
     "retransferred by the borrower to the lender as interest.",
     "Except as otherwise provided in regulations prescribed by the Secretary, any forgone interest attributable to periods during any calendar year shall be treated as transferred (and retransferred) under paragraph (1) on the last day of such calendar year.",
     "For purposes of this title, in the case of any below-market loan to which this section applies and to which subsection (a)(1) does not apply, the lender shall be treated as having transferred on the date the loan was made (or, if later, on the first day on which this section applies to such loan), and the borrower shall be treated as having received on such date, cash in an amount equal to the excess of—",
     "the amount loaned, over",
     "the present value of all payments which are required to be made under the terms of the loan.",
     "For purposes of this title—",
     "Any below-market loan to which paragraph (1) applies shall be treated as having original issue discount in an amount equal to the excess described in paragraph (1).",
     "Any original issue discount which a loan is treated as having by reason of subparagraph (A) shall be in addition to any other original issue discount on such loan (determined without regard to subparagraph (A)).",
     "Except as otherwise provided in this subsection and subsection (g), this section shall apply to—",
     "Any below-market loan which is a gift loan.",
     "Any below-market loan directly or indirectly between—",
     "an employer and an employee, or",
     "an independent contractor and a person for whom such independent contractor provides services.",
     "Any below-market loan directly or indirectly between a corporation and any shareholder of such corporation.",
     "Any below-market loan 1 of the principal purposes of the interest arrangements of which is the avoidance of any Federal tax.",
     "To the extent provided in regulations, any below-market loan which is not described in subparagraph (A), (B), (C), or (F) if the interest arrangements of such loan have a significant effect on any Federal tax liability of the lender or the borrower.",
     "Any loan to any qualified continuing care facility pursuant to a continuing care contract.",
     "In the case of any gift loan directly between individuals, this section shall not apply to any day on which the aggregate outstanding amount of loans between such individuals does not exceed $10,000.",
     "Subparagraph (A) shall not apply to any gift loan directly attributable to the purchase or carrying of income-producing assets.",
     "For limitation on amount treated as interest where loans do not exceed $100,000, see subsection (d)(1).",
     "In the case of any loan described in subparagraph (B) or (C) of paragraph (1), this section shall not apply to any day on which the aggregate outstanding amount of loans between the borrower and lender does not exceed $10,000.",
     "Subparagraph (A) shall not apply to any loan the interest arrangements of which have as 1 of their principal purposes the avoidance of any Federal tax.",
     "For purposes of subtitle A, in the case of a gift loan directly between individuals, the amount treated as retransferred by the borrower to the lender as of the close of any year shall not exceed the borrower’s net investment income for such year.",
     "Subparagraph (A) shall not apply to any loan the interest arrangements of which have as 1 of their principal purposes the avoidance of any Federal tax.",
     "For purposes of subparagraph (A), in any case in which a borrower has outstanding more than 1 gift loan, the net investment income of such borrower shall be allocated among such loans in proportion to the respective amounts which would be treated as retransferred by the borrower without regard to this paragraph.",
     "This paragraph shall not apply to any loan made by a lender to a borrower for any day on which the aggregate outstanding amount of loans between the borrower and lender exceeds $100,000.",
     "For purposes of this paragraph—",
     "The term “net investment income” has the meaning given such term by section 163(d)(4).",
     "If the net investment income of any borrower for any year does not exceed $1,000, the net investment income of such borrower for such year shall be treated as zero.",
     "In determining the net investment income of a person for any year, any amount which would be included in the gross income of such person for such year by reason of section 1272 if such section applied to all deferred payment obligations shall be treated as interest received by such person for such year.",
     "The term “deferred payment obligation” includes any market discount bond, short-term obligation, United States savings bond, annuity, or similar obligation.",
     "In the case of any gift loan which is a term loan, subsection (b)(1) (and not subsection (a)) shall apply for purposes of chapter 12.",
     "For purposes of this section—",
     "The term “below-market loan” means any loan if—",
     "in the case of a demand loan, interest is payable on the loan at a rate less than the applicable Federal rate, or",
     "in the case of a term loan, the amount loaned exceeds the present value of all payments due under the loan.",
     "The term “forgone interest” means, with respect to any period during which the loan is outstanding, the excess of—",
     "the amount of interest which would have been payable on the loan for the period if interest accrued on the loan at the applicable Federal rate and were payable annually on the day referred to in subsection (a)(2), over",
     "any interest payable on the loan properly allocable to such period.",
     "For purposes of this section—",
     "The present value of any payment shall be determined in the manner provided by regulations prescribed by the Secretary—",
     "as of the date of the loan, and",
     "by using a discount rate equal to the applicable Federal rate.",
     "In the case of any term loan, the applicable Federal rate shall be the applicable Federal rate in effect under section 1274(d) (as of the day on which the loan was made), compounded semiannually.",
     "In the case of a demand loan, the applicable Federal rate shall be the Federal short-term rate in effect under section 1274(d) for the period for which the amount of forgone interest is being determined, compounded semiannually.",
     "The term “gift loan” means any below-market loan where the forgoing of interest is in the nature of a gift.",
     "The term “amount loaned” means the amount received by the borrower.",
     "The term “demand loan” means any loan which is payable in full at any time on the demand of the lender. Such term also includes (for purposes other than determining the applicable Federal rate under paragraph (2)) any loan if the benefits of the interest arrangements of such loan are not transferable and are conditioned on the future performance of substantial services by an individual. To the extent provided in regulations, such term also includes any loan with an indefinite maturity.",
     "The term “term loan” means any loan which is not a demand loan.",
     "A husband and wife shall be treated as 1 person.",
     "This section shall not apply to any loan to which section 483, 643(i), or 1274 applies.",
     "No amount shall be withheld under chapter 24 with respect to—",
     "any amount treated as transferred or retransferred under subsection (a), and",
     "any amount treated as received under subsection (b).",
     "If this section applies to any term loan on any day, this section shall continue to apply to such loan notwithstanding paragraphs (2) and (3) of subsection (c). In the case of a gift loan, the preceding sentence shall only apply for purposes of chapter 12.",
     "In the case of any term loan made by an employer to an employee the proceeds of which are used by the employee to purchase a principal residence (within the meaning of section 121), the determination of the applicable Federal rate shall be made as of the date the written contract to purchase such residence was entered into.",
     "Subparagraph (A) shall only apply to the purchase of a principal residence in connection with the commencement of work by an employee or a change in the principal place of work of an employee to which section 217 applies.",
     "This section shall not apply for any calendar year to any below-market loan made by a lender to a qualified continuing care facility pursuant to a continuing care contract if the lender (or the lender’s spouse) attains age 65 before the close of such year.",
     "Paragraph (1) shall apply only to the extent that the aggregate outstanding amount of any loan to which such paragraph applies (determined without regard to this paragraph), when added to the aggregate outstanding amount of all other previous loans between the lender (or the lender’s spouse) and any qualified continuing care facility to which paragraph (1) applies, does not exceed $90,000.",
     "For purposes of this section, the term “continuing care contract” means a written contract between an individual and a qualified continuing care facility under which—",
     "the individual or individual’s spouse may use a qualified continuing care facility for their life or lives,",
     "the individual or individual’s spouse—",
     "will first—",
     "reside in a separate, independent living unit with additional facilities outside such unit for the providing of meals and other personal care, and",
     "not require long-term nursing care, and",
     "then will be provided long-term and skilled nursing care as the health of such individual or individual’s spouse requires, and",
     "no additional substantial payment is required if such individual or individual’s spouse requires increased personal care services or long-term and skilled nursing care.",
     "For purposes of this section, the term “qualified continuing care facility” means 1 or more facilities—",
     "which are designed to provide services under continuing care contracts, and",
     "substantially all of the residents of which are covered by continuing care contracts.",
     "A facility shall not be treated as a qualified continuing care facility unless substantially all facilities which are used to provide services which are required to be provided under a continuing care contract are owned or operated by the borrower.",
     "The term “qualified continuing care facility” shall not include any facility which is of a type which is traditionally considered a nursing home.",
     "In the case of any loan made during any calendar year after 1986, the dollar amount in paragraph (2) shall be increased by an amount equal to—",
     "such amount, multiplied by",
     "the cost-of-living adjustment determined under section 1(f)(3) for the calendar year in which the taxable year begins, by substituting “calendar year 1985” for “calendar year 2016” in subparagraph (A)(ii) thereof.",
     "Any increase under the preceding sentence shall be rounded to the nearest multiple of $100 (or, if such increase is a multiple of $50, such increase shall be increased to the nearest multiple of $100).",
     "Paragraph (1) shall not apply for any calendar year to which subsection (h) applies.",
     "This section shall not apply for any calendar year to any below-market loan owed by a facility which on the last day of such year is a qualified continuing care facility, if such loan was made pursuant to a continuing care contract and if the lender (or the lender’s spouse) attains age 62 before the close of such year.",
     "For purposes of this section, the term “continuing care contract” means a written contract between an individual and a qualified continuing care facility under which—",
     "the individual or individual’s spouse may use a qualified continuing care facility for their life or lives,",
     "the individual or individual’s spouse will be provided with housing, as appropriate for the health of such individual or individual’s spouse—",
     "in an independent living unit (which has additional available facilities outside such unit for the provision of meals and other personal care), and",
     "in an assisted living facility or a nursing facility, as is available in the continuing care facility, and",
     "the individual or individual’s spouse will be provided assisted living or nursing care as the health of such individual or individual’s spouse requires, and as is available in the continuing care facility.",
     "The Secretary shall issue guidance which limits such term to contracts which provide only facilities, care, and services described in this paragraph.",
     "For purposes of this section, the term “qualified continuing care facility” means 1 or more facilities—",
     "which are designed to provide services under continuing care contracts,",
     "which include an independent living unit, plus an assisted living or nursing facility, or both, and",
     "substantially all of the independent living unit residents of which are covered by continuing care contracts.",
     "The term “qualified continuing care facility” shall not include any facility which is of a type which is traditionally considered a nursing home.",
     "The Secretary shall prescribe such regulations as may be necessary or appropriate to carry out the purposes of this section, including—",
     "regulations providing that where, by reason of varying rates of interest, conditional interest payments, waivers of interest, disposition of the lender’s or borrower’s interest in the loan, or other circumstances, the provisions of this section do not carry out the purposes of this section, adjustments to the provisions of this section will be made to the extent necessary to carry out the purposes of this section,",
     "regulations for the purpose of assuring that the positions of the borrower and lender are consistent as to the application (or nonapplication) of this section, and",
     "regulations exempting from the application of this section any class of transactions the interest arrangements of which have no significant effect on any Federal tax liability of the lender or the borrower.",
     "Under regulations prescribed by the Secretary, any loan which is made with donative intent and which is a term loan shall be taken into account for purposes of chapter 11 in a manner consistent with the provisions of subsection (b)."]
  -- CA:18180@RTC18180.20101441
  | .belowPersonal =>
    ["(a) Section 7872 of the Internal Revenue Code, relating to treatment of loans with below market interest rates, shall apply, except as otherwise provided.",
     "(b) Section 7872(h) of the Internal Revenue Code, relating to exception for loans to qualified continuing care facilities, shall apply to calendar years beginning on or after January 1, 2010, with respect to loans made before, on, or after that date."]
  -- CA:24993@RTC24993.20101485
  | .belowCorporate =>
    ["(a) Section 7872 of the Internal Revenue Code, relating to the treatment of loans with below market interest rates, shall apply, except as otherwise provided.",
     "(b) Section 7872(h) of the Internal Revenue Code, relating to exception for loans to qualified continuing care facilities, shall apply to calendar years beginning on or after January 1, 2010, with respect to loans made before, on, or after that date."]
  -- US:1245@GPO2024
  | .oldMachine =>
    ["(a) General rule",
     "(1) Ordinary income",
     "Except as otherwise provided in this section, if section 1245 property is disposed of the amount by which the lower of—",
     "(A) the recomputed basis of the property, or",
     "(B)(i) in the case of a sale, exchange, or involuntary conversion, the amount realized, or",
     "(ii) in the case of any other disposition, the fair market value of such property,",
     "exceeds the adjusted basis of such property shall be treated as ordinary income. Such gain shall be recognized notwithstanding any other provision of this subtitle.",
     "(2) Recomputed basis",
     "For purposes of this section—",
     "(A) In general",
     "The term \"recomputed basis\" means, with respect to any property, its adjusted basis recomputed by adding thereto all adjustments reflected in such adjusted basis on account of deductions (whether in respect of the same or other property) allowed or allowable to the taxpayer or to any other person for depreciation or amortization.",
     "(B) Taxpayer may establish amount allowed",
     "For purposes of subparagraph (A), if the taxpayer can establish by adequate records or other sufficient evidence that the amount allowed for depreciation or amortization for any period was less than the amount allowable, the amount added for such period shall be the amount allowed.",
     "(C) Certain deductions treated as amortization",
     "Any deduction allowable under section 179, 179B, 179C, 179D, 179E, 181, 190, 193, or 194 shall be treated as if it were a deduction allowable for amortization.",
     "(3) Section 1245 property",
     "For purposes of this section, the term \"section 1245 property\" means any property which is or has been property of a character subject to the allowance for depreciation provided in section 167 and is either—",
     "(A) personal property,",
     "(B) other property (not including a building or its structural components) but only if such other property is tangible and has an adjusted basis in which there are reflected adjustments described in paragraph (2) for a period in which such property (or other property)—",
     "(i) was used as an integral part of manufacturing, production, or extraction or of furnishing transportation, communications, electrical energy, gas, water, or sewage disposal services,",
     "(ii) constituted a research facility used in connection with any of the activities referred to in clause (i), or",
     "(iii) constituted a facility used in connection with any of the activities referred to in clause (i) for the bulk storage of fungible commodities (including commodities in a liquid or gaseous state),",
     "(C) so much of any real property (other than any property described in subparagraph (B)) which has an adjusted basis in which there are reflected adjustments for amortization under section 169, 179, 179B, 179C, 179D, 179E, 188 (as in effect before its repeal by the Revenue Reconciliation Act of 1990), 190, 193, or 194 1",
     "(D) a single purpose agricultural or horticultural structure (as defined in section 168(i)(13)),",
     "(E) a storage facility (not including a building or its structural components) used in connection with the distribution of petroleum or any primary product of petroleum, or",
     "(F) any railroad grading or tunnel bore (as defined in section 168(e)(4)).",
     "(b) Exceptions and limitations",
     "(1) Gifts",
     "Subsection (a) shall not apply to a disposition by gift.",
     "(2) Transfers at death",
     "Except as provided in section 691 (relating to income in respect of a decedent), subsection (a) shall not apply to a transfer at death.",
     "(3) Certain tax-free transactions",
     "If the basis of property in the hands of a transferee is determined by reference to its basis in the hands of the transferor by reason of the application of section 332, 351, 361, 721, or 731, then the amount of gain taken into account by the transferor under subsection (a)(1) shall not exceed the amount of gain recognized to the transferor on the transfer of such property (determined without regard to this section). Except as provided in paragraph (6), this paragraph shall not apply to a disposition to an organization (other than a cooperative described in section 521) which is exempt from the tax imposed by this chapter.",
     "(4) Like kind exchanges; involuntary conversions, etc.",
     "If property is disposed of and gain (determined without regard to this section) is not recognized in whole or in part under section 1031 or 1033, then the amount of gain taken into account by the transferor under subsection (a)(1) shall not exceed the sum of—",
     "(A) the amount of gain recognized on such disposition (determined without regard to this section), plus",
     "(B) the fair market value of property acquired which is not section 1245 property and which is not taken into account under subparagraph (A).",
     "(5) Property distributed by a partnership to a partner",
     "(A) In general",
     "For purposes of this section, the basis of section 1245 property distributed by a partnership to a partner shall be deemed to be determined by reference to the adjusted basis of such property to the partnership.",
     "(B) Adjustments added back",
     "In the case of any property described in subparagraph (A), for purposes of computing the recomputed basis of such property the amount of the adjustments added back for periods before the distribution by the partnership shall be—",
     "(i) the amount of the gain to which subsection (a) would have applied if such property had been sold by the partnership immediately before the distribution at its fair market value at such time, reduced by",
     "(ii) the amount of such gain to which section 751(b) applied.",
     "(6) Transfers to tax-exempt organization where property will be used in unrelated business",
     "(A) In general",
     "The second sentence of paragraph (3) shall not apply to a disposition of section 1245 property to an organization described in section 511(a)(2) or 511(b)(2) if, immediately after such disposition, such organization uses such property in an unrelated trade or business (as defined in section 513).",
     "(B) Later change in use",
     "If any property with respect to the disposition of which gain is not recognized by reason of subparagraph (A) ceases to be used in an unrelated trade or business of the organization acquiring such property, such organization shall be treated for purposes of this section as having disposed of such property on the date of such cessation.",
     "(7) Timber property",
     "In determining, under subsection (a)(2), the recomputed basis of property with respect to which a deduction under section 194 was allowed for any taxable year, the taxpayer shall not take into account adjustments under section 194 to the extent such adjustments are attributable to the amortizable basis of the taxpayer acquired before the 10th taxable year preceding the taxable year in which gain with respect to the property is recognized.",
     "(8) Disposition of amortizable section 197 intangibles",
     "(A) In general",
     "If a taxpayer disposes of more than 1 amortizable section 197 intangible (as defined in section 197(c)) in a transaction or a series of related transactions, all such amortizable 197 intangibles shall be treated as 1 section 1245 property for purposes of this section.",
     "(B) Exception",
     "Subparagraph (A) shall not apply to any amortizable section 197 intangible (as so defined) with respect to which the adjusted basis exceeds the fair market value.",
     "(c) Adjustments to basis",
     "The Secretary shall prescribe such regulations as he may deem necessary to provide for adjustments to the basis of property to reflect gain recognized under subsection (a).",
     "(d) Application of section",
     "This section shall apply notwithstanding any other provision of this subtitle."]
end TaxLaw.AssetCharacterLaw
