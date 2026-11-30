import TaxLaw.ReadingEveryParagraph
namespace TaxLaw.SectionDecisionsLaw
open Lean

inductive Code where
  | readCA_17555
  | readCA_17556
  | readCA_24661_4
  | readCA_24668_1
  | readCA_24673
  | readCA_24679
  | readUS_8001
  | readUS_8003
  | readUS_9500
  | readUS_9601
  | readUS_5202
  | readUS_5212
  | readUS_5213
  | readUS_5231
  | readUS_5235
  | readUS_5236
  | readUS_5241
  | readUS_5242
  | readUS_5243
  | readUS_5274
  | readUS_5313
  | readUS_5352
  | readUS_5353
  | readUS_5354
  | readUS_5355
  | readUS_5356
  | readUS_5357
  | readUS_5361
  | readUS_5363
  | readUS_5364
  | readUS_5365
  | readUS_5366
  | readUS_5367
  | readUS_5369
  | readUS_5371
  | readUS_5372
  | readUS_5381
  | readUS_5391
  | readUS_5413
  | readUS_5416
  | readUS_5417
  | readUS_5501
  | readUS_5503
  | readUS_5552
  | readUS_5554
  | readUS_5556
  | readUS_5559
  | readUS_5560
  | readUS_5561
  | readUS_5562
  | readUS_5602
  | readUS_5605
  | readUS_5606
  | readUS_5610
  | readUS_5611
  | readUS_5614
  | readUS_5662
  | readUS_5671
  | readUS_5672
  | readUS_5673
  | readUS_5682
  | readUS_5683
  | readUS_5687
  | readUS_5216
  | readUS_5512
  | readUS_5558
  | readUS_5663
  | readCA_100_01
  | readCA_100_3_RTC100_3_199411673
  | readCA_100_3_RTC100_3_19976351
  | readCA_97_38
  | readCA_23455_5
  | readCA_1151
  | readCA_982
  | readCA_985
  | readCA_18151_5
  | readCA_18151_9
  | readCA_18154
  | readCA_18155_5
  | readCA_18155_6
  | readCA_18177
  | readCA_18181
  | readCA_50
  | readCA_71
  | readCA_2501
  | readCA_2506
  | readCA_2509_1
  | readCA_2631
  | readCA_2781
  | readCA_2782
  | readCA_2827
  | readCA_2859
  | readCA_723_1
  | readCA_731
  | readCA_732
  | readCA_745
  | readCA_746
  | readCA_829
  | readCA_862
  | readCA_866
  | readCA_24357_3
  | readCA_24357_6
  | readUS_4959
  | readUS_9001
  | readUS_9031
  | readCA_203_5
  | readCA_208
  | readCA_235
  | readCA_23303
  | readCA_23304_5
  | readCA_23305b
  | readCA_23364
  | readCA_23364a
  deriving Repr, DecidableEq, ToJson, FromJson

def Code.label : Code → String
  | .readCA_17555 => "17555"
  | .readCA_17556 => "17556"
  | .readCA_24661_4 => "24661.4"
  | .readCA_24668_1 => "24668.1"
  | .readCA_24673 => "24673"
  | .readCA_24679 => "24679"
  | .readUS_8001 => "US:8001"
  | .readUS_8003 => "US:8003"
  | .readUS_9500 => "US:9500"
  | .readUS_9601 => "US:9601"
  | .readUS_5202 => "US:5202"
  | .readUS_5212 => "US:5212"
  | .readUS_5213 => "US:5213"
  | .readUS_5231 => "US:5231"
  | .readUS_5235 => "US:5235"
  | .readUS_5236 => "US:5236"
  | .readUS_5241 => "US:5241"
  | .readUS_5242 => "US:5242"
  | .readUS_5243 => "US:5243"
  | .readUS_5274 => "US:5274"
  | .readUS_5313 => "US:5313"
  | .readUS_5352 => "US:5352"
  | .readUS_5353 => "US:5353"
  | .readUS_5354 => "US:5354"
  | .readUS_5355 => "US:5355"
  | .readUS_5356 => "US:5356"
  | .readUS_5357 => "US:5357"
  | .readUS_5361 => "US:5361"
  | .readUS_5363 => "US:5363"
  | .readUS_5364 => "US:5364"
  | .readUS_5365 => "US:5365"
  | .readUS_5366 => "US:5366"
  | .readUS_5367 => "US:5367"
  | .readUS_5369 => "US:5369"
  | .readUS_5371 => "US:5371"
  | .readUS_5372 => "US:5372"
  | .readUS_5381 => "US:5381"
  | .readUS_5391 => "US:5391"
  | .readUS_5413 => "US:5413"
  | .readUS_5416 => "US:5416"
  | .readUS_5417 => "US:5417"
  | .readUS_5501 => "US:5501"
  | .readUS_5503 => "US:5503"
  | .readUS_5552 => "US:5552"
  | .readUS_5554 => "US:5554"
  | .readUS_5556 => "US:5556"
  | .readUS_5559 => "US:5559"
  | .readUS_5560 => "US:5560"
  | .readUS_5561 => "US:5561"
  | .readUS_5562 => "US:5562"
  | .readUS_5602 => "US:5602"
  | .readUS_5605 => "US:5605"
  | .readUS_5606 => "US:5606"
  | .readUS_5610 => "US:5610"
  | .readUS_5611 => "US:5611"
  | .readUS_5614 => "US:5614"
  | .readUS_5662 => "US:5662"
  | .readUS_5671 => "US:5671"
  | .readUS_5672 => "US:5672"
  | .readUS_5673 => "US:5673"
  | .readUS_5682 => "US:5682"
  | .readUS_5683 => "US:5683"
  | .readUS_5687 => "US:5687"
  | .readUS_5216 => "US:5216"
  | .readUS_5512 => "US:5512"
  | .readUS_5558 => "US:5558"
  | .readUS_5663 => "US:5663"
  | .readCA_100_01 => "100.01"
  | .readCA_100_3_RTC100_3_199411673 => "CA:100.3@RTC100.3.199411673"
  | .readCA_100_3_RTC100_3_19976351 => "CA:100.3@RTC100.3.19976351"
  | .readCA_97_38 => "97.38"
  | .readCA_23455_5 => "23455.5"
  | .readCA_1151 => "1151"
  | .readCA_982 => "982"
  | .readCA_985 => "985"
  | .readCA_18151_5 => "18151.5"
  | .readCA_18151_9 => "18151.9"
  | .readCA_18154 => "18154"
  | .readCA_18155_5 => "18155.5"
  | .readCA_18155_6 => "18155.6"
  | .readCA_18177 => "18177"
  | .readCA_18181 => "18181"
  | .readCA_50 => "50"
  | .readCA_71 => "71"
  | .readCA_2501 => "2501"
  | .readCA_2506 => "2506"
  | .readCA_2509_1 => "2509.1"
  | .readCA_2631 => "2631"
  | .readCA_2781 => "2781"
  | .readCA_2782 => "2782"
  | .readCA_2827 => "2827"
  | .readCA_2859 => "2859"
  | .readCA_723_1 => "723.1"
  | .readCA_731 => "731"
  | .readCA_732 => "732"
  | .readCA_745 => "745"
  | .readCA_746 => "746"
  | .readCA_829 => "829"
  | .readCA_862 => "862"
  | .readCA_866 => "866"
  | .readCA_24357_3 => "24357.3"
  | .readCA_24357_6 => "24357.6"
  | .readUS_4959 => "US:4959"
  | .readUS_9001 => "US:9001"
  | .readUS_9031 => "US:9031"
  | .readCA_203_5 => "203.5"
  | .readCA_208 => "208"
  | .readCA_235 => "235"
  | .readCA_23303 => "23303"
  | .readCA_23304_5 => "23304.5"
  | .readCA_23305b => "23305b"
  | .readCA_23364 => "23364"
  | .readCA_23364a => "23364a"

def Code.words : Code → List String
  -- CA:17555@RTC17555.201650101
  | .readCA_17555 =>
    ["In any case where spouses file separate returns, the Franchise Tax Board may distribute, apportion, or allocate gross income between the spouses, if it is determined that such distribution, apportionment, or allocation is necessary in order to reflect the proper income of the spouses."]
  -- CA:17556@RTC17556.1983110222
  | .readCA_17556 =>
    ["Notwithstanding Section 442 of the Internal Revenue Code, the estate may change its annual accounting period one time without the approval of the Franchise Tax Board."]
  -- CA:24661.4@RTC24661.4.2025231110
  | .readCA_24661_4 =>
    ["Section 451(b) of the Internal Revenue Code, relating to inclusion not later than for financial accounting purposes, shall not apply to specified credit card fees, as defined in Treasury Regulations Section 1.451-3(j)(2)."]
  -- CA:24668.1@RTC24668.1.198213684
  | .readCA_24668_1 =>
    ["Any taxpayer who disposes of property as a result of the exercise of the power of requisition or condemnation may, at his or her election, have the income derived from that disposition taken into account pursuant to Section 24667, if the taxpayer and the acquiring entity have, in conformity with Section 1263.015 of the Code of Civil Procedure or Section 15854.1 of the Government Code, contracted for the payment of compensation for the acquisition in a manner which satisfies the requirements of Section 24667."]
  -- CA:24673@RTC24673.1955938
  | .readCA_24673 =>
    ["Where a corporation subject to the tax imposed by Chapter 2 is engaged in the performance of a contract in this State which will require more than a year to complete, the Franchise Tax Board may require that the income from the contract be reported on the basis of percentage of completion unless the corporation furnishes bond or other security guaranteeing the payment of a tax measured by the income received on the completion of the contract even though the corporation is not doing business in this State in the year subsequent to the year of completion."]
  -- CA:24679@RTC24679.1961846
  | .readCA_24679 =>
    ["For purposes of Sections 24675 through 24678, a fractional part of a month shall be disregarded unless it amounts to more than half a month, in which case it should be considered as a month."]
  -- US:8001
  | .readUS_8001 =>
    ["There shall be a joint congressional committee known as the Joint Committee on Taxation (hereinafter in this subtitle referred to as the “Joint Committee”)."]
  -- US:8003
  | .readUS_8003 =>
    ["The Joint Committee shall elect a chairman and vice chairman from among its members."]
  -- US:9500
  | .readUS_9500 =>
    ["This subtitle may be cited as the “Trust Fund Code of 1981”."]
  -- US:9601
  | .readUS_9601 =>
    ["The amounts appropriated by any section of subchapter A to any Trust Fund established by such subchapter shall be transferred at least monthly from the general fund of the Treasury to such Trust Fund on the basis of estimates made by the Secretary of the Treasury of the amounts referred to in such section. Proper adjustments shall be made in the amounts subsequently transferred to the extent prior estimates were in excess of or less than the amounts required to be transferred."]
  -- US:5202
  | .readUS_5202 =>
    ["All operations on the premises of a distilled spirits plant shall be conducted under such supervision and controls (including the use of Government locks and seals) as the Secretary shall by regulations prescribe."]
  -- US:5212
  | .readUS_5212 =>
    ["Bulk distilled spirits on which the internal revenue tax has not been paid or determined as authorized by law may, under such regulations as the Secretary shall prescribe, be transferred in bond between bonded premises in any approved container. For the purposes of this chapter, the removal of bulk distilled spirits for transfer in bond between bonded premises shall not be construed to be a withdrawal from bonded premises. The provisions of this section restricting transfers to bulk distilled spirits shall not apply to alcohol bottled under the provisions of section 5235 which is to be withdrawn for industrial purposes. In the case of distilled spirits transferred in bond after December 31, 2017 , between bonded premises belonging to the same person or members of the same controlled group (within the meaning of section 5001(c)(2)) this section shall be applied without regard to whether distilled spirits are bulk distilled spirits. In the case of distilled spirits transferred in bond from the person who distilled or processed such distilled spirits (hereinafter referred to as “transferor”) to another person for bottling or storage of such distilled spirits, and returned to the transferor for removal, this section shall be applied without regard to whether distilled spirits are bulk distilled spirits, but only if the transferor retains title during the entire period between such distillation, or processing, and removal."]
  -- US:5213
  | .readUS_5213 =>
    ["Subject to the provisions of section 5173, distilled spirits may be withdrawn from the bonded premises of a distilled spirits plant on payment or determination of tax thereon, in approved containers, under such regulations as the Secretary shall prescribe."]
  -- US:5231
  | .readUS_5231 =>
    ["All distilled spirits entered for deposit on the bonded premises of a distilled spirits plant under section 5211 shall, under such regulations as the Secretary shall prescribe, be deposited in the facilities on the bonded premises designated in the entry for deposit."]
  -- US:5235
  | .readUS_5235 =>
    ["Alcohol for industrial purposes may be bottled, labeled, and cased on bonded premises of a distilled spirits plant prior to payment or determination of tax, under such regulations as the Secretary may prescribe."]
  -- US:5236
  | .readUS_5236 =>
    ["When the Secretary finds any facilities for the storage of distilled spirits on bonded premises to be unsafe or unfit for use, or the spirits contained therein subject to great loss or wastage he may require the discontinuance of the use of such facilities and require the spirits contained therein to be transferred to such other storage facilities as he may designate. Such transfer shall be made at such time and under such supervision as the Secretary may require and the expense of the transfer shall be paid by the owner or the warehouseman of the distilled spirits. Whenever the owner of such distilled spirits or the warehouseman fails to make such transfer within the time prescribed, or to pay the just and proper expense of such transfer, as ascertained and determined by the Secretary, such distilled spirits may be seized and sold by the Secretary in the same manner as goods are sold on distraint for taxes, and the proceeds of such sale shall be applied to the payment of the taxes due thereon and the cost and expenses of such sale and removal, and the balance paid over to the owner of such distilled spirits."]
  -- US:5241
  | .readUS_5241 =>
    ["Under such regulations as the Secretary shall prescribe, distilled spirits may be denatured on the bonded premises of a distilled spirits plant qualified for the processing of distilled spirits. Distilled spirits to be denatured under this section shall be of such kind and such degree of proof as the Secretary shall by regulations prescribe. Distilled spirits denatured under this section may be used on the bonded premises of a distilled spirits plant in the manufacture of any article."]
  -- US:5242
  | .readUS_5242 =>
    ["Methanol or other denaturing materials suitable to the use for which the denatured distilled spirits are intended to be withdrawn shall be used for the denaturation of distilled spirits. Denaturing materials shall be such as to render the spirits with which they are admixed unfit for beverage or internal human medicinal use. The character and the quantity of denaturing materials used shall be as prescribed by the Secretary by regulations."]
  -- US:5243
  | .readUS_5243 =>
    ["Notwithstanding any other provision of law, any distilled spirits abandoned to the United States may be sold, in such cases as the Secretary may by regulation provide, to the proprietor of any distilled spirits plant for denaturation, or redistillation and denaturation, without the payment of the internal revenue tax thereon."]
  -- US:5274
  | .readUS_5274 =>
    ["The provisions, including penalties, of sections 9, and 10 of the Federal Trade Commission Act (15 U.S.C., secs. 49, 50), as now or hereafter amended, shall apply to the jurisdiction, powers, and duties of the Secretary under this subtitle, and to any person (whether or not a corporation) subject to the provisions of this subtitle."]
  -- US:5313
  | .readUS_5313 =>
    ["Distilled spirits may be withdrawn free of tax from customs custody by the United States or any governmental agency thereof for its own use for nonbeverage purposes, under such regulations as may be prescribed by the Secretary."]
  -- US:5352
  | .readUS_5352 =>
    ["Any person bottling, packaging, or repackaging taxpaid wines shall, before commencing such operations, make application to the Secretary and receive permission to operate. Such premises shall be known as “tax-paid wine bottling houses.”"]
  -- US:5353
  | .readUS_5353 =>
    ["Any responsible warehouse company or other responsible person may, upon filing application with the Secretary and consent of the proprietor and the surety on the bond of any bonded wine cellar, under regulations prescribed by the Secretary, establish on such premises facilities for the storage of wines and allied products for credit purposes, to be known as a “bonded wine warehouse”. The proprietor of the bonded wine cellar shall remain responsible in all respects for operations in the warehouse and the tax on the wine or wine spirit stored therein."]
  -- US:5354
  | .readUS_5354 =>
    ["The bond for a bonded wine cellar shall be in such form, on such conditions, and with such adequate surety, as regulations issued by the Secretary shall prescribe, and shall be in a penal sum not less than the tax on any wine or distilled spirits possessed or in transit at any one time (taking into account the appropriate amount of credit with respect to such wine under section 5041(c)), but not less than $1,000 nor more than $50,000; except that where the tax on such wine and on such distilled spirits exceeds $250,000, the penal sum of the bond shall be not more than $100,000. Where additional liability arises as a result of deferral of payment of tax payable on any return, the Secretary may require the proprietor to file a supplemental bond in such amount as may be necessary to protect the revenue. The liability of any person on any such bond shall apply whether the transaction or operation on which the liability of the proprietor is based occurred on or off the proprietor’s premises."]
  -- US:5355
  | .readUS_5355 =>
    ["The provisions of section 5551 (relating to bonds) shall be applicable to the bonds required under section 5354."]
  -- US:5356
  | .readUS_5356 =>
    ["The application required by this part shall disclose, as regulations issued by the Secretary shall provide, such information as may be necessary to enable the Secretary to determine the location and extent of the premises, the type of operations to be conducted on such premises, and whether the operations will be in conformity with law and regulations."]
  -- US:5357
  | .readUS_5357 =>
    ["Bonded wine cellar premises, including noncontiguous portions thereof, shall be so located, constructed, and equipped, as to afford adequate protection to the revenue, as regulations prescribed by the Secretary may provide."]
  -- US:5361
  | .readUS_5361 =>
    ["In addition to the operations described in section 5351, the proprietor of a bonded wine cellar may, subject to regulations prescribed by the Secretary, on such premises receive taxpaid wine for return to bond, reconditioning, or destruction; prepare for market and store commercial fruit products and by-products not taxable as wines; produce or receive distilling material or vinegar stock; produce (with or without added wine spirits, and without added sugar) or receive on wine premises, subject to tax as wine but not for sale or consumption as beverage wine, (1) heavy bodied blending wines and Spanish-type blending sherries, and (2) other wine products made from natural wine for nonbeverage purposes; and such other operations as may be conducted in a manner that will not jeopardize the revenue or conflict with wine operations."]
  -- US:5363
  | .readUS_5363 =>
    ["In addition to the operations described in section 5352, the proprietor of a taxpaid wine bottling house may, subject to regulations issued by the Secretary, on such premises mix wine of the same kind and taxable grade to facilitate handling; preserve, filter, or clarify wine; and conduct operations not involving wine where such operations will not jeopardize the revenue or conflict with wine operations."]
  -- US:5364
  | .readUS_5364 =>
    ["Natural wine (as defined in section 5381) imported or brought into the United States in bulk containers may, under such regulations as the Secretary may prescribe, be withdrawn from customs custody and transferred in such bulk containers to the premises of a bonded wine cellar without payment of the internal revenue tax imposed on such wine. The proprietor of a bonded wine cellar to which such wine is transferred shall become liable for the tax on the wine withdrawn from customs custody under this section upon release of the wine from customs custody, and the importer, or the person bringing such wine into the United States, shall thereupon be relieved of the liability for such tax."]
  -- US:5365
  | .readUS_5365 =>
    ["The Secretary may require by regulations such segregation of operations within the premises, by partitions or otherwise, as may be necessary to prevent jeopardy to the revenue, to prevent confusion between untaxpaid wine operations and such other operations as are authorized in this subchapter, to prevent substitution with respect to the several methods of producing effervescent wines, and to prevent the commingling of standard wines with other than standard wines."]
  -- US:5366
  | .readUS_5366 =>
    ["The Secretary may by regulations require that operations at a bonded wine cellar or taxpaid wine bottling house be supervised by an internal revenue officer where necessary for the protection of the revenue or for the proper enforcement of this subchapter."]
  -- US:5367
  | .readUS_5367 =>
    ["The proprietor of a bonded wine cellar or a tax-paid wine bottling house shall keep such rec­ords and file such returns, in such form and containing such information, as the Secretary may by regulations provide."]
  -- US:5369
  | .readUS_5369 =>
    ["Each proprietor of premises subject to the provisions of this subchapter shall take and report such inventories as the Secretary may by regulations prescribe."]
  -- US:5371
  | .readUS_5371 =>
    ["Any remission, abatement, refund, or credit of, or other relief from, taxes on wines or wine spirits authorized by law shall be allowed only to the extent that the claimant is not indemnified or recompensed for the tax."]
  -- US:5372
  | .readUS_5372 =>
    ["Under regulations prescribed by the Secretary, wine may be utilized in any bonded wine cellar for testing, tasting, or sampling, free of tax."]
  -- US:5381
  | .readUS_5381 =>
    ["Natural wine is the product of the juice or must of sound, ripe grapes or other sound, ripe fruit, made with such cellar treatment as may be authorized under section 5382 and containing not more than 21 percent by weight of total solids. Any wine conforming to such definition except for having become substandard by reason of its condition shall be deemed not to be natural wine, unless the condition is cor­rected."]
  -- US:5391
  | .readUS_5391 =>
    ["Notwithstanding any other provision of law, the tax imposed by section 5001 on distilled spirits shall not, except as provided in this subchapter, be assessed, levied, or collected from the proprietor of any bonded wine cellar with respect to his use of wine spirits in wine production, in such premises; except that, whenever wine or wine spirits are used in violation of this subchapter, the applicable tax imposed by section 5001 shall be collected unless the proprietor satisfactorily shows that such wine or wine spirits were not knowingly used in violation of law."]
  -- US:5413
  | .readUS_5413 =>
    ["A brewer, under such regulations as the Secretary shall prescribe, may obtain beer in his own hogsheads, barrels, and kegs, marked with his name and address, from another brewer, with taxpayment thereof to be by the producer in the manner prescribed by section 5054."]
  -- US:5416
  | .readUS_5416 =>
    ["For purposes of this subchapter, the term “package” means a bottle, can, keg, barrel, or other original consumer container, and the term “packaging” means the filling of any package."]
  -- US:5417
  | .readUS_5417 =>
    ["Under such regulations as the Secretary may prescribe, and on the filing of such bonds and applications as he may require, pilot brewing plants may, at the discretion of the Secretary be established and operated off the brewery premises for research, analytical, experimental, or development purposes with regard to beer or brewery operations. Nothing in this section shall be construed as authority to waive the filing of any bond or the payment of any tax provided for in this chapter."]
  -- US:5501
  | .readUS_5501 =>
    ["Plants for the production of vinegar by the vaporizing process, where distilled spirits of not more than 15 percent of alcohol by volume are to be produced exclusively for use in the manufacture of vinegar on the premises, may be established under this part."]
  -- US:5503
  | .readUS_5503 =>
    ["Plants established under this part for the manufacture of vinegar by the vaporizing process shall be constructed and equipped in accordance with such regulations as the Secretary shall prescribe."]
  -- US:5552
  | .readUS_5552 =>
    ["The Secretary is authorized to require at distilled spirits plants, breweries, and at any other premises established pursuant to this chapter as in his judgment may be deemed advisable, the installation of meters, tanks, pipes, or any other apparatus for the purpose of protecting the revenue, and such meters, tanks, and pipes and all necessary labor incident thereto shall be at the expense of the person on whose premises the installation is required. Any such person refusing or neglecting to install such apparatus when so required by the Secretary shall not be permitted to conduct business on such premises."]
  -- US:5554
  | .readUS_5554 =>
    ["For the purpose of facilitating the development and testing of improved methods of governmental supervision (necessary for the protection of the revenue) over distilled spirits plants established under this chapter, the Secretary is authorized to waive any regulatory provisions of this chapter for temporary pilot or experimental operations. Nothing in this section shall be construed as authority to waive the filing of any bond or the payment of any tax provided for in this chapter."]
  -- US:5556
  | .readUS_5556 =>
    ["The regulations prescribed by the Secretary for enforcement of this chapter may make such distinctions in requirements relating to construction, equipment, or methods of operation as he deems necessary or desirable due to differences in materials or variations in methods used in production, processing, or storage of distilled spirits."]
  -- US:5559
  | .readUS_5559 =>
    ["Whenever the Secretary is required or authorized, in this chapter, to make or verify any quantitative determination, such determination or verification may be made by actual count, weight, or measurement, or by the application of statistical methods, or by other means, under such regulations as the Secretary may prescribe."]
  -- US:5560
  | .readUS_5560 =>
    ["All provision of subtitle F, insofar as applicable and not inconsistent with the provisions of this subtitle, are hereby extended to and made a part of this subtitle."]
  -- US:5561
  | .readUS_5561 =>
    ["The Secretary may temporarily exempt proprietors of distilled spirits plants from any provision of the internal revenue laws relating to distilled spirits, except those requiring payment of the tax thereon, whenever in his judgment it may seem expedient to do so to meet the requirements of the national defense. Whenever the Secretary shall exercise the authority conferred by this section he may prescribe such regulations as may be necessary to accomplish the purpose which caused him to grant the exemption."]
  -- US:5562
  | .readUS_5562 =>
    ["Whenever the Secretary finds that it is necessary or desirable, by reason of disaster, to waive provisions of internal revenue law with regard to distilled spirits, he may temporarily exempt proprietors of distilled spirits plants from any provision of the internal revenue laws relating to distilled spirits, except those requiring payment of the tax thereon, to the extent he may deem necessary or desirable."]
  -- US:5602
  | .readUS_5602 =>
    ["Whenever any person engaged in or carrying on the business of a distiller defrauds, attempts to defraud, or engages in such business with intent to defraud the United States of the tax on the spirits distilled by him, or of any part thereof, he shall be fined not more than $10,000, or imprisoned not more than 5 years, or both. No discontinuance or nolle prosequi of any prosecution under this section shall be allowed without the permission in writing of the Attorney General."]
  -- US:5605
  | .readUS_5605 =>
    ["Any person who willfully violates any provision of section 5291(a), or of any regulation issued pursuant thereto, and any officer, director, or agent of any such person who knowingly participates in such violation, shall be fined not more than $1,000, or imprisoned not more than 2 years, or both."]
  -- US:5606
  | .readUS_5606 =>
    ["Whoever violates any provision of section 5301, or of any regulation issued pursuant thereto, or the terms or conditions of any permit issued pursuant to the authorization contained in such section, and any officer, director, or agent of any corporation who knowingly participates in such violation, shall, upon conviction, be fined not more than $1,000, or imprisoned not more than 1 year, or both, for each such offense."]
  -- US:5610
  | .readUS_5610 =>
    ["All boilers, stills, or other vessels, tools and implements, used in distilling or processing, and forfeited under any of the provisions of this chapter, and all condemned material, together with any engine or other machinery connected therewith, and all empty barrels, and all grain or other material suitable for fermentation or distillation, shall be sold at public auction or otherwise disposed of as the court in which forfeiture was recovered shall in its discretion direct."]
  -- US:5611
  | .readUS_5611 =>
    ["Any distillery or distilling apparatus seized on any premises qualified under this chapter, for any violation of law, may, in the discretion of the court, be released before final judgment to a receiver appointed by the court to operate such distillery or apparatus. Such receiver shall give bond, which shall be approved in open court, with corporate surety, for the full appraised value of all the property seized, to be ascertained by three competent appraisers designated and appointed by the court. Funds obtained from such operation shall be impounded as the court shall direct pending such final judgment."]
  -- US:5614
  | .readUS_5614 =>
    ["Whenever seizure is made of any distilled spirits found elsewhere than on the premises of a distilled spirits plant, or than in any warehouse authorized by law, or than in the store or place of business of a wholesale liquor dealer, or than in transit from any one of said places; or of any distilled spirits found in any one of the places aforesaid, or in transit therefrom, which have not been received into or sent out therefrom in conformity to law, or in regard to which any of the entries required by law, or regulations issued pursuant thereto, to be made in respect of such spirits, have not been made at the time or in the manner required, or in respect to which any owner or person having possession, control, or charge of said spirits, has omitted to do any act required to be done, or has done or committed any act prohibited in regard to said spirits, the burden of proof shall be upon the claimant of said spirits to show that no fraud has been committed, and that all the requirements of the law in relation to the payment of the tax have been complied with."]
  -- US:5662
  | .readUS_5662 =>
    ["Any person who, without the permission of the Secretary, so alters as to materially change the meaning of any mark, brand, or label required to appear upon any wine upon its removal from premises subject to the provisions of subchapter F, or from customs custody, or who, after such removal, represents any wine, whether in its original containers or otherwise, to be of an identity or origin other than its proper identity or origin as shown by such stamp, mark, brand, or label, or who, directly or indirectly, and whether by manner of packaging or advertising or any other form of representation, represents any still wine to be an effervescent wine or a substitute for an effervescent wine, shall be fined not more than $1,000, or imprisoned not more than 1 year, or both, for each such offense."]
  -- US:5671
  | .readUS_5671 =>
    ["Whoever evades or attempts to evade any tax imposed by section 5051, or with intent to defraud the United States fails or refuses to keep and file true and accurate records and returns as required by section 5415 and regulations issued pursuant thereto, shall be fined not more than $5,000, or imprisoned not more than 5 years, or both, for each such offense, and shall forfeit all beer made by him or for him, and all the vessels, utensils, and apparatus used in making the same."]
  -- US:5672
  | .readUS_5672 =>
    ["Every brewer who, otherwise than with intent to defraud the United States, fails or refuses to keep the records and file the returns required by section 5415 and regulations issued pursuant thereto, or refuses to permit any internal revenue officer to inspect his records in the manner provided, or violates any of the provisions of subchapter G or regulations issued pursuant thereto shall be fined not more than $1,000, or imprisoned not more than 1 year, or both, for each such offense."]
  -- US:5673
  | .readUS_5673 =>
    ["For flagrant and willful removal of taxable beer for consumption or sale, with intent to defraud the United States of the tax thereon, all the right, title, and interest of each person who knowingly has suffered or permitted such removal, or has connived at the same, in the lands and buildings constituting the brewery shall be forfeited by a proceeding in rem in the District Court of the United States having jurisdiction thereof."]
  -- US:5682
  | .readUS_5682 =>
    ["Every person, who destroys, breaks, injures, or tampers with any lock or seal which may be placed on any room, building, tank, vessel, or apparatus, by any authorized internal revenue officer or any approved lock or seal placed thereon by a distilled spirits plant proprietor, or who opens said lock, seal, room, building, tank, vessel, or apparatus, or in any manner gains access to the contents therein, in the absence of the proper officer, or otherwise than as authorized by law, shall be fined not more than $5,000, or imprisoned not more than 3 years, or both."]
  -- US:5683
  | .readUS_5683 =>
    ["Whenever any person ships, transports, or removes any distilled spirits, wines, or beer, under any other than the proper name or brand known to the trade as designating the kind and quality of the contents of the casks or packages containing the same, or causes such act to be done, he shall be fined not more than $1,000, or imprisoned not more than 1 year, or both, and shall forfeit such distilled spirits, wines, or beer, and casks or packages."]
  -- US:5687
  | .readUS_5687 =>
    ["Whoever violates any provision of this chapter or regulations issued pursuant thereto, for which a specific criminal penalty is not prescribed by this chapter, shall be fined not more than $1,000, or imprisoned not more than 1 year, or both, for each such offense."]
  -- US:5216
  | .readUS_5216 =>
    ["For general provisions relating to operations on bonded premises see part I of this subchapter."]
  -- US:5512
  | .readUS_5512 =>
    ["For applicability of all provisions of this chapter pertaining to distilled spirits and wines, including those requiring payment of tax, to volatile fruit-flavor concentrates sold, transported, or used in violation of law or regulations, see section 5001(a)(6)."]
  -- US:5558
  | .readUS_5558 =>
    ["For provisions relating to the authority of internal revenue enforcement officers, see section 7608."]
  -- US:5663
  | .readUS_5663 =>
    ["For penalties of common application pertaining to liquors, including wines, see part IV."]
  -- CA:100.01@RTC100.01.1995321
  | .readCA_100_01 =>
    ["Commencing with the 1995–96 fiscal year, the aggregate assessed value of all county-assessed property rights or interests as described in Section 401.8 shall be assigned to a separate, countywide tax rate area. The tax rate to be applied to this assessed value shall be the sum of the two rates determined pursuant to subdivision (b) of Section 100, and the property tax revenues so derived shall be allocated in accordance with the allocation procedures set forth in subdivisions (c) and (d) of Section 100."]
  -- CA:100.3@RTC100.3.199411673
  | .readCA_100_3_RTC100_3_199411673 =>
    ["Notwithstanding any other provision of this chapter, in the County of Santa Cruz, the auditor shall, for the 1993–94 fiscal year only, deposit those property tax revenues that would otherwise be allocated to enterprise special districts in a Supplemental Allocation Fund. The county board of supervisors shall allocate moneys in the fund for the 1993–94 fiscal year only to either enterprise special districts or the County Library Fund."]
  -- CA:100.3@RTC100.3.19976351
  | .readCA_100_3_RTC100_3_19976351 =>
    ["Notwithstanding any other provision of this chapter, in the County of Santa Cruz, the auditor shall, for the 1997–98 and future fiscal years, upon the written mutual agreement of the county and an enterprise district, deposit those property tax revenues that would otherwise be allocated to that enterprise special district in a Supplemental Allocation Fund. The county board of supervisors shall allocate moneys in the fund to either enterprise special districts or the county’s parks and recreation special district listed as County Service Area Number 11 in the State Controller’s Annual Report of Financial Transactions concerning Special Districts of California, Fiscal Year 1994–95. A written mutual agreement as described in this section may terminate upon a specified date, on or after which all revenues that would be otherwise subject to that agreement shall instead be allocated to the enterprise special district, unless the term of the agreement is extended, or a new written mutual agreement is entered into by the county and the enterprise special district, prior to that specified date."]
  -- CA:97.38@RTC97.38.19955003
  | .readCA_97_38 =>
    ["Notwithstanding any contrary provision in paragraph (4) of subdivision (d) of Section 97.3 , for the County of Marin , commencing with the 1993–94 fiscal year, and for the County of Mono, commencing with the 1994-95 fiscal year, if, after making the allocations pursuant to paragraph (2) of subdivision (d) of Section 97.3 as required by subparagraph (A) of paragraph (4) of subdivision (d) of Section 97.3 and after making the allocation pursuant to subparagraph (B) of paragraph (4) of subdivision (d) of Section 97.3, the auditor determines that each community college district located entirely within that county is an excess school tax entity as defined in subdivision (n) of Section 95, the auditor shall then apply any remaining funds to decrease the amounts of those reductions calculated pursuant to Section 97.3 with respect to the county, cities, and special districts in proportion to the amount of the reduction otherwise calculated under Section 97.3 for each of those agencies."]
  -- CA:23455.5@RTC23455.5.199832264
  | .readCA_23455_5 =>
    ["Section 55(e) of the Internal Revenue Code, relating to exemption for small corporations, shall not apply."]
  -- CA:1151@RTC1151.19681306
  | .readCA_1151 =>
    ["Certificated aircraft shall be deemed to be situated in this state only to the extent that such aircraft are normally physically present within the state, whether in flight or on the ground. To determine such extent for purposes of property taxation, the allocation formula specified by Section 1152 shall be applied."]
  -- CA:982@RTC982.1979730
  | .readCA_982 =>
    ["The undistributed or unpartitioned property of deceased persons may be assessed to the heirs, guardians, conservators, executors, or administrators. A payment of taxes by any one of them binds each of the other parties in interest for his proportionate share."]
  -- CA:985@RTC985.1939154
  | .readCA_985 =>
    ["Every toll bridge connecting two or more counties shall be assessed in equal proportions in the counties it connects."]
  -- CA:18151.5@RTC18151.5.20101438
  | .readCA_18151_5 =>
    ["Section 301 of Title III of Division A of the Emergency Economic Stabilization Act of 2008 (Public Law 110-343), relating to gain or loss from sale of certain preferred stock, shall not apply."]
  -- CA:18151.9@RTC18151.9.202523162
  | .readCA_18151_9 =>
    ["The amendments made to Sections 1221(a)(3) and 1231(b)(1)(C) of the Internal Revenue Code by Section 13314 of Public Law 115-97, relating to certain self-created property not treated as a capital asset, shall not apply."]
  -- CA:18154@RTC18154.2011183
  | .readCA_18154 =>
    ["Notwithstanding any other law, for purposes of this part, the natural gas transmission line explosion on September 9, 2010, in San Bruno, California, shall be treated as a federally declared disaster within the meaning of Section 1033 of the Internal Revenue Code."]
  -- CA:18155.5@RTC18155.5.200318524
  | .readCA_18155_5 =>
    ["Section 1223 of the Internal Revenue Code, relating to holding period of property, is modified to additionally provide that in determining the period for which the taxpayer has held property the acquisition of which resulted under Section 18038.5 in the nonrecognition of any part of the gain realized on the sale of other property, there shall be included the period for which that other property has been held as of the date of the sale."]
  -- CA:18155.6@RTC18155.6.20101439
  | .readCA_18155_6 =>
    ["For taxable years beginning on or after January 1, 2010, specific reference to Sections 1223(4) to (16), inclusive, of the Internal Revenue Code in this part shall instead be treated as a reference to Sections 1223(3) to (15), inclusive, of the Internal Revenue Code, respectively."]
  -- CA:18177@RTC18177.200318527
  | .readCA_18177 =>
    ["Section 1275(a)(3) of the Internal Revenue Code, relating to the definition of tax-exempt obligations, does not apply but instead the term “tax-exempt obligation” means an obligation the interest on which is exempt from tax under this part."]
  -- CA:18181@RTC18181.200569140.5
  | .readCA_18181 =>
    ["Part VI of Subchapter P of Chapter 1 of Subtitle A of the Internal Revenue Code, relating to treatment of certain passive foreign investment companies, shall not apply."]
  -- CA:50@RTC50.2017801
  | .readCA_50 =>
    ["For purposes of base year values as determined by Section 110.1, values determined for property which is purchased or changes ownership after the 1975 lien date shall be entered on the roll for the lien date next succeeding the date of the purchase or change in ownership. Values determined after the 1975 lien date for property which is newly constructed shall be entered on the roll for the lien date next succeeding the date of completion of the new construction. The value of new construction in progress on the lien date shall be entered on the roll as of the lien date. However, the value of new construction in progress shall not be a base year value until completion of that construction, as described in Section 71."]
  -- CA:71@RTC71.2017802
  | .readCA_71 =>
    ["The assessor shall determine the new base year value for the portion of any taxable real property which has been newly constructed. The base year value of the remainder of the property assessed, which did not undergo new construction, shall not be changed. New construction in progress on the lien date shall be appraised at its full value on that date and each lien date thereafter until the date of completion, at which time the entire portion of property which is newly constructed shall be reappraised at its full value, and that value shall be the base year value. New construction in progress shall not acquire a base year value on each lien date."]
  -- CA:2501@RTC2501.1939154
  | .readCA_2501 =>
    ["Taxes shall be paid only in the mediums permitted by this chapter."]
  -- CA:2506@RTC2506.1957155
  | .readCA_2506 =>
    ["The acceptance of negotiable paper constitutes a payment of a tax, assessment, or redemption as of the date of acceptance when, but not before, the negotiable paper is duly paid."]
  -- CA:2509.1@RTC2509.1.199012617
  | .readCA_2509_1 =>
    ["Notwithstanding any other provision of law, after the return to the depositing county officer of any unpaid negotiable paper, the tax collector may charge the person who attempted payment through the unpaid negotiable paper a fee not to exceed the cost of making required notifications to the person, processing the returned unpaid negotiable paper, and making the required cancellations on the tax roll. The fee amount shall be set by the board of supervisors and be subject to the fee review procedures required by Section 54986 of the Government Code. The fee may be added to the tax bill and collected in the same manner as costs recovered under Section 2621."]
  -- CA:2631@RTC2631.1943409
  | .readCA_2631 =>
    ["If the roll or delinquent roll is transferred from one collector to another, the auditor shall credit the one and charge the other with the amount outstanding."]
  -- CA:2781@RTC2781.201738720
  | .readCA_2781 =>
    ["If a taxpayer or agent for the taxpayer submits a payment indicated for application to a specific tax or tax installment and that tax or tax installment already has been paid, the county shall return the replicated payment to the tendering party within 60 days of the date the payment becomes final. For purposes of this section, “final” means the original payment that is not subject to chargeback, dishonor, or reversal. However, when a replicated payment is made of any tax or tax installment paid by the Controller to the county pursuant to Section 2514, the amount of the replicated payment shall be paid to the claimant on whose behalf the payment was made."]
  -- CA:2782@RTC2782.2009173
  | .readCA_2782 =>
    ["If a replicated tax payment is not returned to the tendering party within 60 days of becoming final, as provided in this chapter, the county shall, in addition to returning the replicated payment as soon as practicable, pay the tendering party interest, if that interest is ten dollars ($10) or more, on the amount of replicated payment at the rate provided in Section 5151. The interest shall be computed for the period beginning 60 days after the replicated payment becomes final to the date the replicated payment is returned to the tendering party."]
  -- CA:2827@RTC2827.19681293
  | .readCA_2827 =>
    ["The amount due on the remaining parcel shall be the difference between the amount due on the whole assessment and the amount due on the parcel separately assessed."]
  -- CA:2859@RTC2859.1949239
  | .readCA_2859 =>
    ["If the roll is transferred from one collector to another, the auditor shall credit the one and charge the other with the amount outstanding."]
  -- CA:723.1@RTC723.1.19879214
  | .readCA_723_1 =>
    ["Operating nonunitary properties are those that the assessee and its regulatory agency consider to be operating as a unit, but the board considers not part of the unit in the primary function of the assessee. This section does not apply to state-assessed property of regulated railway companies. In the case of regulated railway companies, there shall be only two classifications of property for purposes of this code, unitary and nonunitary."]
  -- CA:731@RTC731.20006476
  | .readCA_731 =>
    ["Each year between the first day of January and the first day of June, upon valuing the unitary property of an assessee, the board shall mail to the assessee, at its address as shown in the records of the board, a notice stating the amount of the assessed value of the assessee’s unitary property. The notice shall advise the assessee that a petition for reassessment of the unitary property may be filed, not later than July 20 of the year of the notice, at the headquarters of the board in Sacramento."]
  -- CA:732@RTC732.20006477
  | .readCA_732 =>
    ["Each year between the first day of January and the last day of July, upon valuing the nonunitary property of an assessee, the board shall mail to the assessee at its address shown in the records of the board a notice stating the amount of the assessed value of the assessee’s nonunitary property. The notice shall advise the assessee that a petition for reassessment of the nonunitary property may be filed, not later than September 20 of the year of the notice, at the headquarters of the board in Sacramento."]
  -- CA:745@RTC745.1986145714
  | .readCA_745 =>
    ["The assessment of the unitary and operating nonunitary property of an assessee shall be allocated to assessments on the roll prepared by the board among the counties in which parts of the unitary and operating nonunitary property are situated. The assessment of the nonunitary property of an assessee shall be placed on the assessment roll prepared by the board."]
  -- CA:746@RTC746.20006479
  | .readCA_746 =>
    ["Each year, upon or prior to the completion of the assessment roll prepared by the board, but not later than June 15, the board shall mail notice to each assessee at its address as shown on the records of the board, of the allocated assessed values of the assessee’s unitary property that have been or are proposed to be placed on the assessment roll to be transmitted to county auditors. The notice shall advise the assessee that a petition for a correction of an allocated assessment may be filed, not later than July 20 of the year of the notice, at the headquarters of the board in Sacramento."]
  -- CA:829@RTC829.1939154
  | .readCA_829 =>
    ["Failure of the board to demand or secure the property statement does not render any assessment invalid."]
  -- CA:862@RTC862.201135114
  | .readCA_862 =>
    ["When an assessee, after a request by the board, fails to file a property statement by the date specified in Section 830 or files with the board a property statement or report on a form prescribed by the board with respect to state-assessed property and the statement fails to report any taxable tangible property information accurately, regardless of whether or not this information is available to the assessee, to the extent that these failures cause the board not to assess the property or to assess it at a lower valuation than it would have if the property information had been reported accurately, the property shall be assessed in accordance with Section 864, and a penalty of 10 percent shall be added to the additional assessment. If the failure to report or the failure to report accurately is willful or fraudulent, a penalty of 25 percent shall be added to the additional assessment. If the assessee establishes to the satisfaction of the board that the failure to file an accurate property statement was due to reasonable cause and occurred notwithstanding the exercise of ordinary care and the absence of willful neglect, the board shall order the penalty abated, in whole or in part, provided that the assessee has filed with the board written application for abatement of the penalty within the time prescribed by law for the filing of applications for assessment reductions."]
  -- CA:866@RTC866.1977147
  | .readCA_866 =>
    ["Any assessment to which the penalty provided in Section 863 must be added shall be made within six years of July 1 of the assessment year in which the property escaped assessment. Any other escaped assessment shall be made within four years of July 1 of the assessment year in which the property escaped assessment."]
  -- CA:24357.3@RTC24357.3.19711
  | .readCA_24357_3 =>
    ["For purposes of Section 24357, in determining the value of a remainder interest in real property, depreciation (computed on the straight line method) and depletion of such property shall be taken into account, and such value shall be discounted at a rate of 6 percent per annum, except that the Franchise Tax Board may prescribe a different rate."]
  -- CA:24357.6@RTC24357.6.199998796
  | .readCA_24357_6 =>
    ["No deduction shall be allowed under this part for an out-of-pocket expenditure made on behalf of an organization described in Section 24359 (other than an organization described in subdivision (e) of Section 23704.5 (relating to churches, etc.)) if the expenditure is made for the purpose of influencing legislation (within the meaning of Section 23701d)."]
  -- US:4959
  | .readUS_4959 =>
    ["If a hospital organization to which section 501(r) applies fails to meet the requirement of section 501(r)(3) for any taxable year, there is imposed on the organization a tax equal to $50,000."]
  -- US:9001
  | .readUS_9001 =>
    ["This chapter may be cited as the “Presidential Election Campaign Fund Act”."]
  -- US:9031
  | .readUS_9031 =>
    ["This chapter may be cited as the “Presidential Primary Matching Payment Account Act”."]
  -- CA:203.5@RTC203.5.1974311
  | .readCA_203_5 =>
    ["Property owned by the California School of Mechanical Arts, California Academy of Sciences, or Cogswell Polytechnical College, or held in trust for the Huntington Library and Art Gallery, or their successors, shall be exempt from taxation as provided in subdivision (c) of Section 4 of Article XIII of the Constitution."]
  -- CA:208@RTC208.1974311
  | .readCA_208 =>
    ["The bonds exemption is as specified in subdivision (c) of Section 3 of Article XIII of the Constitution."]
  -- CA:235@RTC235.198614578
  | .readCA_235 =>
    ["For the purposes of this division, the lessee of tangible personal property owned by a bank or financial corporation shall be conclusively presumed the owner of that property."]
  -- CA:23303@RTC23303.20232096
  | .readCA_23303 =>
    ["Notwithstanding the provisions of Section 23301 or 23301.5, any taxpayer that transacts business or receives income within the period of its suspension or forfeiture shall be subject to tax under the provisions of this chapter."]
  -- CA:23304.5@RTC23304.5.19909268
  | .readCA_23304_5 =>
    ["A party that has the right to declare a contract to be voidable pursuant to Section 23304.1 may exercise that right only in a lawsuit brought by either party with respect to the contract in a court of competent jurisdiction and the rights of the parties to the contract shall not be affected by Section 23304. 1 except to the extent expressly provided by a final judgment of the court, which judgment shall not be issued unless the taxpayer is allowed a reasonable opportunity to cure the voidability under Section 23305.1. If the court finds that the contract is voidable under Section 23304.1, the court shall order the contract to be rescinded. However, in no event shall the court order rescission of a taxpayer’s contract unless the taxpayer receives full restitution of the benefits provided by the taxpayer under the contract."]
  -- CA:23305b@RTC23305b.20232099
  | .readCA_23305b =>
    ["Notwithstanding Section 23305, the Franchise Tax Board may revive a taxpayer to good standing without full payment of the taxes, penalties, and interest due if it determines that the revivor will improve the prospects for collection of the full amount due. This revivor may be limited as to time or may limit the functions the revived taxpayer can perform, or both. The taxpayer’s powers, rights, and privileges may again be suspended or forfeited if the Franchise Tax Board determines that the prospects for collection of the full amount due have not been improved by the revivor of the taxpayer."]
  -- CA:23364@RTC23364.195171
  | .readCA_23364 =>
    ["If a consolidated return is made subject to the provisions of this article, the tax imposed under this chapter shall be computed as a unit upon the consolidated net income of the group except as hereinafter provided. The parent corporation and each subsidiary, a member of the group during any part of a consolidated period, shall be severally liable for the tax, including any deficiency in respect thereof, computed upon the consolidated net income of the group. If a subsidiary by reason of a bona fide sale of stock for fair value has ceased to be a member of the affiliated group, its liability shall remain unchanged, except that if such cessation occurred prior to the date upon which any such deficiency is assessed, such deficiency, in the case of such former subsidiary, shall be reduced to an amount equal to such part as may be allocable to it upon the basis of the consolidated net income properly assignable to it. In no case, however, shall any demand for the payment of any deficiency be made, or any proceeding in court for the collection thereof be begun against such former subsidiary prior to the determination by the Franchise Tax Board that the amount of the deficiency cannot be collected from the parent corporation and the corporations, if any, remaining members of the affiliated group."]
  -- CA:23364a@RTC23364a.1977552
  | .readCA_23364a =>
    ["Where a member of an affiliated group filing a consolidated return is a corporation commencing to do business in this state for the first time after August 27, 1937, its tax for the taxable year of commencement shall be the tax for such year as provided for in subdivisions (a) and (b) of Section 23151.1."]
end TaxLaw.SectionDecisionsLaw
