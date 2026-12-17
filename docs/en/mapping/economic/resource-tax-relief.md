---

## Resource tax assessment, relief gating and definition thresholds

Resource Tax Law of the People's Republic of China · cn_05_056 · adopted 2019-08-26 · effective 2020-09-01 · checked 2026-12-17

Module `CnLaw.Semantics.Economic.Taxation.ResourceTaxRelief` · namespace `CnLaw.Semantics.ResourceTaxRelief`

| Article | Conditions and limits | Proofs |
| --- | --- | --- |
| 3.1, 3.3 | Ad valorem tax uses sales value and specific tax uses sales quantity, each multiplied by the applicable rate. The model keeps the exact numerator; tax is zero when the base or rate is zero and is monotone in each. | `assessment_zero`, `assessment_mono_base`, `assessment_mono_rate` |
| 4 | Failure to account separately, or to provide accurate figures, triggers the higher rate. Rates are normalized rationals; the higher rate is taken only within one assessment method and one applicable unit. Across methods or units there is no comparison without price structure, recorded explicitly as undetermined rather than converted by invention. | `higherRate_same`, `higherRate_cross` |
| 5 | Self-used taxable products are taxed, except self-use in continuous production of taxable products. | `selfUse_iff`, `continuous_production_exempt` |
| 6.1, 6.2 | Two exemption cases; four reduction cases at 20, 30, 40 and 30 percent, giving payable shares of 80, 70, 60 and 70 when separately accounted. | `reductionPercent_mem`, `payable_exempt`, `payable_reduction`, `payable_reduction_values` |
| 8 | Exempt or reduced items not separately accounted, or without accurate figures, receive no exemption or reduction and the payable share returns to 100; unverified separate accounting does not presume relief, and an undetermined exemption with accounting not negated leaves the result undetermined rather than treating it as negated. Without a relief claim the share is always 100. | `payable_not_accounted`, `payable_undetermined_accounting`, `payable_no_relief` |
| 16.1.1 | All four low-abundance thresholds are strict: exactly at the threshold is not low abundance, one unit below is. | `lowAbundance_boundary` |
| 16.1.2, 16.1.4–1.6 | High-sulfur gas includes exactly 30 g/m³; deepwater excludes exactly 300 m with depth as a rational number of metres, so 300.5 m qualifies; heavy oil includes either lower bound; high pour point excludes exactly 40 °C with pour point as a rational temperature, so 40.1 °C qualifies. | `highSulfur_boundary`, `deepwater_boundary`, `heavyOil_boundary`, `highPourPoint_boundary` |
| 16.1.7 | A depleted mine needs a design life over 15 years and either remaining reserves at or below 20 percent of the original design (exact cross-multiplication) or a remaining life of at most 5 years. | `depletedMine_design_years_boundary`, `depletedMine_reserve_boundary`, `depletedMine_iff` |

Quotations were checked verbatim against the pinned in-repository norm layer. Schedule rates, provincial band rates and method choices, and further State Council or provincial relief (Articles 6.3 and 7) are external parameters or separate checks. Priority between simultaneous exemption and reduction claims, and stacking of multiple reductions, are not stated in the Law; the model takes exemption first and a single reduction, pending legal review. The cross-method "higher rate" practice is recorded as an interpretive-gap lead; the absence of a cross-method rate order and the Article 16 viscosity-unit issue already have proofs in the existing findings and are not re-proved here. Independent source comparison and legal review remain pending. No legislative defect is asserted.
