---

## Community corrections: deciding organ, place of execution and intake

[Community Corrections Law of the People's Republic of China](https://mzt.fujian.gov.cn/gk/zcfg/flfggz/202004/t20200401_5227017.htm) · cn_04_072 · adopted 2019-12-28 · effective 2020-07-01 · checked 2026-12-17

Module `CnLaw.Semantics.Procedural.CommunityCorrections.Intake` · namespace `CnLaw.Semantics.CommunityCorrections.Intake`

| Article | Conditions and limits | Proofs |
| --- | --- | --- |
| 17.1, 17.4 | The place of execution must be fixed when any of the four decisions is made: public surveillance, probation, parole, or temporary execution outside prison. Deciding organs are limited to people's courts, prison administration organs and public security organs; the latter two may only approve temporary execution outside prison and cannot impose public surveillance, declare probation or rule on parole. | `court_decides_all`, `noncourt_only_outside_prison`, `police_cannot_impose_control` |
| 17.2–3 | The place of execution is the place of residence in principle; where the person lives in several places, the habitual residence may be chosen. If the residence and habitual residence cannot be determined or are unsuitable, the place is fixed under the principle of facilitating correction and reintegration. Unverified fallback facts leave the route unresolved. | `fallback_forces_principle`, `habitual_requires_multiple`, `single_residence_route`, `unknown_fallback_stays_open` |
| 18 | The deciding organ may, as needed, entrust a community corrections institution or a relevant social organisation with an investigation covering both social danger and impact on the community of residence. While an assessment is conducted, residents' and villagers' committees and similar organisations must provide necessary assistance. The opinion is for reference only and never acquires deciding effect. Not entrusting an assessment is not by itself a breach. | `assessment_complete_iff`, `assistance_required_when_conducted`, `opinion_is_reference_only` |
| 19 | A decision must follow the conditions and procedures in the Criminal Law, the Criminal Procedure Law and other laws; both are required. The deciding organ must also educate and inform the person of the rules to obey and the legal consequences of breach, and order timely reporting. | `decision_basis_iff`, `notice_complete_iff`, `notice_missing_consequences` |
| 22 | On intake, the institution at the place of execution must check the legal documents, verify identity, complete intake registration and create a file, and declare the criminal facts, the correction period and the rules to obey. Any confirmed omission fails the check; unverified identity leaves it unresolved. | `intake_complete_iff`, `intake_missing_archive` |

Quoted passages were checked verbatim against the full text published by the Fujian Provincial Department of Civil Affairs. Each check concerns one decision or one intake for the same person; disputed or unverified facts remain unresolved, while a confirmed omission still defeats a conjunction. This topic complements the notice, reporting and transfer deadlines in Articles 20 and 21 without remodelling them.

The substantive conditions and procedures in the Criminal Law and Criminal Procedure Law, the criteria for residence and habitual residence, and the qualifications of entrusted social organisations require separate verification. Independent comparison with extracted rules and legal review remain pending; no legislative defect is asserted.
