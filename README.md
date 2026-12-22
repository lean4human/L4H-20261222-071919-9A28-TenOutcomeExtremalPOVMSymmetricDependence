# An extremal ten-outcome measurement with dependent symmetric outer products

## Original statement

The ten normalized vectors of Equation D3 with coordinate powers zero, one, two and five of the tenth root of unity yield rank-one POVM effects after weighting each by two fifths. This POVM is extremal, while the corresponding weighted symmetric outer products are not linearly independent.

## Source or original work

Barnik Bhaumik, Abhijith S, Anil Shaji, Debashis Saha, Self-testing all two-qubit Pauli observables from fully nonlocal correlations, with applications to randomness and entanglement certification, arXiv:2612.30208v1 (December 18, 2026). Page 21, Appendix D, Equation D3 and the paragraph immediately following it.

## Definitions and assumptions

The root is the explicit complex exponential in Equation D3. Each of the ten normalised states is obtained by division by two and each effect is multiplied by two fifths. Extremality is the midpoint condition in the convex set of positive semidefinite identity-summing measurement families.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Appendix D. Linear independence of symmetric outer products

https://arxiv.org/pdf/2612.30208v1

Paper 6b29e72fc055d8e48efa9218 / 25 / symmetric-products-appendix

SHA-256: b6700f98594ac4de0658d7f5049e9fe4c9ac5e0fa25c85de978f1338c861e17c

Page 21, Appendix D, Equation D3 and the paragraph immediately following it

An example below shows a case where a 10-outcome POVM |n_a⟩⟨n_a| is extremal, while the matrices |n_a⟩⟨n_a^*| are not linearly independent. Let ω = e^{2πi/10} and let us define the normalised states for a = 0, ⋯, 9 as |n_a⟩ = (1/2)(1, ω^a, ω^{2a}, ω^{5a})^T. The elements of the POVM can be defined as (2/5)|n_a⟩⟨n_a| such that the elements sum up to I. However, it can be checked that the elements (2/5)|n_a⟩⟨n_a^*| are not linearly independent.
