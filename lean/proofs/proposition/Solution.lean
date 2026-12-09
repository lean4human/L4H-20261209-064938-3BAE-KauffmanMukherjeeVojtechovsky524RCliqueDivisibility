-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S0.Certificates.KauffmanMukherjeeVojtechovskyRCliqueRefutations

open D5.S0.Certificates.KauffmanMukherjeeVojtechovskyRCliqueRefutations in
theorem wishpool_solution : wishpool_target_prop := by
  classical
  by_contra noWitness
  apply result24
  intro Q finiteQ _ mul rack connected C maximal
  by_contra notDvd
  exact noWitness ⟨Q, finiteQ, mul, C, rack, connected, maximal, notDvd⟩
