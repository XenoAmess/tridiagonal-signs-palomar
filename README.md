# Extremal Tridiagonal Determinants with Prescribed Sign Counts

Jin Xu · [Preprint v1](https://doi.org/10.5281/zenodo.25627256) · [ORCID](https://orcid.org/0009-0006-3097-0405)

This MIT-licensed snapshot collects the unmodified declaration and proof
bodies of all 24 modules of the v1 archive in one Lean module. It follows
the same dependency order as the standalone statements. This lets Lean
share its generated pattern matchers identically in both compilation units.
Each named section in Solution corresponds to the original file of that
name. The project uses Lean 4.37.1 and Std. Run `lake build Solution` for
the proofs. The comparator checks all 170 public theorems, including the
auxiliary lemmas. The separate [Challenge](Challenge.lean) has only Std
as an import. Its placeholders mark the statements to compare. They are
absent from the [Solution](Solution.lean) and all its dependencies.

In a sign word true denotes a plus and the corresponding subdiagonal entry
is negative. In the reduced alphabet true denotes the matrix B. The second
rank is strict. Reversed words count separately unless identical. The
numerical totals in Section 8 are computed from the formulas in Lean.
OpenAI Codex was used extensively for the mathematical arguments, writing,
proofs, scripts and preparation of these statements. The metadata describes
the formalization and its scope. A preflight is separate from registration.

## Article map

| ID | Source | Statement | Declarations in the Signs namespace |
| --- | --- | --- | --- |
| T1 | §1 (1), §3 | Determinant recurrence and reversal | `det_tri_cons`, `determinant_eq`, `pair_cons_value`, `pair_snoc_value`, `pair_reverse_value`, `absDet_eq` |
| T2 | §1 (2) | Parity of the independent-set intersection on a path | `mem_independentMasks`, `independentMasks_nodup`, `pathSum_cons`, `pathSum_eq`, `determinant_path`, `path_result`, `path_parity_counts` |
| T3 | §2 (3), §3 Lemma 3.1 | Gap reduction, feasible residues and the nonclean bound | `decomp`, `word_injective`, `word_plus`, `word_minus`, `coord_three`, `reduce_gaps`, `core_box`, `core_loss`, `core_run`, `clean_value`, `bad_bound`, `bits_count`, `initial_vectors`, `exact_rotations`, `insert_three`, `residual_feasibility` |
| T4 | §4 Corollary 4.2 | Matrix rearrangement with both counts fixed | `Blocks.fibSum`, `Blocks.formula`, `Blocks.stepX`, `Blocks.stepC`, `Blocks.gap`, `coord_bound`, `joint_equality`, `block_bound`, `block_eq` |
| T5 | §5 Lemma 5.1, (13)–(15) | Admissible counts, comparisons and reflected indices | `pick_ok`, `cost_small`, `pick_min`, `pick_eq`, `strict_margin`, `fib_difference`, `even_cost`, `cost_margin`, `end_costs` |
| T6 | §2 Theorems 2.1–2.2, §5 | The maximum and all maximizing sign words | `no_plus`, `one_plus`, `two_plus`, `all_gaps`, `classification`, `witness_large`, `attainable`, `main_result`, `original_maximizers`, `explicit_word` |
| T7 | §2 Corollary 2.3 | Complete disjoint fibres and binomial multiplicities | `word_injective`, `zero_fibre`, `mem_lifts`, `lifts_nodup`, `lifts_length`, `lifts_unique`, `fibre_value`, `fibre_extremal` |
| T8 | §7 Corollary 7.1 | Equality at the Fibonacci upper bound | `fibonacci_ceiling` |
| T9 | §7 Theorem 7.2 | Least eventual period and its exact onset | `shift`, `tail_period`, `last_jump`, `exact_onset`, `least_period` |
| T10 | §4 Corollary 4.2 | Unequal positive row weights and uniqueness | `weighted_left`, `weighted_right`, `deficit_sum`, `charge_switch` |
| T11 | §1 Stern correspondence | Correspondence with Stern insertion | `translate_length`, `translate_involution`, `stern_pair`, `stern_insertion` |
| T12 | §2 Example 2.4 | The reflected tie at (12,7) | `quota_example`, `example_size`, `pick_eq`, `block_eq`, `lifts_length`, `lifts_unique` |
| T13 | §4 Theorem 4.1, §5 (14) | Exact additive loss and decomposition at fixed sign counts | `penalty_pos`, `charge_nonneg`, `charge_start`, `charge_switch`, `deficit_nil`, `deficit_start`, `deficit_P`, `deficit_B`, `deficit_sum`, `exact_loss`, `quota_deficit` |
| T14 | §4 Corollary 4.3, (11) | The unique best continuation after a prescribed first run | `turn_max`, `first_run`, `sandwich_counts`, `sandwich_val`, `sandwich_lt` |
| T15 | §4 Corollary 4.3, (12) | Optimal cuts and the parity rule | `betterTwo`, `cut_product`, `split_strict`, `cut_value`, `compress`, `fixed_second`, `split_two`, `split_difference`, `split_parity` |
| T16 | §6 Theorem 6.1, (16) | The second distinct magnitude and all its witnesses | `available_clean`, `lift_available`, `block_top`, `tri_floor`, `dominate`, `candidate_floor`, `candidate_exists`, `below_dominated`, `second_iff`, `second_exists`, `fixed_second`, `cut_value` |
| T17 | §6 Small quotas | Singleton spectra, the small-quota table and a boundary tie | `absDet_parity`, `small_second`, `small_tie`, `no_second_zero`, `reduce_gaps`, `fibre_value`, `sample_word`, `sample_table` |
| T18 | §6 Theorem 6.2 | All upper-range words including the length-six exceptions | `threshold_gt`, `band_cost`, `block_level`, `tri_band`, `matrix_band`, `determinant_band`, `second_in_band` |
| T19 | §6 Theorem 6.1, following Theorem 6.2 | The sharp ten-index distance from an endpoint | `fib_difference`, `even_cost`, `two_better`, `window_improves`, `window_iff`, `pick_ok`, `pick_min`, `pick_eq`, `sharp_window`, `sharp_second`, `second_exists`, `second_iff` |
| T20 | §1, end of §4 | Changes of letter and the continuant parameter | `Continuant.join`, `Continuant.switch_encoding`, `Continuant.collapse_two`, `Continuant.collapse_three`, `Continuant.one_three`, `Continuant.two_twos` |
| T21 | §4, §6 Example 6.3 | Cut examples and the seventeen runners-up at (7,4) | `example_cuts`, `exceptional_tie`, `seventeen`, `second_iff`, `lifts_length`, `lifts_unique` |
| T22 | §8 numerical checks | Finite totals from the formulas and sizes of the test spaces | `census_sizes`, `census_totals` |

## Further lemmas

- [Blocks](Solution.lean#L297) — `Signs.Blocks.symmC`
- [Extremal](Solution.lean#L890) — `Signs.large`
- [Fib](Solution.lean#L271) — `Signs.f_pos`, `Signs.f_nonneg`
- [Gaps](Solution.lean#L501) — `Signs.pad_zero`, `Signs.pad_succ`, `Signs.pad_plus`, `Signs.pad_minus`, `Signs.coord_plus`, `Signs.rotate`, `Signs.pad_same`, `Signs.plus_same`, `Signs.core_same`, `Signs.read_same`, `Signs.read_word`, `Signs.read_pad`, `Signs.run_positive`, `Signs.bits_size`, `Signs.complement_count`
- [Lifts](Solution.lean#L1138) — `Signs.Lifts.left_inverse`, `Signs.Lifts.encode_word`, `Signs.Lifts.size`, `Signs.Lifts.mem_fill`, `Signs.Lifts.no_repetition`
- [Models](Solution.lean#L8) — `Signs.pair_tail`, `Signs.mem_masks`, `Signs.masks_nodup`
- [Runner](Solution.lean#L2401) — `Signs.same_block`
