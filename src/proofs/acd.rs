//! Kani proof for exchanging two inputs of a truth table: every table of six inputs, every pair. Run: `cargo kani`.
use super::*;

/// Each row of the result is the row of the table with the two input values exchanged.
#[kani::proof]
fn swapping_two_inputs_exchanges_their_values_in_every_row() {
    let (t, i, j, row): (Truth6, usize, usize, usize) = (kani::any(), kani::any(), kani::any(), kani::any());
    kani::assume(i < 6 && j < 6 && row < 64);
    let (a, b) = ((row >> i) & 1, (row >> j) & 1);
    let from = (row & !(1 << i) & !(1 << j)) | (b << i) | (a << j);
    assert!((swap_vars6(t, i, j) >> row) & 1 == (t >> from) & 1);
}
