//! Kani proofs for the representative of a function: every function of three to six inputs. Run: `cargo kani`.
use super::*;

/// The transform that comes with the representative takes the function to it: any row, sent through the transform, reads the same.
fn the_transform_gives_the_representative(n: usize) {
    let (m, row): (Truth6, usize) = (kani::any(), kani::any());
    kani::assume(m <= mask6(n) && row < 1 << n);
    let mut t = Npn::default();
    let repr = npn_semiclass(m, n, &mut t);
    let mut to = 0;
    for i in 0..n {
        assert!((0..n as i32).contains(&t.permutation[i]));
        to |= (((row >> i) & 1) ^ usize::from(t.input_complement[i])) << t.permutation[i];
    }
    assert!((repr >> to) & 1 == ((m >> row) & 1) ^ u64::from(t.output_complement));
}

#[kani::proof]
#[kani::unwind(10)]
fn every_three_input_function_goes_to_its_representative() {
    the_transform_gives_the_representative(3);
}

#[kani::proof]
#[kani::unwind(18)]
fn every_four_input_function_goes_to_its_representative() {
    the_transform_gives_the_representative(4);
}

#[kani::proof]
#[kani::unwind(34)]
fn every_five_input_function_goes_to_its_representative() {
    the_transform_gives_the_representative(5);
}

#[kani::proof]
#[kani::unwind(66)]
fn every_six_input_function_goes_to_its_representative() {
    the_transform_gives_the_representative(6);
}
