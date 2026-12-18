use core::cmp::max;
use core::num::traits::{Bounded, One, Pow, Sqrt, Zero};
use wadray::tests::utils::assert_equalish;
use wadray::{
    BoundedRay, BoundedWad, DIFF, MAX_CONVERTIBLE_WAD, RAY_ONE, Ray, WAD_ONE, Wad, checked_scale_wad_by_ratio,
    ray_to_wad, rdiv_wr, rdiv_ww, rmul_rw, rmul_wr, saturating_scale_wad_by_ratio, scale_wad_by_ratio, wad_to_ray,
    wdiv_rw, wmul_rw, wmul_wr,
};

#[test]
fn test_add() {
    // 0 + 0 = 0
    assert_eq!(Wad { val: 0 } + Wad { val: 0 }, Wad { val: 0 }, "Incorrect addition #1");

    // 1 + 1 = 2
    assert_eq!(Wad { val: 1 } + Wad { val: 1 }, Wad { val: 2 }, "Incorrect addition #2");

    // 123456789101112 + 121110987654321 = 244567776755433
    assert_eq!(
        Wad { val: 123456789101112 } + Wad { val: 121110987654321 },
        Wad { val: 244567776755433 },
        "Incorrect addition #3",
    );

    // 0 + 0 = 0
    assert_eq!(Ray { val: 0 } + Ray { val: 0 }, Ray { val: 0 }, "Incorrect addition #4");

    // 1 + 1 = 2
    assert_eq!(Ray { val: 1 } + Ray { val: 1 }, Ray { val: 2 }, "Incorrect addition #5");

    // 123456789101112 + 121110987654321 = 244567776755433
    assert_eq!(
        Ray { val: 123456789101112 } + Ray { val: 121110987654321 },
        Ray { val: 244567776755433 },
        "Incorrect addition #6",
    );
}

#[test]
fn test_add_eq() {
    let mut a1 = Wad { val: 5 };
    let a2 = Wad { val: 5 };
    let b = Wad { val: 3 };

    a1 += b;
    assert_eq!(a1, a2 + b, "Incorrect AddEq #1");

    let mut a1 = Ray { val: 5 };
    let a2 = Ray { val: 5 };
    let b = Ray { val: 3 };

    a1 += b;
    assert_eq!(a1, a2 + b, "Incorrect AddEq #2");
}


#[test]
fn test_sub() {
    // 0 - 0 = 0
    assert_eq!(Wad { val: 0 } - Wad { val: 0 }, Wad { val: 0 }, "Incorrect subtraction #1");

    // 2 - 1 = 1
    assert_eq!(Wad { val: 2 } - Wad { val: 1 }, Wad { val: 1 }, "Incorrect subtraction #2");

    // 244567776755433 - 121110987654321 = 123456789101112
    assert_eq!(
        Wad { val: 244567776755433 } - Wad { val: 121110987654321 },
        Wad { val: 123456789101112 },
        "Incorrect subtraction #3",
    );

    // 0 - 0 = 0
    assert_eq!(Ray { val: 0 } - Ray { val: 0 }, Ray { val: 0 }, "Incorrect subtraction #4");

    // 2 - 1 = 1
    assert_eq!(Ray { val: 2 } - Ray { val: 1 }, Ray { val: 1 }, "Incorrect subtraction #5");

    // 244567776755433 - 121110987654321 = 123456789101112
    assert_eq!(
        Ray { val: 244567776755433 } - Ray { val: 121110987654321 },
        Ray { val: 123456789101112 },
        "Incorrect subtraction #6",
    );
}

#[test]
fn test_sub_eq() {
    let mut a1 = Wad { val: 5 };
    let a2 = Wad { val: 5 };
    let b = Wad { val: 3 };

    a1 -= b;
    assert_eq!(a1, a2 - b, "Incorrect SubEq #1");

    let mut a1 = Ray { val: 5 };
    let a2 = Ray { val: 5 };
    let b = Ray { val: 3 };

    a1 -= b;
    assert_eq!(a1, a2 - b, "Incorrect SubEq #2");
}


#[test]
fn test_mul() {
    // 0 * 69 = 0
    assert_eq!(Wad { val: 0 } * Wad { val: 69 }, Wad { val: 0 }, "Incorrect Multiplication # 1");

    // 1 * 1 = 0 (truncated)
    assert_eq!(
        Wad { val: 1 } * Wad { val: 1 }, Wad { val: 0 }, "Incorrect multiplication #2",
    ); // Result should be truncated

    // 1 (wad) * 1 (wad) = 1 (wad)
    assert_eq!(Wad { val: WAD_ONE } * Wad { val: WAD_ONE }, Wad { val: WAD_ONE }, "Incorrect multiplication #3");

    // 121110987654321531059 * 1234567891011125475893 = 149519736606670187008926
    assert_eq!(
        Wad { val: 121110987654321531059 } * Wad { val: 1234567891011125475893 },
        Wad { val: 149519736606670187008926 },
        "Incorrect multiplication #4",
    );

    // 0 * 69 = 0
    assert_eq!(Ray { val: 0 } * Ray { val: 69 }, Ray { val: 0 }, "Incorrect Multiplication #5");

    // 1 * 1 = 0 (truncated)
    assert_eq!(
        Ray { val: 1 } * Ray { val: 1 }, Ray { val: 0 }, "Incorrect multiplication #6",
    ); // Result should be truncated

    // 1 (ray) * 1 (ray) = 1 (ray)
    assert_eq!(Ray { val: RAY_ONE } * Ray { val: RAY_ONE }, Ray { val: RAY_ONE }, "Incorrect multiplication #7");

    // 121110987654321531059 * 1234567891011125475893 = 149519736606670 (truncated)
    assert_eq!(
        Ray { val: 121110987654321531059 } * Ray { val: 1234567891011125475893 },
        Ray { val: 149519736606670 },
        "Incorrect multiplication #8",
    );

    // wmul(ray, wad) -> ray
    assert_eq!(
        wmul_rw(Ray { val: RAY_ONE }, Wad { val: WAD_ONE }), Ray { val: RAY_ONE }, "Incorrect multiplication #9",
    );

    // wmul(wad, ray) -> ray
    assert_eq!(
        wmul_wr(Wad { val: WAD_ONE }, Ray { val: RAY_ONE }), Ray { val: RAY_ONE }, "Incorrect multiplication #10",
    );

    // rmul(ray, wad) -> wad
    assert_eq!(
        rmul_rw(Ray { val: RAY_ONE }, Wad { val: WAD_ONE }), Wad { val: WAD_ONE }, "Incorrect multiplication #11",
    );

    // rmul(wad, ray) -> wad
    assert_eq!(
        rmul_wr(Wad { val: WAD_ONE }, Ray { val: RAY_ONE }), Wad { val: WAD_ONE }, "Incorrect multiplication #12",
    );
}

#[test]
fn test_mul_eq() {
    let mut a1 = Wad { val: 5 };
    let a2 = Wad { val: 5 };
    let b = Wad { val: 3 };

    a1 *= b;
    assert_eq!(a1, a2 * b, "Incorrect MulEq #1");

    let mut a1 = Ray { val: 5 };
    let a2 = Ray { val: 5 };
    let b = Ray { val: 3 };

    a1 *= b;
    assert_eq!(a1, a2 * b, "Incorrect MulEq #2");
}


#[test]
fn test_div() {
    // 2 / (1 / 2) = 4 (wad)
    assert_eq!(Wad { val: 2 * WAD_ONE } / Wad { val: WAD_ONE / 2 }, Wad { val: 4 * WAD_ONE }, "Incorrect division #1");

    // 2 / (1 / 2) = 4 (ray)
    assert_eq!(Ray { val: 2 * RAY_ONE } / Ray { val: RAY_ONE / 2 }, Ray { val: 4 * RAY_ONE }, "Incorrect division #2");

    // wdiv(ray, wad) -> ray
    assert_eq!(wdiv_rw(Ray { val: RAY_ONE }, Wad { val: WAD_ONE }), Ray { val: RAY_ONE }, "Incorrect division #3");

    // rdiv(wad, ray) -> wad
    assert_eq!(rdiv_wr(Wad { val: WAD_ONE }, Ray { val: RAY_ONE }), Wad { val: WAD_ONE }, "Incorrect division #4");
}

#[test]
fn test_div_eq() {
    let mut a1 = Wad { val: 15 };
    let a2 = Wad { val: 15 };
    let b = Wad { val: 3 };

    a1 /= b;
    assert_eq!(a1, a2 / b, "Incorrect DivEq #1");

    let mut a1 = Ray { val: 15 };
    let a2 = Ray { val: 15 };
    let b = Ray { val: 3 };

    a1 /= b;
    assert_eq!(a1, a2 / b, "Incorrect DivEq #2");
}

#[test]
fn test_div_of_0() {
    let w = Wad { val: 42 };
    let r = Ray { val: 42 };
    let w0 = Wad { val: 0 };
    let r0 = Ray { val: 0 };

    assert_eq!(w0 / w, w0, "w0 / w");
    assert_eq!(r0 / r, r0, "r0 / r");
    assert_eq!(wdiv_rw(r0, w), r0, "wdiv_rw");
    assert_eq!(rdiv_wr(w0, r), w0, "rdiv_wr");
    assert_eq!(rdiv_ww(w0, w), r0, "rdiv_ww");
}

#[test]
#[should_panic(expected: ('Division by 0',))]
fn test_div_wad_fail() {
    let _: Wad = Wad { val: WAD_ONE } / Wad { val: 0 };
}

#[test]
#[should_panic(expected: ('Division by 0',))]
fn test_div_ray_fail() {
    let _: Ray = Ray { val: RAY_ONE } / Ray { val: 0 };
}

// One product and one division: a value scaled by a ratio of itself is the numerator exactly, the quotient is
// truncated once, and the product is taken at its full width
#[test]
fn test_scale_wad_by_ratio() {
    let value = Wad { val: 100000000000000000001 };
    let numerator = Wad { val: 133333333332222222200 };
    assert_eq!(scale_wad_by_ratio(value, numerator, value), numerator, "Incorrect ratio scaling #1");

    // 10 * 2 / 3 = 6.67, truncated to 6
    assert_eq!(
        scale_wad_by_ratio(Wad { val: 10 }, Wad { val: 2 }, Wad { val: 3 }),
        Wad { val: 6 },
        "Incorrect ratio scaling #2",
    );

    // The product of the maximum Wad and itself exceeds a u128 before the division
    let max = BoundedWad::MAX;
    assert_eq!(scale_wad_by_ratio(max, max, max), max, "Incorrect ratio scaling #3");
}

#[test]
#[should_panic(expected: ('scale_wad_by_ratio',))]
fn test_scale_wad_by_ratio_fail() {
    let _: Wad = scale_wad_by_ratio(BoundedWad::MAX, Wad { val: 2 * WAD_ONE }, Wad { val: WAD_ONE });
}

// Only the result is checked: a zero denominator panics in every form
#[test]
#[should_panic(expected: ('Division by 0',))]
fn test_checked_scale_wad_by_ratio_zero_denominator_fail() {
    let _: Option<Wad> = checked_scale_wad_by_ratio(Wad { val: WAD_ONE }, Wad { val: WAD_ONE }, Wad { val: 0 });
}

// The checked form is the scaling wherever the result fits a Wad, and `None` from the first value past the maximum
// Wad; the saturating form returns the maximum Wad there
#[test]
fn test_checked_and_saturating_scale_wad_by_ratio_at_max() {
    let max = BoundedWad::MAX;
    let one = Wad { val: WAD_ONE };
    let two = Wad { val: 2 * WAD_ONE };

    assert_eq!(checked_scale_wad_by_ratio(max, one, one), Option::Some(max), "Incorrect checked ratio scaling #1");
    assert_eq!(saturating_scale_wad_by_ratio(max, one, one), max, "Incorrect saturating ratio scaling #1");

    // The quotient is truncated before it is checked, so a product one wei of numerator past the maximum Wad fits
    let just_over = Wad { val: WAD_ONE + 1 };
    assert_eq!(
        checked_scale_wad_by_ratio(max, just_over, just_over), Option::Some(max), "Incorrect checked ratio scaling #2",
    );

    assert_eq!(checked_scale_wad_by_ratio(max, two, one), Option::None, "Incorrect checked ratio scaling #3");
    assert_eq!(saturating_scale_wad_by_ratio(max, two, one), max, "Incorrect saturating ratio scaling #2");

    let first_past_max = Wad { val: Bounded::<u128>::MAX / 2 + 1 };
    assert_eq!(
        checked_scale_wad_by_ratio(first_past_max, two, one), Option::None, "Incorrect checked ratio scaling #4",
    );
    assert_eq!(
        checked_scale_wad_by_ratio(Wad { val: Bounded::<u128>::MAX / 2 }, two, one),
        Option::Some(Wad { val: Bounded::<u128>::MAX - 1 }),
        "Incorrect checked ratio scaling #5",
    );
}

// The three forms agree wherever the result fits a Wad; past the maximum Wad, the checked form is `None` and the
// saturating form is the maximum Wad
#[test]
#[fuzzer(runs: 256, seed: 20261215)]
fn test_scale_wad_by_ratio_forms_agree(value: u128, numerator: u128, denominator: u128) {
    let denominator: u128 = max(denominator, 1);
    let quotient: u256 = value.into() * numerator.into() / denominator.into();
    let value = Wad { val: value };
    let numerator = Wad { val: numerator };
    let denominator = Wad { val: denominator };

    let checked: Option<Wad> = checked_scale_wad_by_ratio(value, numerator, denominator);
    let saturating: Wad = saturating_scale_wad_by_ratio(value, numerator, denominator);
    if quotient <= Bounded::<u128>::MAX.into() {
        let expected = Wad { val: quotient.try_into().unwrap() };
        assert_eq!(scale_wad_by_ratio(value, numerator, denominator), expected, "Incorrect ratio scaling");
        assert_eq!(checked, Option::Some(expected), "Incorrect checked ratio scaling");
        assert_eq!(saturating, expected, "Incorrect saturating ratio scaling");
    } else {
        assert_eq!(checked, Option::None, "Incorrect checked ratio scaling past the maximum");
        assert_eq!(saturating, BoundedWad::MAX, "Incorrect saturating ratio scaling past the maximum");
    }
}

#[test]
fn test_conversions() {
    // Test conversion from Wad to Ray
    let a: Ray = wad_to_ray(Wad { val: WAD_ONE }).unwrap();
    assert_eq!(a.val, RAY_ONE, "Incorrect wad->ray conversion");

    let a: Ray = wad_to_ray(Wad { val: MAX_CONVERTIBLE_WAD }).unwrap();
    assert_eq!(a.val, MAX_CONVERTIBLE_WAD * DIFF, "Incorrect wad->ray conversion");

    let a: Option<Ray> = wad_to_ray(Wad { val: MAX_CONVERTIBLE_WAD + 1 });
    assert(a.is_none(), 'Incorrect wad->ray conversion');

    // Test conversion from Ray to Wad
    let a: Ray = Ray { val: RAY_ONE };
    assert_eq!(ray_to_wad(a).val, WAD_ONE, "Incorrect ray->wad conversion");
}

#[test]
fn test_conversions_from_primitive_types() {
    assert_eq!(Wad { val: 1 }, 1_u8.into(), "Wad u8");
    assert_eq!(Wad { val: 1 }, 1_u16.into(), "Wad u16");
    assert_eq!(Wad { val: 1 }, 1_u32.into(), "Wad u32");
    assert_eq!(Wad { val: 1 }, 1_u64.into(), "Wad u64");
    assert_eq!(Wad { val: 1 }, 1_u128.into(), "Wad u128");

    assert_eq!(Ray { val: 1 }, 1_u8.into(), "Ray u8");
    assert_eq!(Ray { val: 1 }, 1_u16.into(), "Ray u16");
    assert_eq!(Ray { val: 1 }, 1_u32.into(), "Ray u32");
    assert_eq!(Ray { val: 1 }, 1_u64.into(), "Ray u64");
    assert_eq!(Ray { val: 1 }, 1_u128.into(), "Ray u128");
}

#[test]
fn test_bounded() {
    let max_u128 = 0xffffffffffffffffffffffffffffffff;

    assert_eq!(BoundedWad::MIN, Wad { val: 0 }, "Wad min");
    assert_eq!(BoundedWad::MAX, Wad { val: max_u128 }, "Wad max");

    assert_eq!(BoundedRay::MIN, Ray { val: 0 }, "Ray min");
    assert_eq!(BoundedRay::MAX, Ray { val: max_u128 }, "Ray max");
}

#[test]
fn test_wadray_into_unsigned() {
    // Test WadIntoU128
    assert_eq!(Wad { val: 5 }.into(), 5_u128, "Incorrect Wad->u256 conversion");
    // Test WadIntoU256
    assert_eq!(Wad { val: 5 }.into(), 5_u256, "Incorrect Wad->u256 conversion");
}

#[test]
fn test_u256_try_into_wadray() {
    // Test U256TryIntoWad
    assert_eq!(Wad { val: 5 }, 5_u256.try_into().unwrap(), "Incorrect u256->Wad conversion");
}

// comparison tests are split into 2 fns to overcome a test runner bug
#[test]
fn test_comparisons1() {
    // Test Wad type comparison operators: <, >, <=, >=
    assert(Wad { val: WAD_ONE } < Wad { val: WAD_ONE + 1 }, 'Incorrect < comparison #1');
    assert(Wad { val: WAD_ONE + 1 } > Wad { val: WAD_ONE }, 'Incorrect > comparison #2');
    assert(Wad { val: WAD_ONE } <= Wad { val: WAD_ONE }, 'Incorrect <= comparison #3');
    assert(Wad { val: WAD_ONE + 1 } >= Wad { val: WAD_ONE + 1 }, 'Incorrect >= comparison #4');

    // Test Ray type comparison operators: <, >, <=, >=
    assert(Ray { val: RAY_ONE } < Ray { val: RAY_ONE + 1 }, 'Incorrect < comparison #5');
    assert(Ray { val: RAY_ONE + 1 } > Ray { val: RAY_ONE }, 'Incorrect > comparison #6');
    assert(Ray { val: RAY_ONE } <= Ray { val: RAY_ONE }, 'Incorrect <= comparison #7');
    assert(Ray { val: RAY_ONE + 1 } >= Ray { val: RAY_ONE + 1 }, 'Incorrect >= comparison #8');

    // Test Ray type opposite comparisons: !(<), !(>), !(<=), !(>=)
    assert(!(Ray { val: RAY_ONE } < Ray { val: RAY_ONE }), 'Incorrect < comparison #9');
    assert(!(Ray { val: RAY_ONE } > Ray { val: RAY_ONE }), 'Incorrect > comparison #10');
    assert(!(Ray { val: RAY_ONE + 1 } <= Ray { val: RAY_ONE }), 'Incorrect <= comparison #11');
    assert(!(Ray { val: RAY_ONE } >= Ray { val: RAY_ONE + 1 }), 'Incorrect >= comparison #12');

    // Test Wad type opposite comparisons: !(<), !(>), !(<=), !(>=)
    assert(!(Wad { val: WAD_ONE } < Wad { val: WAD_ONE }), 'Incorrect < comparison #13');
    assert(!(Wad { val: WAD_ONE } > Wad { val: WAD_ONE }), 'Incorrect > comparison #14');
    assert(!(Wad { val: WAD_ONE + 1 } <= Wad { val: WAD_ONE }), 'Incorrect <= comparison #15');
    assert(!(Wad { val: WAD_ONE } >= Wad { val: WAD_ONE + 1 }), 'Incorrect >= comparison #16');
}

#[test]
fn test_comparisons2() {
    // Test Wad type != operator
    assert(Wad { val: WAD_ONE } != Wad { val: WAD_ONE + 1 }, 'Incorrect != comparison #17');
    assert(!(Wad { val: WAD_ONE } != Wad { val: WAD_ONE }), 'Incorrect != comparison #18');

    // Test Ray type != operator
    assert(Ray { val: RAY_ONE } != Ray { val: RAY_ONE + 1 }, 'Incorrect != comparison #19');
    assert(!(Ray { val: RAY_ONE } != Ray { val: RAY_ONE }), 'Incorrect != comparison #20');
}

#[test]
fn test_zero() {
    // Test zero
    let wad_zero: Wad = Zero::zero();
    assert_eq!(wad_zero.val, 0, "Value should be 0 #1");

    // Test is_zero
    let wad_one = Wad { val: 1 };
    assert(wad_zero.is_zero(), 'Value should be 0 #2');
    assert(!wad_one.is_zero(), 'Value should not be 0 #3');

    // Test is_non_zero
    assert(!wad_zero.is_non_zero(), 'Value should be 0 #4');
    assert(wad_one.is_non_zero(), 'Value should not be 0 #5');

    // Test zero
    let ray_zero: Ray = Zero::zero();
    assert_eq!(ray_zero.val, 0, "Value should be 0 #6");

    // Test is_zero
    let ray_one = Ray { val: 1 };
    assert(ray_zero.is_zero(), 'Value should be 0 #7');
    assert(!ray_one.is_zero(), 'Value should not be 0 #8');

    // Test is_non_zero
    assert(!ray_zero.is_non_zero(), 'Value should be 0 #9');
    assert(ray_one.is_non_zero(), 'Value should not be 0 #10');
}

#[test]
fn test_one() {
    // Test one
    let wad_one: Wad = One::one();
    assert_eq!(wad_one.val, 1000000000000000000, "Value should be WAD_ONE #1");

    // Test is_one
    let wad_zero: Wad = Zero::zero();
    assert(wad_one.is_one(), 'Value should be 1 #2');
    assert(!wad_zero.is_one(), 'Value should not be 1 #3');

    // Test is_non_one
    assert(!wad_one.is_non_one(), 'Value should be 1 #4');
    assert(wad_zero.is_non_one(), 'Value should not be 1 #5');

    // Test one
    let ray_one: Ray = One::one();
    assert_eq!(ray_one.val, 1000000000000000000000000000, "Value should be RAY_ONE #6");

    // Test is_one
    let ray_zero: Ray = Zero::zero();
    assert(ray_one.is_one(), 'Value should be 1 #7');
    assert(!ray_zero.is_one(), 'Value should not be 1 #8');

    // Test is_non_one
    assert(!ray_one.is_non_one(), 'Value should be 1 #9');
    assert(ray_zero.is_non_one(), 'Value should not be 1 #10');
}

#[test]
fn test_sqrt_wad() {
    let ERROR_MARGIN: Wad = 1_u128.into();

    let val: Wad = Zero::zero();
    let sqrt: Wad = Sqrt::sqrt(val);
    assert(sqrt.val == Zero::zero(), 'wrong sqrt #1');

    // Ground truth tests

    // 1000
    let val: Wad = 1000000000000000000000_u128.into();
    assert_equalish(Sqrt::sqrt(val), 31622776601683793319_u128.into(), ERROR_MARGIN, 'wrong sqrt #2');

    // 6969
    let val: Wad = 6969000000000000000000_u128.into();
    assert_equalish(Sqrt::sqrt(val), 83480536653761396384_u128.into(), ERROR_MARGIN, 'wrong sqrt #3');

    // pi
    let val: Wad = 3141592653589793238_u128.into();
    assert_equalish(Sqrt::sqrt(val), 1772453850905516027_u128.into(), ERROR_MARGIN, 'wrong sqrt #4');

    // e
    let val: Wad = 2718281828459045235_u128.into();
    assert_equalish(Sqrt::sqrt(val), 1648721270700128146_u128.into(), ERROR_MARGIN, 'wrong sqrt #5');

    // Testing the property x = sqrt(x)^2

    let ERROR_MARGIN: Wad = 1000_u128.into();

    let val: Wad = (4 * WAD_ONE).into();
    let sqrt: Wad = Sqrt::sqrt(val);
    assert_equalish((4 * WAD_ONE).into(), sqrt * sqrt, ERROR_MARGIN, 'wrong sqrt #6');

    let val: Wad = (1000 * WAD_ONE).into();
    let sqrt: Wad = Sqrt::sqrt(val);
    assert_equalish((1000 * WAD_ONE).into(), sqrt * sqrt, ERROR_MARGIN, 'wrong sqrt #7');

    // tau
    let val: Wad = 6283185307179586476_u128.into();
    let sqrt: Wad = Sqrt::sqrt(val);
    assert_equalish(6283185307179586476_u128.into(), sqrt * sqrt, ERROR_MARGIN, 'wrong sqrt #8');

    // testing the maximum possible value `sqrt` could accept doesn't cause it to fail
    let val: Wad = Bounded::MAX;
    Sqrt::sqrt(val);
}

#[test]
fn test_sqrt_ray() {
    let ERROR_MARGIN: Ray = 1_u128.into();

    let val: Ray = Zero::zero();
    let sqrt: Ray = Sqrt::sqrt(val);
    assert(sqrt.val == Zero::zero(), 'wrong sqrt #1');

    // Ground truth tests

    // 1000
    let val: Ray = 1000000000000000000000000000000_u128.into();
    assert_equalish(Sqrt::sqrt(val), 31622776601683793319988935444_u128.into(), ERROR_MARGIN, 'wrong sqrt #2');

    // 6969
    let val: Ray = 6969000000000000000000000000000_u128.into();
    assert_equalish(Sqrt::sqrt(val), 83480536653761396384637711221_u128.into(), ERROR_MARGIN, 'wrong sqrt #3');

    // pi
    let val: Ray = 3141592653589793238462643383_u128.into();
    assert_equalish(Sqrt::sqrt(val), 1772453850905516027298167483_u128.into(), ERROR_MARGIN, 'wrong sqrt #4');

    // e
    let val: Ray = 2718281828459045235360287471_u128.into();
    assert_equalish(Sqrt::sqrt(val), 1648721270700128146848650787_u128.into(), ERROR_MARGIN, 'wrong sqrt #5');

    // Testing the property x = sqrt(x)^2

    let ERROR_MARGIN: Ray = 1000_u128.into();

    let val: Ray = (4 * RAY_ONE).into();
    let sqrt: Ray = Sqrt::sqrt(val);
    assert_equalish((4 * RAY_ONE).into(), sqrt * sqrt, ERROR_MARGIN, 'wrong sqrt #6');

    let val: Ray = (1000 * RAY_ONE).into();
    let sqrt: Ray = Sqrt::sqrt(val);
    assert_equalish((1000 * RAY_ONE).into(), sqrt * sqrt, ERROR_MARGIN, 'wrong sqrt #7');

    // tau
    let val: Ray = 6283185307179586476925286766_u128.into();
    let sqrt: Ray = Sqrt::sqrt(val);
    assert_equalish(6283185307179586476925286766_u128.into(), sqrt * sqrt, ERROR_MARGIN, 'wrong sqrt #8');

    // testing the maximum possible value `sqrt` could accept doesn't cause it to fail
    let val: Ray = Bounded::MAX;
    Sqrt::sqrt(val);
}

#[test]
fn test_pow_wad() {
    let ERROR_MARGIN: Wad = 1000_u128.into();

    let val: Wad = 3141592653589793238_u128.into();
    assert_equalish(val.pow(2), 9869604401089358615_u128.into(), ERROR_MARGIN, 'wrong pow wad#1');

    let val: Wad = 1414213562373095048_u128.into();
    assert_equalish(val.pow(4), (4 * WAD_ONE).into(), ERROR_MARGIN, 'wrong pow wad #2');
}

#[test]
fn test_pow_ray() {
    let ERROR_MARGIN: Ray = 1000_u128.into();

    let val: Ray = 3141592653589793238462643383_u128.into();
    assert_equalish(val.pow(2), 9869604401089358618834490999_u128.into(), ERROR_MARGIN, 'wrong pow ray #1');

    let val: Ray = 1414213562373095048801688724_u128.into();
    assert_equalish(val.pow(4), (4 * RAY_ONE).into(), ERROR_MARGIN, 'wrong pow ray #2');
}

#[test]
fn test_display_and_debug() {
    let w = Wad { val: 123 };
    assert_eq!(format!("{}", w), "123", "Wad display");
    assert_eq!(format!("{:?}", w), "123", "Wad debug");

    let r = Ray { val: 456 };
    assert_eq!(format!("{}", r), "456", "Ray display");
    assert_eq!(format!("{:?}", r), "456", "Ray debug");
}

#[test]
fn test_default() {
    let w: Wad = Default::default();
    assert_eq!(w.val, 0, "Wad default");

    let r: Ray = Default::default();
    assert_eq!(r.val, 0, "Ray default");
}
