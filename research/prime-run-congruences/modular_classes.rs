use std::collections::BTreeSet;

fn main() {
    let mut modulus: u64 = 1;
    let mut allowed: BTreeSet<u64> = [0].into_iter().collect();
    for prime in [3, 5, 7, 11, 13, 17, 19, 23] {
        let image: BTreeSet<_> = (0..prime).map(|r| (r * (r + 1)) % prime).collect();
        allowed = allowed.into_iter()
            .flat_map(|c| (0..prime).map(move |m| c + m * modulus))
            .filter(|c| !image.contains(&((c + 1) % prime)))
            .collect();
        modulus *= prime;
        println!("largest_prime={prime} modulus={modulus} allowed_classes={}", allowed.len());
    }
}
