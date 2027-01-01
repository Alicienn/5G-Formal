import FiveG.Security.Events

/-! The computations that the schemes of 33.501 annex C use: SHA-256, HMAC and the key derivation of ANSI X9.63 on it, AES-128 in counter mode, and the multiplication of points on Curve25519 and on secp256r1. Each is written from its public standard, on natural numbers, so that the kernel of Lean computes it. The test data of 33.501 C.4 check them at the end. -/
namespace FiveG.Security
open FiveG.NrRlc (Octets)

/-- The number that these octets write, the most significant first. -/
def bigEndian (o : Octets) : Nat := o.foldl (fun n b => n * 256 + b.toNat) 0
/-- The number that these octets write, the least significant first. -/
def littleEndian (o : Octets) : Nat := o.foldr (fun b n => n * 256 + b.toNat) 0
/-- A number in this many octets, the most significant first. -/
def inBigEndian : Nat → Nat → Octets
  | 0, _ => []
  | k + 1, n => (n / 256 ^ k % 256).toUInt8 :: inBigEndian k n
def inLittleEndian (k n : Nat) : Octets := (inBigEndian k n).reverse
/-- The octets of a list in groups of `k`, of which there are at most `fuel`. -/
def inGroups (k : Nat) : Nat → Octets → List Octets
  | 0, _ => []
  | fuel + 1, o => if o.isEmpty then [] else o.take k :: inGroups k fuel (o.drop k)

/-! ## SHA-256, HMAC and key derivation -/

def word32 : Nat := 0x100000000
/-- A word of 32 bits rotated to the right. -/
def rotated (x n : Nat) : Nat := (x >>> n) ||| ((x <<< (32 - n)) % word32)
def shaConstants : List Nat :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
   0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
   0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
   0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3, 0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]
/-- The words of the schedule from these sixteen on, one for each round. -/
def shaSchedule : Nat → List Nat → List Nat
  | 0, _ => []
  | k + 1, w => let a := w.getD 1 0; let b := w.getD 14 0
    w.headD 0 :: shaSchedule k (w.drop 1 ++ [(w.getD 0 0 + (rotated a 7 ^^^ rotated a 18 ^^^ a >>> 3) + w.getD 9 0 + (rotated b 17 ^^^ rotated b 19 ^^^ b >>> 10)) % word32])
def shaRound : List Nat → Nat × Nat → List Nat
  | [a, b, c, d, e, f, g, h], (k, w) =>
    let t := h + (rotated e 6 ^^^ rotated e 11 ^^^ rotated e 25) + ((e &&& f) ^^^ ((word32 - 1 - e) &&& g)) + k + w
    [(t + (rotated a 2 ^^^ rotated a 13 ^^^ rotated a 22) + ((a &&& b) ^^^ (a &&& c) ^^^ (b &&& c))) % word32, a, b, c, (d + t) % word32, e, f, g]
  | s, _ => s
def shaBlock (s : List Nat) (block : Octets) : List Nat :=
  ((shaConstants.zip (shaSchedule 64 ((inGroups 4 16 block).map bigEndian))).foldl shaRound s).zipWith (fun a b => (a + b) % word32) s
/-- SHA-256. -/
def sha256 (o : Octets) : Octets :=
  let whole := o ++ [0x80] ++ List.replicate ((119 - o.length % 64) % 64) 0 ++ inBigEndian 8 (8 * o.length)
  ((inGroups 64 whole.length whole).foldl shaBlock [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]).flatMap (inBigEndian 4)
/-- HMAC with SHA-256, for a key of 64 octets at most. -/
def hmacSha256 (key message : Octets) : Octets :=
  let padded (b : UInt8) : Octets := (key ++ List.replicate (64 - key.length) 0).map (· ^^^ b)
  sha256 (padded 0x5c ++ sha256 (padded 0x36 ++ message))
/-- The key derivation of ANSI X9.63 with SHA-256: the hash of Z, a counter of four octets that starts at 1, and the shared information, as often as it takes for `length` octets. -/
def x963Kdf (z sharedInfo : Octets) (length : Nat) : Octets :=
  ((List.range ((length + 31) / 32)).flatMap fun i => sha256 (z ++ inBigEndian 4 (i + 1) ++ sharedInfo)).take length

/-! ## AES-128 in counter mode -/

/-- The substitution table of AES, as one number of 256 octets. -/
def sBox : Nat := 0x637c777bf26b6fc53001672bfed7ab76ca82c97dfa5947f0add4a2af9ca472c0b7fd9326363ff7cc34a5e5f171d8311504c723c31896059a071280e2eb27b27509832c1a1b6e5aa0523bd6b329e32f8453d100ed20fcb15b6acbbe394a4c58cfd0efaafb434d338545f9027f503c9fa851a3408f929d38f5bcb6da2110fff3d2cd0c13ec5f974417c4a77e3d645d197360814fdc222a908846eeb814de5e0bdbe0323a0a4906245cc2d3ac629195e479e7c8376d8dd54ea96c56f4ea657aae08ba78252e1ca6b4c6e8dd741f4bbd8b8a703eb5664803f60e613557b986c11d9ee1f8981169d98e949b1e87e9ce5528df8ca1890dbfe6426841992d0fb054bb16
def substituted (b : Nat) : Nat := sBox >>> (8 * (255 - b)) % 256
/-- The double of an octet in the field of AES. -/
def doubled (b : Nat) : Nat := if b < 128 then 2 * b else (2 * b - 256) ^^^ 0x1b
/-- The round keys after this one, one for each round constant. -/
def aesKeys : List Nat → List Nat → List (List Nat)
  | k, [] => [k]
  | k, r :: rs =>
    let t := [substituted (k.getD 13 0) ^^^ r, substituted (k.getD 14 0), substituted (k.getD 15 0), substituted (k.getD 12 0)]
    let a := (k.take 4).zipWith (· ^^^ ·) t; let b := ((k.drop 4).take 4).zipWith (· ^^^ ·) a; let c := ((k.drop 8).take 4).zipWith (· ^^^ ·) b
    k :: aesKeys (a ++ b ++ c ++ (k.drop 12).zipWith (· ^^^ ·) c) rs
/-- The octets of a state, substituted, in the order that the shift of the rows gives. -/
def shifted (s : List Nat) : List Nat := [0, 5, 10, 15, 4, 9, 14, 3, 8, 13, 2, 7, 12, 1, 6, 11].map fun i => substituted (s.getD i 0)
def mixedColumns : List Nat → List Nat
  | a :: b :: c :: d :: r => let t := a ^^^ b ^^^ c ^^^ d
    (a ^^^ t ^^^ doubled (a ^^^ b)) :: (b ^^^ t ^^^ doubled (b ^^^ c)) :: (c ^^^ t ^^^ doubled (c ^^^ d)) :: (d ^^^ t ^^^ doubled (d ^^^ a)) :: mixedColumns r
  | _ => []
def aesRounds : List Nat → List (List Nat) → List Nat
  | s, [] => s
  | s, [k] => (shifted s).zipWith (· ^^^ ·) k
  | s, k :: ks => aesRounds ((mixedColumns (shifted s)).zipWith (· ^^^ ·) k) ks
/-- One block encrypted by AES-128. -/
def aes128 (key block : Octets) : Octets :=
  match aesKeys (key.map (·.toNat)) [1, 2, 4, 8, 16, 32, 64, 128, 0x1b, 0x36] with
  | k :: ks => (aesRounds ((block.map (·.toNat)).zipWith (· ^^^ ·) k) ks).map (·.toUInt8)
  | [] => []
/-- AES-128 in counter mode: the last 32 bits of the counter block go up by one for each block. It encrypts and decrypts alike. -/
def aes128Ctr (key counterBlock text : Octets) : Octets :=
  ((inGroups 16 text.length text).zipIdx.flatMap fun (block, i) => block.zipWith (· ^^^ ·) (aes128 key (counterBlock.take 12 ++ inBigEndian 4 ((bigEndian (counterBlock.drop 12) + i) % word32))))

/-- The double of a block in the field of CMAC, as a number of 128 bits. -/
def doubledBlock (n : Nat) : Nat := if n < 2 ^ 127 then 2 * n else (2 * n - 2 ^ 128) ^^^ 0x87
/-- CMAC with AES-128, for a message of whole octets that is not empty. -/
def aesCmac (key message : Octets) : Octets :=
  let k1 := doubledBlock (bigEndian (aes128 key (List.replicate 16 0)))
  let last := message.drop ((message.length - 1) / 16 * 16)
  let final := if last.length == 16 then bigEndian last ^^^ k1 else bigEndian (last ++ [0x80] ++ List.replicate (15 - last.length) 0) ^^^ doubledBlock k1
  ((inGroups 16 message.length (message.take ((message.length - 1) / 16 * 16))) ++ [inBigEndian 16 final]).foldl (fun c block => aes128 key (c.zipWith (· ^^^ ·) block)) (List.replicate 16 0)

/-! ## Curves -/

/-- `b ^ e` modulo `m`, for an exponent of this many bits at most. -/
def powerMod (m b e : Nat) : Nat → Nat
  | 0 => 1 % m
  | k + 1 => let h := powerMod m b (e / 2) k; if e % 2 == 0 then h * h % m else h * h % m * b % m

def p25519 : Nat := 2 ^ 255 - 19
/-- One step of the ladder of RFC 7748, for one bit of the scalar: the two points, each as X and Z. -/
def ladderStep (x1 : Nat) (bit : Bool) : Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | (x2, z2, x3, z3) =>
    let p := p25519; let (x2, z2, x3, z3) := if bit then (x3, z3, x2, z2) else (x2, z2, x3, z3)
    let a := (x2 + z2) % p; let b := (x2 + p - z2) % p; let aa := a * a % p; let bb := b * b % p; let e := (aa + p - bb) % p
    let da := (x3 + p - z3) * a % p; let cb := (x3 + z3) * b % p; let s := (da + cb) % p; let t := (da + p - cb) % p
    let r := (aa * bb % p, e * (aa + 121665 * e) % p, s * s % p, x1 * (t * t % p) % p)
    if bit then (r.2.2.1, r.2.2.2, r.1, r.2.1) else r
def ladder (x1 k : Nat) : Nat → Nat × Nat × Nat × Nat → Nat × Nat × Nat × Nat
  | 0, s => s
  | i + 1, s => ladder x1 k i (ladderStep x1 (k.testBit i) s)
/-- X25519: the scalar and the coordinate decoded, multiplied, and the result encoded (RFC 7748, section 5). -/
def x25519 (scalar coordinate : Octets) : Octets :=
  let k := (littleEndian scalar % 2 ^ 254) / 8 * 8 + 2 ^ 254; let u := littleEndian coordinate % 2 ^ 255 % p25519
  let r := ladder u k 255 (1, 0, u, 1)
  inLittleEndian 32 (r.1 * powerMod p25519 r.2.1 (p25519 - 2) 255 % p25519)
/-- The base point of Curve25519. -/
def basePoint25519 : Octets := 9 :: List.replicate 31 0

def p256 : Nat := 0xffffffff00000001000000000000000000000000ffffffffffffffffffffffff
def b256 : Nat := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
def base256 : Nat × Nat := (0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296, 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5)
/-- The double of a point of secp256r1, in Jacobian coordinates; Z is 0 for the point at infinity. -/
def double256 : Nat × Nat × Nat → Nat × Nat × Nat
  | (x, y, z) => let p := p256; let d := z * z % p; let g := y * y % p; let b := x * g % p; let a := 3 * ((x + p - d) * (x + d) % p) % p
    let x3 := (a * a + 8 * (p - b)) % p
    (x3, (a * (4 * b + p - x3) + 8 * (p - g * g % p)) % p, 2 * y * z % p)
/-- The sum of a point in Jacobian coordinates and of one given by its two coordinates. -/
def add256 (q : Nat × Nat) : Nat × Nat × Nat → Nat × Nat × Nat
  | (x, y, z) => if z == 0 then (q.1, q.2, 1) else
    let p := p256; let zz := z * z % p; let h := (q.1 * zz + p - x) % p; let r := (q.2 * (zz * z % p) + p - y) % p
    if h == 0 then (if r == 0 then double256 (x, y, z) else (1, 1, 0)) else
    let hh := h * h % p; let hhh := h * hh % p; let v := x * hh % p; let x3 := (r * r + (p - hhh) + 2 * (p - v)) % p
    (x3, (r * (v + p - x3) + (p - y) * hhh) % p, z * h % p)
def times256 (k : Nat) (q : Nat × Nat) : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, s => s
  | i + 1, s => let d := double256 s; times256 k q i (if k.testBit i then add256 q d else d)
/-- The multiple of a point of secp256r1, as its two coordinates; `none` at infinity. The cofactor of this curve is 1. -/
def multiple256 (k : Nat) (q : Nat × Nat) : Option (Nat × Nat) :=
  let (x, y, z) := times256 k q 256 (1, 1, 0)
  if z == 0 then none else let i := powerMod p256 z (p256 - 2) 256; let ii := i * i % p256; some (x * ii % p256, y * (ii * i % p256) % p256)
/-- A point with compression: one octet for the parity of y, then x. -/
def compressed256 (q : Nat × Nat) : Octets := (if q.2 % 2 == 0 then 2 else 3) :: inBigEndian 32 q.1
/-- The point that these octets write, compressed or not; `none` if it is not on the curve. -/
def point256 : Octets → Option (Nat × Nat)
  | [] => none
  | t :: o => let x := bigEndian (o.take 32); let g := (x * x % p256 * x + 3 * (p256 - x) + b256) % p256
    if x ≥ p256 then none else
    if (t == 2 || t == 3) && o.length == 32 then
      let y := powerMod p256 g ((p256 + 1) / 4) 256
      if y * y % p256 != g then none else some (x, if y % 2 == t.toNat % 2 then y else p256 - y)
    else if t == 4 && o.length == 64 then let y := bigEndian (o.drop 32); if y < p256 && y * y % p256 == g then some (x, y) else none
    else none

/-! ## The test data of 33.501 C.4 -/

/-- Octets written as one hexadecimal number. -/
def octetsOf (length value : Nat) : Octets := inBigEndian length value
def homePrivateA : Octets := octetsOf 32 0xc53c22208b61860b06c62e5406a7b330c2b577aa5558981510d128247d38bd1d
def homePublicA : Octets := octetsOf 32 0x5a8d38864820197c3394b92613b20b91633cbd897119273bf8e4a6f4eec0a650
def ephemeralPrivateA : Octets := octetsOf 32 0xc80949f13ebe61af4ebdbd293ea4f942696b9e815d7e8f0096bbf6ed7de62256
def ephemeralPublicA : Octets := octetsOf 32 0xb2e92f836055a255837debf850b528997ce0201cb82adfe4be1f587d07d8457d
def sharedA : Octets := octetsOf 32 0x028ddf890ec83cdf163947ce45f6ec1a0e3070ea5fe57e2b1f05139f3e82422a
def keyingA : Octets := octetsOf 16 0x2ba342cabd2b3b1e5e4e890da11b65f6 ++ octetsOf 16 0xe2622cb0cdd08204e721c8ea9b95a7c6 ++ octetsOf 32 0xd9846966fb7cf5fcf11266c5957dea60b83fff2b7c940690a4bfe57b1eb52bd2
def homePrivateB : Octets := octetsOf 32 0xF1AB1074477EBCC7F554EA1C5FC368B1616730155E0041AC447D6301975FECDA
def homePublicB : Octets := octetsOf 33 0x0272DA71976234CE833A6907425867B82E074D44EF907DFB4B3E21C1C2256EBCD1
def ephemeralPrivateB : Octets := octetsOf 32 0x99798858A1DC6A2C68637149A4B1DBFD1FDFF5ADDD62A2142F06699ED7602529
def ephemeralPublicB : Octets := octetsOf 33 0x039AAB8376597021E855679A9778EA0B67396E68C66DF32C0F41E9ACCA2DA9B9D1
def sharedB : Octets := octetsOf 32 0x6C7E6518980025B982FBB2FF746E3C2E85A196D252099A7AD23EA7B4C0959CAE
def keyingB : Octets := octetsOf 16 0x8A65C3AED80295C12BD55087E965702A ++ octetsOf 16 0xEF285B4061C3BAEE858AB6EC68487DAE ++ octetsOf 32 0xA5EBAC0BC48D9CF7AE5CE39CD840AC6C761AEC04078FAB954D634F923E901C64
/-- The MSIN 001002086 as input of a scheme. -/
def exampleInput : Octets := [0x00, 0x01, 0x20, 0x80, 0xF6]

example : x25519 homePrivateA basePoint25519 = homePublicA ∧ x25519 ephemeralPrivateA basePoint25519 = ephemeralPublicA := by decide +kernel
example : x25519 ephemeralPrivateA homePublicA = sharedA ∧ x25519 homePrivateA ephemeralPublicA = sharedA := by decide +kernel
example : x963Kdf sharedA ephemeralPublicA 64 = keyingA := by decide +kernel
example : aes128Ctr (keyingA.take 16) ((keyingA.drop 16).take 16) exampleInput = octetsOf 5 0xcb02352410 := by decide +kernel
example : (hmacSha256 (keyingA.drop 32) (octetsOf 5 0xcb02352410)).take 8 = octetsOf 8 0xcddd9e730ef3fa87 := by decide +kernel
example : (multiple256 (bigEndian homePrivateB) base256).map compressed256 = some homePublicB ∧ (multiple256 (bigEndian ephemeralPrivateB) base256).map compressed256 = some ephemeralPublicB := by decide +kernel
example : ((point256 homePublicB).bind (multiple256 (bigEndian ephemeralPrivateB))).map (fun q => inBigEndian 32 q.1) = some sharedB := by decide +kernel
example : ((point256 ephemeralPublicB).bind (multiple256 (bigEndian homePrivateB))).map (fun q => inBigEndian 32 q.1) = some sharedB := by decide +kernel
example : x963Kdf sharedB ephemeralPublicB 64 = keyingB := by decide +kernel
example : aes128Ctr (keyingB.take 16) ((keyingB.drop 16).take 16) exampleInput = octetsOf 5 0x46A33FC271 := by decide +kernel
example : (hmacSha256 (keyingB.drop 32) (octetsOf 5 0x46A33FC271)).take 8 = octetsOf 8 0x6AC7DAE96AA30A4D := by decide +kernel
/-! The second sets of both profiles, for a username of 17 octets, which takes two blocks. -/
example : x25519 (octetsOf 32 0xBE9EFF3E9F22A4B42A3D236E7A6C500B3F2E7E0C7449988BA800D664BF4FCD97) homePublicA = octetsOf 32 0x511C1DF473BB88317F923501F8BA944FD3B667D25699DCB552DBCEF60BBDC56D := by decide +kernel
example : let k := x963Kdf (octetsOf 32 0x511C1DF473BB88317F923501F8BA944FD3B667D25699DCB552DBCEF60BBDC56D) (octetsOf 32 0x977D8B2FDAA7B64AA700D04227D5B440630EA4EC50F9082273A26BB678C92222) 64
    let c := aes128Ctr (k.take 16) ((k.drop 16).take 16) (octetsOf 17 0x766572796C6F6E67757365726E616D6531)
    c = octetsOf 17 0x8E358A1582ADB15322C10E515141D2039A ∧ (hmacSha256 (k.drop 32) c).take 8 = octetsOf 8 0x12E1D7783A97F1AC := by decide +kernel
example : let k := x963Kdf (octetsOf 32 0xBC3529ED79541CF8C007CE9806330F4A5FF15064D7CF4B16943EF8F007597872) (octetsOf 33 0x03759BB22C563D9F4A6B3C1419E543FC2F39D6823F02A9D71162B39399218B244B) 64
    let c := aes128Ctr (k.take 16) ((k.drop 16).take 16) (octetsOf 17 0x766572796C6F6E67757365726E616D6531)
    c = octetsOf 17 0xBE22D8B9F856A52ED381CD7EAF4CF2D525 ∧ (hmacSha256 (k.drop 32) c).take 8 = octetsOf 8 0x3CDDC61A0A7882EB := by decide +kernel

/-! For AES, the first test sets of 33.401 C.1 and the second and fifth of C.2: two keystream blocks would repeat what is above, so one is enough. -/
example : aes128 (octetsOf 16 0xd3c5d592327fb11c4035c6680af8c6d1) (octetsOf 16 0x398a59b4ac0000000000000000000000) = octetsOf 16 0x71e57e24710ea81e6398b52bda5f3f94 := by decide +kernel
example : aesCmac (octetsOf 16 0xd3c5d592327fb11c4035c6680af8c6d1) (octetsOf 16 0x398a59b4d4000000484583d5afe082ae) = octetsOf 16 0xb93787e6493ff113ad73d3e01e826d73 := by decide +kernel
example : (aesCmac (octetsOf 16 0x83fd23a244a74cf358da3019f1722635) (octetsOf 104 0x36af61447c00000035c68716633c66fb750c266865d53c11ea05b1e9fa49c8398d48e1efa5909d3947902837f5ae96d5a05bc8d61ca8dbef1b13a4b4abfe4fb1006045b674bb54729304c382be53a5af05556176f6eaa2ef1d05e4b083181ee674cda5a485f74d7a)).take 4 = octetsOf 4 0xe657e182 := by decide +kernel
end FiveG.Security
