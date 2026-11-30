import Init

/-! SHA-256 of canonical UTF-8 certificate JSON. Arithmetic here is exactly modulo 2^32. -/
namespace GAlgebraPlus

private def constants : Array UInt32 := #[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2 ]

private def rotate (x n : UInt32) : UInt32 := (x >>> n) ||| (x <<< (32-n))

private def compressBlock (state : Array UInt32) (data : ByteArray) (offset : Nat) : Array UInt32 := Id.run do
  let mut words : Array UInt32 := #[]
  for i in [0:16] do
    let mut word : UInt32 := 0
    for j in [0:4] do word := (word <<< 8) ||| data[offset+4*i+j]!.toUInt32
    words := words.push word
  for i in [16:64] do
    let x := words[i-15]!
    let y := words[i-2]!
    let s0 := rotate x 7 ^^^ rotate x 18 ^^^ (x >>> 3)
    let s1 := rotate y 17 ^^^ rotate y 19 ^^^ (y >>> 10)
    words := words.push (s1 + words[i-7]! + s0 + words[i-16]!)
  let mut v := state
  for i in [0:64] do
    let a := v[0]!
    let e := v[4]!
    let choose := (e &&& v[5]!) ^^^ ((~~~e) &&& v[6]!)
    let majority := (a &&& v[1]!) ^^^ (a &&& v[2]!) ^^^ (v[1]! &&& v[2]!)
    let t1 := v[7]! + (rotate e 6 ^^^ rotate e 11 ^^^ rotate e 25) + choose + constants[i]! + words[i]!
    let t2 := (rotate a 2 ^^^ rotate a 13 ^^^ rotate a 22) + majority
    v := #[t1+t2,a,v[1]!,v[2]!,v[3]!+t1,e,v[5]!,v[6]!]
  return state.zipWith (· + ·) v

def sha256 (message : String) : String := Id.run do
  let bytes := message.toUTF8
  let bits := bytes.size*8
  let mut padded := bytes.push 128
  for _ in [0:(119-bytes.size%64)%64] do padded := padded.push 0
  for i in [0:8] do padded := padded.push ((bits >>> (8*(7-i))).toUInt8)
  let mut state : Array UInt32 :=
    #[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19]
  for block in [0:padded.size/64] do state := compressBlock state padded (64*block)
  let digits := "0123456789abcdef".toList.toArray
  let mut output := ""
  for w in state do
    for i in [0:8] do output := output.push digits[(w.toNat >>> (4*(7-i)))%16]!
  return output

end GAlgebraPlus
