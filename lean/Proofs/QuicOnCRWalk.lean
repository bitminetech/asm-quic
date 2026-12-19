import Expected.QuicOnCRPublic
import Proofs.QuicOnCRFraming

namespace Quic.OnCR
open Registered
open Quic.HeapAlloc (Bytes)

/-- Live values at the instruction boundaries shared by the three implementations. -/
inductive Point where
  | start
  | context
  | badContext (c : Nat)
  | size (c v : Nat)
  | length (i a v : Nat)
  | exactLen (a z v : Nat)
  | trailing (a z : Nat)
  | ready (a z v : Nat)
  | loop (i z a v : Nat)
  | test (i z a v : Nat)
  | field (i z a v : Nat)
  | skip (i z a v k n : Nat)
  | beginScan (i z a v k n : Nat)
  | scan (i z a v k n p : Nat)
  | prior (i z a v k n p : Nat)
  | past (i z a v k n p : Nat)
  | place (i z a v k n : Nat)
  | typeOf (i z a v k n : Nat)
  | limit (z a v k n : Nat)
  | mask (z a v k n : Nat)
  | keep (z a v n : Nat)
  | sig (i z a n : Nat)
  | sigLen (i z a n : Nat)
  | sigCheck (i z a n h : Nat)
  | miss (z a n p : Nat)
  | scheme (z a n p : Nat)
  | more (z a n p : Nat)
  | last (z a n : Nat)
  | found (z a n : Nat)
  | duplicate (z a n : Nat)
  | next (z a v n : Nat)
  | complete (v : Nat)
  | reject
  | publish (v : Nat)

def one (stop : Nat) (r s : Bytes) (i x : Nat) :=
  i < stop ∧ octet r i = x ∧ octet s i = x

def two (stop : Nat) (r s : Bytes) (i x : Nat) :=
  i+2 ≤ stop ∧ pair r i = x ∧ pair s i = x

/-- Both runs consume the same values at each read. Unread memory is
unconstrained. The instruction proofs discharge each of these transitions. -/
inductive Hop (b : Buffers) (r s : Bytes) : Point → Point → Prop where
  | start
      (h0 : b.first ≤ 131072) (h1 : b.stop ≤ 131072) :
      Hop b r s (.start) (if b.stop ≤ b.first then .reject else .context)
  | context {c : Nat}
      (h0 : one b.stop r s b.first c) :
      Hop b r s (.context) (if c = 0 then .size c missing else .badContext c)
  | badContext {c : Nat} :
      Hop b r s (.badContext c) (.size c illegal)
  | size {c v : Nat}
      (h0 : b.first ≤ 131072) (h1 : b.stop ≤ 131072)
      (h2 : c ≤ 131072) :
      Hop b r s (.size c v) (if b.stop < b.first+1+c+2 then .reject else .length (b.first+1+c) (b.first+1+c+2) v)
  | length {i a v h : Nat}
      (h0 : a ≤ 131072) (h1 : b.stop ≤ 131072)
      (h2 : two b.stop r s i h) :
      Hop b r s (.length i a v) (if b.stop < a+h then .reject else .exactLen a (a+h) v)
  | exactLen {a z v : Nat}
      (h0 : z ≤ 131072) (h1 : b.stop ≤ 131072) :
      Hop b r s (.exactLen a z v) (if z = b.stop then .ready a z v else .trailing a z)
  | trailing {a z : Nat} :
      Hop b r s (.trailing a z) (.ready a z 1)
  | ready {a z v : Nat} :
      Hop b r s (.ready a z v) (.loop a z a v)
  | loop {i z a v : Nat}
      (h0 : i ≤ 131072) (h1 : z ≤ 131072) :
      Hop b r s (.loop i z a v) (if i = z then .complete v else .test i z a v)
  | test {i z a v : Nat}
      (h0 : i ≤ 131072) (h1 : z ≤ 131072) :
      Hop b r s (.test i z a v) (if z < i+4 then .reject else .field i z a v)
  | field {i z a v k d : Nat}
      (h0 : i ≤ 131072) (h1 : z ≤ 131072)
      (h2 : two b.stop r s i k) (h3 : two b.stop r s (i+2) d) :
      Hop b r s (.field i z a v) (if z < i+4+d then .reject else .skip i z a v k (i+4+d))
  | skip {i z a v k n : Nat}
      (h0 : v ≤ 131072) :
      Hop b r s (.skip i z a v k n) (if v = illegal then .next z a v n else .beginScan i z a v k n)
  | beginScan {i z a v k n : Nat} :
      Hop b r s (.beginScan i z a v k n) (.scan i z a v k n a)
  | scan {i z a v k n p : Nat}
      (h0 : p ≤ 131072) (h1 : i ≤ 131072) :
      Hop b r s (.scan i z a v k n p) (if p = i then .place i z a v k n else .prior i z a v k n p)
  | prior {i z a v k n p u : Nat}
      (h0 : k ≤ 131072) (h1 : two b.stop r s p u) :
      Hop b r s (.prior i z a v k n p) (if u = k then .duplicate z a n else .past i z a v k n p)
  | past {i z a v k n p d : Nat}
      (h0 : two b.stop r s (p+2) d) :
      Hop b r s (.past i z a v k n p) (.scan i z a v k n (p+4+d))
  | place {i z a v k n : Nat}
      (h0 : v ≤ 131072) :
      Hop b r s (.place i z a v k n) (if v = 1 then .next z a v n else .typeOf i z a v k n)
  | typeOf {i z a v k n : Nat}
      (h0 : k ≤ 131072) :
      Hop b r s (.typeOf i z a v k n) (if k = 13 then .sig i z a n else .limit z a v k n)
  | limit {z a v k n : Nat}
      (h0 : k ≤ 131072) :
      Hop b r s (.limit z a v k n) (if 57 < k then .next z a v n else .mask z a v k n)
  | mask {z a v k n : Nat}
      (h0 : k ≤ 57) :
      Hop b r s (.mask z a v k n) (if forbidden k = true then .duplicate z a n else .keep z a v n)
  | keep {z a v n : Nat} :
      Hop b r s (.keep z a v n) (.next z a v n)
  | sig {i z a n : Nat}
      (h0 : i ≤ 131072) (h1 : n ≤ 131072) :
      Hop b r s (.sig i z a n) (if n < i+8 then .next z a malformed n else .sigLen i z a n)
  | sigLen {i z a n h : Nat}
      (h0 : two b.stop r s (i+4) h) :
      Hop b r s (.sigLen i z a n) (if h % 2 ≠ 0 then .next z a malformed n else .sigCheck i z a n h)
  | sigCheck {i z a n h : Nat}
      (h0 : i ≤ 131072) (h1 : n ≤ 131072)
      (h2 : h ≤ 131072) :
      Hop b r s (.sigCheck i z a n h) (if i+6+h ≠ n then .next z a malformed n else .miss z a n (i+6))
  | miss {z a n p : Nat} :
      Hop b r s (.miss z a n p) (.scheme z a n p)
  | scheme {z a n p u : Nat}
      (h0 : two b.stop r s p u) :
      Hop b r s (.scheme z a n p) (if u = 1027 then .found z a n else .more z a n p)
  | more {z a n p : Nat}
      (h0 : p ≤ 131072) (h1 : n ≤ 131072) :
      Hop b r s (.more z a n p) (if p+2 ≠ n then .scheme z a n (p+2) else .last z a n)
  | last {z a n : Nat} :
      Hop b r s (.last z a n) (.next z a mismatch n)
  | found {z a n : Nat} :
      Hop b r s (.found z a n) (.next z a 0 n)
  | duplicate {z a n : Nat} :
      Hop b r s (.duplicate z a n) (.next z a illegal n)
  | next {z a v n : Nat} :
      Hop b r s (.next z a v n) (.loop n z a v)
  | complete {v : Nat}
      (h0 : v ≤ 131072) :
      Hop b r s (.complete v) (if v ≠ 1 then .publish v else .reject)
  | reject :
      Hop b r s (.reject) (.publish malformed)

variable {b : Buffers} {r s : Bytes} {x y z : Point} {n m : Nat}

/-- Upper bound on the number of basic blocks, including repeated visits. -/
inductive Walk (b : Buffers) (r s : Bytes) : Point → Point → Nat → Prop where
  | step {x y} (h : Hop b r s x y) : Walk b r s x y 1
  | append {x y z n m} (a : Walk b r s x y n) (d : Walk b r s y z m) :
      Walk b r s x z (n + m)
  | bound {x y n m} (a : Walk b r s x y n) (h : n ≤ m) : Walk b r s x y m

theorem Walk.thenHop (a : Walk b r s x y n) (h : Hop b r s y z) :
    Walk b r s x z (n+1) := a.append (.step h)

theorem Hop.thenHop (a : Hop b r s x y) (h : Hop b r s y z) :
    Walk b r s x z 2 := Walk.thenHop (.step a) h

end Quic.OnCR
