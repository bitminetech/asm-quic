import Reference.QuicRandom

namespace Quic.Random

/-- The concrete instance reads the counter and output directly from RAM.
The invariant fixes the cursor, remaining length, frame and code at the
loop header. A pass includes its nested SHA-256 and copy executions. -/
structure Loop (S E : Type) where
  key : List UInt8
  count : S → Counter
  byte : S → Nat → UInt8
  head : Nat → Nat → S → Prop
  pass : S → E → S → Prop

namespace Loop
variable {S E : Type} (m : Loop S E)

def segment (s : S) (off n : Nat) :=
  (List.range n).map fun i => m.byte s (off+i)

def preserves (s t : S) (off : Nat) :=
  ∀ i < off, m.byte t i = m.byte s i

structure One (off n : Nat) (s : S) (log : E) (t : S) : Prop where
  run : m.pass s log t
  next : m.head (off+min 32 n) (n-min 32 n) t
  increment : m.count t = m.count s+1
  prefixKept : m.preserves s t off
  emitted : m.segment t off (min 32 n) = (block m.key (m.count s)).take (min 32 n)

inductive Runs : S → List E → S → Prop
  | nil (s) : Runs s [] s
  | cons {s t u ev log} (one : m.pass s ev t) (tail : Runs t log u) : Runs s (ev :: log) u

structure Result (off n : Nat) (s : S) (log : List E) (t : S) : Prop where
  run : m.Runs s log t
  done : m.head (off+n) 0 t
  rounds : log.length = (n+31)/32
  counter : m.count t = (draw m.key (m.count s) n).2
  prefixKept : m.preserves s t off
  output : m.segment t off n = (draw m.key (m.count s) n).1

end Loop
end Quic.Random
