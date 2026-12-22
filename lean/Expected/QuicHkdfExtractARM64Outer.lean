import Expected.QuicHkdfExtractARM64Entry

namespace Quic.HkdfExtract.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

inductive Segment
  | body (events : List Event)
  | zero (events : List Quic.Zero.ARM64.Event)
  | copy (events : List Quic.Copy.ARM64.Event)

def Segment.steps : Segment → Nat
  | .body xs => xs.length
  | .zero xs => xs.length
  | .copy xs => xs.length

def steps (xs : List Segment) := (xs.map Segment.steps).sum

inductive Portion (w : Bool) (base : Address) : State → Segment → State → Prop
  | body {s t xs} (run : Path w base s xs t) : Portion w base s (.body xs) t
  | zero {s t xs} (run : Quic.Zero.ARM64.Executes (zeroPC base) xs s t) :
      Portion w base s (.zero xs) t
  | copy {s t xs} (run : Quic.Copy.ARM64.Executes (copyPC base) xs s t) :
      Portion w base s (.copy xs) t

inductive Outer (w : Bool) (base : Address) : State → List Segment → State → Prop
  | done (s) : Outer w base s [] s
  | cons {s t u x xs} (head : Portion w base s x t) (rest : Outer w base t xs u) :
      Outer w base s (x :: xs) u

end Quic.HkdfExtract.ARM64
