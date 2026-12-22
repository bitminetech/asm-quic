import Expected.QuicFinMessageX86Program
import Expected.QuicMessageHashMemory
import Expected.QuicRandomX86Entry

namespace Quic.FinMessage.X86_64
open X86
open Quic.MessageHash (View)
open Quic.Random (offset)
open Quic.FinMessage.Registered
open Quic.HeapFree.Registered (Event)

def readsImage (read : View) (base : Val) (text : List UInt8) : Prop :=
  ∀ i (h : i < text.length), read (base + BitVec.ofNat 64 i) = text[i].toBitVec

inductive Path (base : Val) : Cpu → List Event → Cpu → Prop
  | done (s) : Path base s [] s
  | next {off : Nat} {i : Instr} {s t : Cpu} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = offset base off) (live : s.ms = none)
      (decoded : fetch base off s = some i)
      (rest : Path base (step i s) events t) :
      Path base s (observe s i :: events) t

end Quic.FinMessage.X86_64
