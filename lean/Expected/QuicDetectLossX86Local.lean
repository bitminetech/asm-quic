import Expected.QuicDetectLossX86Image

namespace Quic.DetectLoss.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

inductive Steps (wrapper : Address) : List Event → Cpu → Cpu → Prop where
  | stop (s : Cpu) : Steps wrapper [] s s
  | wrapper {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = addr wrapper off)
      (live : s.ms = none) (loaded : fetch wrapper off s = some i)
      (tail : Steps wrapper events (step i s) t) :
      Steps wrapper (observe wrapper off s :: events) s t

end Quic.DetectLoss.Machine.X86_64
