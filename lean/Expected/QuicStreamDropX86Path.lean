import Expected.QuicStreamDropWindow
import Expected.QuicStreamDropX86
import Expected.QuicStreamDropRxX86
import Expected.QuicHeapFreeX86

namespace Quic.StreamDrop.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamDrop.Registered

inductive FullSteps (wrapper receiver callee : Address) : List Event → Cpu → Cpu → Prop where
  | stop (s : Cpu) : FullSteps wrapper receiver callee [] s s
  | wrapper {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = addr wrapper off)
      (live : s.ms = none) (loaded : fetch wrapper off s = some i)
      (tail : FullSteps wrapper receiver callee events (step i s) t) :
      FullSteps wrapper receiver callee (observe wrapper off s :: events) s t
  | callee {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ Quic.HeapFree.X86_64.sites) (pc : s.rip = addr callee off)
      (live : s.ms = none) (loaded : Quic.HeapFree.X86_64.fetch callee s = some i)
      (tail : FullSteps wrapper receiver callee events (step i s) t) :
      FullSteps wrapper receiver callee (Quic.HeapFree.X86_64.observe callee off s :: events) s t
  | receiver {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ StreamDropRx.Registered.x86Sites) (pc : s.rip = addr receiver off)
      (live : s.ms = none) (loaded : StreamDropRx.X86_64.fetch receiver off s = some i)
      (tail : FullSteps wrapper receiver callee events (step i s) t) :
      FullSteps wrapper receiver callee (StreamDropRx.X86_64.observe receiver off s :: events) s t

end Quic.StreamDrop.X86_64
