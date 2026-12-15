import Expected.QuicStreamAdvanceX86
import Expected.QuicStreamAdvanceModel
import Expected.QuicRangesRemoveX86Baseline

namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

def removeWidth (b pc : Address) : Nat :=
  let off := (pc-b).toNat
  ((Quic.RangesRemove.X86_64.offsets ++ [73]).find? (off < ·)).getD off - off

def removeEvent (base : Address) (e : Quic.RangesRemove.X86_64.Event) : Event :=
  let access := (Quic.RangesRemove.X86_64.registered .linux).data e
  ⟨e.pc,removeWidth base e.pc,match access with
    | none => []
    | some (.read v w) => [(.read,v,w)]
    | some (.write v w) => [(.write,v,w)]⟩

inductive FullSteps (wrapper deletion callee : Address) : List Event → Cpu → Cpu → Prop where
  | stop (s : Cpu) : FullSteps wrapper deletion callee [] s s
  | wrapper {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ x86Sites) (pc : s.rip = addr wrapper off)
      (live : s.ms = none) (loaded : fetch wrapper off s = some i)
      (tail : FullSteps wrapper deletion callee events (step i s) t) :
      FullSteps wrapper deletion callee (observe wrapper off s :: events) s t
  | callee {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ Quic.HeapFree.X86_64.sites) (pc : s.rip = addr callee off)
      (live : s.ms = none) (loaded : Quic.HeapFree.X86_64.fetch callee s = some i)
      (tail : FullSteps wrapper deletion callee events (step i s) t) :
      FullSteps wrapper deletion callee (Quic.HeapFree.X86_64.observe callee off s :: events) s t
  | removal {s t : Cpu} {off : Nat} {i : Instr} {events : List Event}
      (site : off ∈ Quic.RangesRemove.X86_64.offsets) (pc : s.rip = addr deletion off)
      (live : s.ms = none) (loaded : Quic.RangesRemove.X86_64.fetch deletion s = some i)
      (tail : FullSteps wrapper deletion callee events (step i s) t) :
      FullSteps wrapper deletion callee (removeEvent deletion (Quic.RangesRemove.X86_64.observe deletion s off) :: events) s t

end Quic.StreamAdvance.X86_64
