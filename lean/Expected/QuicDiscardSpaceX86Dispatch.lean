import Expected.QuicDiscardSpaceX86Checked

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

variable {os : OS} {l : Load os.profile}

private def retirementAt (d : Children l) (s t : Cpu) : Prop :=
  SetLossTimer.RFC9002.First (DropSpaceRecords.X86_64.advance (d.load .records).actualEntry)
    (fun u => u.rip = (continuation (d.load .records))) s t

private def rawAt (b : Buffers) (d : Children l) (k : Option Site) (s t : Cpu) : Prop :=
  match k with
  | none => ∃ ev, Steps b.entry [ev] s t
  | some .space => spaceRaw (d.load .space) s t
  | some .records => retirementAt d s t
  | some .tx => freeRaw d .send s t
  | some .rx => freeRaw d .receive s t
  | some .timer => timerRaw d s t

def rawStep (b : Buffers) (d : Children l) (s t : Cpu) :=
  ∃ k, Location b d (pcOf s) (linkOf s) k ∧ rawAt b d k s t

/-- First return to the caller. Only the instruction semantics, dispatch
    addresses and return link enter this relation. -/
def nestedRaw (b : Buffers) (d : Children l) (s t : Cpu) :=
  StreamAcked.Registered.Path (rawStep b d) s t ∧ pcOf t = some b.ret

end Quic.DiscardSpace.Machine.X86_64
