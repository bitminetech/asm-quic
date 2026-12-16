import Expected.QuicStreamAckedX86Checked
import Expected.QuicStreamAckedRaw

namespace Quic.StreamAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

variable {os : OS} {l : Load os.profile} {d : Children l}

def pcOf (s : Cpu) : Option Address := some s.rip
def linkOf (s : Cpu) : Option Address := some (s.mem.readSize .q s.regs.rsp)

variable (a : Invocation os) (d : Children l)

def rawAdd (k : Site) (s t : Cpu) :=
  ∃ es, RangesAdd.Registered.Runs (insertModel os) (d.load k) s es t ∧
    (insertModel os).complete (d.load k) s t

def rawMove (b : Bool) (s t : Cpu) :=
  let p := moveLayout (buffers a) os.profile b
  ∃ es, StreamAdvance.X86_64.FullSteps p.entry (p.rangesPC os.profile) p.heapEntry es s t ∧
    pcOf t = some p.ret

def rawLoss (s t : Cpu) :=
  let p := lossBuffers a
  SetLossTimer.RFC9002.First (StreamLoss.X86_64.advance p) (fun u => u.rip = p.ret) s t

def execute (k : Option Site) (s t : Cpu) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .insert => rawAdd d .insert s t
  | some .replace => rawAdd d .replace s t
  | some .drain => rawMove a true s t
  | some .advance => rawMove a false s t
  | some .retry => rawLoss a s t

def stepAt (s t : Cpu) :=
  ∃ k, Location (buffers a) d (pcOf s) (linkOf s) k ∧ execute a d k s t

def rawReturn (t : Cpu) :=
  Path (stepAt a d) a.initial t ∧ pcOf t = some (buffers a).ret

end Quic.StreamAcked.X86_64
