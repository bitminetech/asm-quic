import Expected.QuicStreamAckedARM64Checked
import Expected.QuicStreamAckedRaw

namespace Quic.StreamAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

variable {os : OS} {l : Load os.profile} {d : Children l}

def pcOf (s : State) : Option Address := some s.pc
def linkOf (s : State) : Option Address := some (reg s 30)

variable (a : Invocation os) (d : Children l)

def rawAdd (k : Site) (s t : State) :=
  ∃ es, RangesAdd.Registered.Runs (insertModel os) (d.load k) s es t ∧
    (insertModel os).complete (d.load k) s t

def rawMove (b : Bool) (s t : State) :=
  let p := moveLayout (buffers a) os.profile b
  ∃ es, StreamAdvance.ARM64.FullSteps p.entry (p.rangesPC os.profile) p.heapEntry es s t ∧
    pcOf t = some p.ret

def rawLoss (s t : State) :=
  let p := lossBuffers a
  SetLossTimer.RFC9002.First StreamLoss.ARM64.advance (fun u => u.pc = p.ret) s t

def execute (k : Option Site) (s t : State) : Prop :=
  match k with
  | none => ∃ ev, Steps (buffers a).entry [ev] s t
  | some .insert => rawAdd d .insert s t
  | some .replace => rawAdd d .replace s t
  | some .drain => rawMove a true s t
  | some .advance => rawMove a false s t
  | some .retry => rawLoss a s t

def stepAt (s t : State) :=
  ∃ k, Location (buffers a) d (pcOf s) (linkOf s) k ∧ execute a d k s t

def rawReturn (t : State) :=
  Path (stepAt a d) a.initial t ∧ pcOf t = some (buffers a).ret

end Quic.StreamAcked.ARM64
