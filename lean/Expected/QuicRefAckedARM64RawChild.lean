import Expected.QuicRefAckedARM64Child
import Expected.QuicRefAckedChild
import Expected.QuicStreamAckedARM64Execution

namespace Quic.RefAcked.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

variable {os : OS} {l : Load os.profile}


variable (a : Invocation os) (d : Children l)
variable (links : StreamAcked.Registered.Children (d.load .stream))

/- Raw execution of the stream child. The start state determines every
    pointer, before imposing any semantic preconditions on the request. -/
namespace RawStream

def offset (u : State) :=
  (StreamAcked.Registered.request (bytes u.mem) (streamArgs a d u)).stream

def move (u : State) (b : Bool) (s t : State) :=
  let p := StreamAcked.Registered.moveLayout (streamArgs a d u) os.profile b
  ∃ es, StreamAdvance.ARM64.FullSteps p.entry (p.rangesPC os.profile) p.heapEntry es s t ∧
    StreamAcked.ARM64.pcOf t = some p.ret

def loss (u s t : State) :=
  let p := StreamAcked.Registered.lossLayout (streamArgs a d u) os.profile (offset a d u)
  SetLossTimer.RFC9002.First StreamLoss.ARM64.advance (fun u => u.pc = p.ret) s t

def execute (u : State) (k : Option StreamAcked.Registered.Site) (s t : State) : Prop :=
  match k with
  | none => ∃ ev, StreamAcked.ARM64.Steps (streamArgs a d u).entry [ev] s t
  | some .insert => StreamAcked.ARM64.rawAdd links .insert s t
  | some .replace => StreamAcked.ARM64.rawAdd links .replace s t
  | some .drain => move a d u true s t
  | some .advance => move a d u false s t
  | some .retry => loss a d u s t

def stepAt (u s t : State) :=
  ∃ k, StreamAcked.Registered.Location (streamArgs a d u) links
    (StreamAcked.ARM64.pcOf s) (StreamAcked.ARM64.linkOf s) k ∧ execute a d links u k s t

end RawStream

def streamRaw (u t : State) :=
  StreamAcked.Registered.Path (RawStream.stepAt a d links u) u t ∧
    StreamAcked.ARM64.pcOf t = some (streamArgs a d u).ret

def StreamRun (u : State) (log : StreamAcked.ARM64.History) (t : State) :=
  ∃ (i : StreamAcked.Registered.Input (bytes u.mem) (streamArgs a d u))
    (z : StreamAcked.ARM64.Deployment (d.load .stream) (streamInvoke a d u i)),
    z.children = links ∧ StreamAcked.ARM64.Ready (d.load .stream) (streamInvoke a d u i) z ∧
      StreamAcked.ARM64.Checked (streamInvoke a d u i) z log t ∧ streamRaw a d links u t

end Quic.RefAcked.ARM64
