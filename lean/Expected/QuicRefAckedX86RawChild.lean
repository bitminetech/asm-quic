import Expected.QuicRefAckedX86Child
import Expected.QuicRefAckedChild
import Expected.QuicStreamAckedX86Execution

namespace Quic.RefAcked.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

variable {os : OS} {l : Load os.profile}


variable (a : Invocation os) (d : Children l)
variable (links : StreamAcked.Registered.Children (d.load .stream))

/- Raw execution of the stream child. The start state determines every
    pointer, before imposing any semantic preconditions on the request. -/
namespace RawStream

def offset (u : Cpu) :=
  (StreamAcked.Registered.request (bytes u.mem) (streamArgs a d u)).stream

def move (u : Cpu) (b : Bool) (s t : Cpu) :=
  let p := StreamAcked.Registered.moveLayout (streamArgs a d u) os.profile b
  ∃ es, StreamAdvance.X86_64.FullSteps p.entry (p.rangesPC os.profile) p.heapEntry es s t ∧
    StreamAcked.X86_64.pcOf t = some p.ret

def loss (u s t : Cpu) :=
  let p := StreamAcked.Registered.lossLayout (streamArgs a d u) os.profile (offset a d u)
  SetLossTimer.RFC9002.First (StreamLoss.X86_64.advance p) (fun u => u.rip = p.ret) s t

def execute (u : Cpu) (k : Option StreamAcked.Registered.Site) (s t : Cpu) : Prop :=
  match k with
  | none => ∃ ev, StreamAcked.X86_64.Steps (streamArgs a d u).entry [ev] s t
  | some .insert => StreamAcked.X86_64.rawAdd links .insert s t
  | some .replace => StreamAcked.X86_64.rawAdd links .replace s t
  | some .drain => move a d u true s t
  | some .advance => move a d u false s t
  | some .retry => loss a d u s t

def stepAt (u s t : Cpu) :=
  ∃ k, StreamAcked.Registered.Location (streamArgs a d u) links
    (StreamAcked.X86_64.pcOf s) (StreamAcked.X86_64.linkOf s) k ∧ execute a d links u k s t

end RawStream

def streamRaw (u t : Cpu) :=
  StreamAcked.Registered.Path (RawStream.stepAt a d links u) u t ∧
    StreamAcked.X86_64.pcOf t = some (streamArgs a d u).ret

def StreamRun (u : Cpu) (log : StreamAcked.X86_64.History) (t : Cpu) :=
  ∃ (i : StreamAcked.Registered.Input (bytes u.mem) (streamArgs a d u))
    (z : StreamAcked.X86_64.Deployment (d.load .stream) (streamInvoke a d u i)),
    z.children = links ∧ StreamAcked.X86_64.Ready (d.load .stream) (streamInvoke a d u i) z ∧
      StreamAcked.X86_64.Checked (streamInvoke a d u i) z log t ∧ streamRaw a d links u t

end Quic.RefAcked.X86_64
