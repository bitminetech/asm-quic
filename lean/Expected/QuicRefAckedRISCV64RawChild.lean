import Expected.QuicRefAckedRISCV64Child
import Expected.QuicRefAckedChild
import Expected.QuicStreamAckedRISCV64Execution

noncomputable section
namespace Quic.RefAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

variable {l : Load .linuxRV}


variable (a : Invocation) (d : Children l)
variable (links : StreamAcked.Registered.Children (d.load .stream))

/- Raw execution of the stream child. The start state determines every
    pointer, before imposing any semantic preconditions on the request. -/
namespace RawStream

def offset (u : RAMMachine) :=
  (StreamAcked.Registered.request (mappedBytesView a.physical u) (streamArgs a d u)).stream

def insertCall (u s : RAMMachine) : RangesAdd.RISCV64.Invocation :=
  let c := streamArgs a d u
  let list := c.listPtr (offset a d u)
  ⟨s,fun v => some (a.physical v),mapping a,a.footprint,list,c.arg .linuxRV,a.physical list⟩

def add (u : RAMMachine) (k : StreamAcked.Registered.Site) (s t : RAMMachine) :=
  let model := StreamAcked.RISCV64.insertModel
  ∃ es, RangesAdd.Registered.Runs model (links.load k) (insertCall a d u s) es t ∧
    model.complete (links.load k) (insertCall a d u s) t

def move (u : RAMMachine) (b : Bool) (s t : RAMMachine) :=
  let p := StreamAcked.Registered.moveLayout (streamArgs a d u) .linuxRV b
  ∃ es, StreamAdvance.RISCV64.FullSteps p.entry (p.rangesPC .linuxRV) p.heapEntry es s t ∧
    StreamAcked.RISCV64.pcOf t = some p.ret

def loss (u s t : RAMMachine) :=
  let p := StreamAcked.Registered.lossLayout (streamArgs a d u) .linuxRV (offset a d u)
  SetLossTimer.RFC9002.First (StreamLoss.RVBody.advance p) (fun u => StreamAcked.RISCV64.pcOf u = some p.ret) s t

def execute (u : RAMMachine) (k : Option StreamAcked.Registered.Site) (s t : RAMMachine) : Prop :=
  match k with
  | none => ∃ ev, StreamAcked.RISCV64.Steps (streamArgs a d u).entry [ev] s t
  | some .insert => add a d links u .insert s t
  | some .replace => add a d links u .replace s t
  | some .drain => move a d u true s t
  | some .advance => move a d u false s t
  | some .retry => loss a d u s t

def stepAt (u s t : RAMMachine) :=
  ∃ k, StreamAcked.Registered.Location (streamArgs a d u) links
    (StreamAcked.RISCV64.pcOf s) (StreamAcked.RISCV64.linkOf s) k ∧ execute a d links u k s t

end RawStream

def streamRaw (u t : RAMMachine) :=
  StreamAcked.Registered.Path (RawStream.stepAt a d links u) u t ∧
    StreamAcked.RISCV64.pcOf t = some (streamArgs a d u).ret

def StreamRun (u : RAMMachine) (log : StreamAcked.RISCV64.History) (t : RAMMachine) :=
  ∃ (i : StreamAcked.Registered.Input (mappedBytesView a.physical u) (streamArgs a d u))
    (z : StreamAcked.RISCV64.Deployment (d.load .stream) (streamInvoke a d u i)),
    z.children = links ∧ StreamAcked.RISCV64.Ready (d.load .stream) (streamInvoke a d u i) z ∧
      StreamAcked.RISCV64.Checked (streamInvoke a d u i) z log t ∧ streamRaw a d links u t

end Quic.RefAcked.RISCV64
