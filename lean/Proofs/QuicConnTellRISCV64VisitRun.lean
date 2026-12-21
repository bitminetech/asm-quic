import Expected.QuicConnTellRISCV64VisitCall
import Proofs.QuicConnTellVisitRaw
import Proofs.QuicConnTellVisitLayout
import Proofs.QuicStreamTellRISCV64Paired
import Proofs.QuicStreamTellDelivery
import Proofs.QuicConnTellRISCV64VisitSetup

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

variable {z : VisitLinks .linuxRV} {prior tx : List Nat} {x : Stream} {xs : List Stream}
    {t : RAMMachine} {log : VisitLog} {top : StreamFree.Shape} {dst : Bytes}

theorem visitFirst (h : visitRun a z s t) :
    let d := visitInput a z s prior x xs tx
    StreamTell.Registered.First StreamTell.RISCV64.engine .linuxRV d.b (StreamTell.RISCV64.allCalls d z.inner z.deps) s t := by
  obtain ⟨pr,y,ys,send,run⟩ := h
  apply streamFirst (b' := (visitInput a z s prior x xs tx).b) (b := (visitInput a z s pr y ys send).b)
    (a := StreamTell.RISCV64.allCalls (visitInput a z s pr y ys send) z.inner z.deps)
    rfl rfl rfl _ run
  intro k u v raw
  cases k <;> first | exact raw | skip
  obtain ⟨es,⟨machine,eq,path,pc⟩,before⟩ := raw
  have same : v = machine := congrArg StreamCredit.RISCV64.Guest.machine eq
  subst machine
  exact ⟨es,⟨v,rfl,path,pc⟩,before⟩

def VisitDone (a : Invocation) (z : VisitLinks .linuxRV) (s : RAMMachine) (prior : List Nat)
    (x : Stream) (xs : List Stream) (tx : List Nat) (top : StreamFree.Shape)
    (log : VisitLog) (t : RAMMachine) (dst : Bytes) :=
  let d := visitInput a z s prior x xs tx
  StreamTell.RISCV64.Completed d z.inner z.deps top
    (StreamTell.Registered.openMode (StreamTell.Registered.readRequest d.b (bytes a s)) (StreamTell.Registered.readState d.b (bytes a s) x.queue)) log t dst

theorem visitNested (rest : Children RAMMachine) (atPC : engine.pc s = some (a.b.child .streamTell))
    (entry : StreamTell.RISCV64.Loaded (a.calls (visitSite .linuxRV)) (visitInput a z s prior x xs tx))
    (images : StreamTell.RISCV64.Images (visitInput a z s prior x xs tx) z.inner z.deps)
    (done : VisitDone a z s prior x xs tx top log t dst) :
    Route engine .linuxRV a.b (visitChildren a z rest) [.nested .streamTell (.inl log)] s t := by
  have usedVisit : used .linuxRV .streamTell := List.mem_map.mpr
    ⟨callSite (visitSite .linuxRV),List.get_mem _ _,(visitWindow _).1⟩
  unfold VisitDone at done
  obtain ⟨actual,unique⟩ := StreamTell.RISCV64.Completed.first done entry
  exact .call .streamTell usedVisit atPC ⟨prior,x,xs,tx,actual⟩ ⟨prior,x,xs,tx,entry,images,done.route⟩
    (fun u other => unique u (visitFirst (a := a) (z := z) other))

theorem visitDelivery (done : VisitDone a z s prior x xs tx top log t dst)
    (g : StreamTell.Registered.Geometry .linuxRV (z.args a.b a.calls prior x xs)) :
    StreamTell.Registered.Delivery .linuxRV (z.args a.b a.calls prior x xs) (bytes a s) (bytes a t) x.queue tx := by
  unfold VisitDone at done
  exact StreamTell.Registered.delivery g done.result.list done.result.flag done.changes

end Quic.ConnTell.RISCV64
