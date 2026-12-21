import Expected.QuicConnTellARM64VisitCall
import Proofs.QuicConnTellVisitRaw
import Proofs.QuicConnTellVisitLayout
import Proofs.QuicStreamTellARM64Paired
import Proofs.QuicStreamTellDelivery
import Proofs.QuicConnTellARM64VisitSetup

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}

variable {z : VisitLinks os.profile} {prior tx : List Nat} {x : Stream} {xs : List Stream}
    {t : Arm64.State} {log : VisitLog} {top : StreamFree.Shape} {dst : Bytes}

theorem visitFirst (h : visitRun a z s t) :
    let d := visitInput a z s prior x xs tx
    StreamTell.Registered.First StreamTell.ARM64.engine os.profile d.b (StreamTell.ARM64.allCalls d z.inner z.deps) s t := by
  obtain ⟨pr,y,ys,send,run⟩ := h
  apply streamFirst (b' := (visitInput a z s prior x xs tx).b) (b := (visitInput a z s pr y ys send).b)
    (a := StreamTell.ARM64.allCalls (visitInput a z s pr y ys send) z.inner z.deps)
    rfl rfl rfl _ run
  intro k u v raw
  cases k <;> first | exact raw | skip

def VisitDone (a : Invocation os) (z : VisitLinks os.profile) (s : Arm64.State) (prior : List Nat)
    (x : Stream) (xs : List Stream) (tx : List Nat) (top : StreamFree.Shape)
    (log : VisitLog) (t : Arm64.State) (dst : Bytes) :=
  let d := visitInput a z s prior x xs tx
  StreamTell.ARM64.Completed d z.inner z.deps top
    (StreamTell.Registered.openMode (StreamTell.Registered.readRequest d.b (bytes s.mem)) (StreamTell.Registered.readState d.b (bytes s.mem) x.queue)) log t dst

theorem visitNested (rest : Children Arm64.State) (atPC : engine.pc s = some (a.b.child .streamTell))
    (entry : StreamTell.ARM64.Loaded (a.calls (visitSite os.profile)) (visitInput a z s prior x xs tx))
    (images : StreamTell.ARM64.Images (visitInput a z s prior x xs tx) z.inner z.deps)
    (done : VisitDone a z s prior x xs tx top log t dst) :
    Route engine os.profile a.b (visitChildren a z rest) [.nested .streamTell (.inl log)] s t := by
  have usedVisit : used os.profile .streamTell := List.mem_map.mpr
    ⟨callSite (visitSite os.profile),List.get_mem _ _,(visitWindow _).1⟩
  unfold VisitDone at done
  obtain ⟨actual,unique⟩ := StreamTell.ARM64.Completed.first done entry
  exact .call .streamTell usedVisit atPC ⟨prior,x,xs,tx,actual⟩ ⟨prior,x,xs,tx,entry,images,done.route⟩
    (fun u other => unique u (visitFirst (a := a) (z := z) other))

theorem visitDelivery (done : VisitDone a z s prior x xs tx top log t dst)
    (g : StreamTell.Registered.Geometry os.profile (z.args a.b a.calls prior x xs)) :
    StreamTell.Registered.Delivery os.profile (z.args a.b a.calls prior x xs) (bytes s.mem) (bytes t.mem) x.queue tx := by
  unfold VisitDone at done
  exact StreamTell.Registered.delivery g done.result.list done.result.flag done.changes

end Quic.ConnTell.ARM64
