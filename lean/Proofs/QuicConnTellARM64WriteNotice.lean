import Proofs.QuicConnTellARM64Notices
import Proofs.QuicConnTellNoticeState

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

variable {j : NoticeSite} {q : Request} {c : Cursor} {m : Bytes}
    {slots : List (Nat × Address)}

def publishedPC : NoticeSite → Nat
  | .opened => 268
  | _ => 636

theorem chargeTerminal (a : Invocation os) (rest : Children Arm64.State) (record : Address)
    (known : Bool) (w : rest.Log → Nat) :
    cost (noticeWeight (rest := rest) w a) ((terminalLog a.b record known).map Observation.step) ≤ 10 := by
  rw [costSteps]
  cases known
  · exact (show 10 ≤ 10 by decide)
  · exact (show 9 ≤ 10 by decide)

theorem writeNotice (e : Loaded l a) (z : NoticeImages a) (rest : Children Arm64.State)
    (act : Active a s (roomFitsPC j)) (bank : Installed os.profile a.b m (bytes s.mem) slots)
    (space : ActionSpace os.profile slots) (fresh : CopySpace os.profile slots)
    (ready : ListReady a.b m c.count j.size) (data : Details a.b m q c) :
    ∃ log t, Route engine os.profile a.b (noticeChildren a rest) (publishLog a rest j c.count q.key.length log) s t ∧
      Active a t (publishedPC j) ∧ Installed os.profile a.b (notification a.b m q c j) (bytes t.mem) slots ∧
      observedHandle a j (actionRecord a.b c.count) log ∧
      ∀ w : rest.Log → Nat, cost (noticeWeight (rest := rest) w a)
        (publishLog a rest j c.count q.key.length log) ≤ 1313 := by
  have g := e.geometry
  have room := ready.recordRoom g
  obtain ⟨u,path,a0,p0,b0,len⟩ := allocate e z.action (noticeTail a rest) act bank space ready
  have run := includeAllocation (noticeTail a rest) path
  have d0 := data.post g j.kind c.count j.size
  have paid (w : rest.Log → Nat) : cost (noticeWeight (rest := rest) w a) (allocated a rest j c.count) ≤ 132 :=
    boundInject Sum.inr _ _ (allocateCost a j (noticeTail a rest) c.count
      (Sum.elim List.length (Sum.elim List.length w)) len)
  cases j
  · have dst := room.field g (i := 16) (by decide)
    obtain ⟨log,v,handle,a1,p1,b1,bound,start,seen⟩ :=
      publishConn (closing := false) e z.handle (copyChildren a rest) a0 p0 d0.handle b0 dst
        (room.align g (i := 16) (by decide) (by decide))
    have d1 := d0.store g dst q.connection
    have path1 := run.append (includeConn rest handle)
    have cost1 (w : rest.Log → Nat) : cost (noticeWeight (rest := rest) w a)
        (handled a rest false log) ≤ 17 :=
      boundInject (fun x => Sum.inr (Sum.inr x)) _ _
        (connCost (closing := false) a (copyChildren a rest) log (Sum.elim List.length w) bound)
    obtain ⟨t,path2,last,out,first,second⟩ := fillOpening e z.copy rest a1 p1 room fresh b1 d1
    refine ⟨log,t,path1.append (includeOpening rest path2),last,out,⟨start,v,seen⟩,?_⟩
    intro w
    have cost2 : cost (noticeWeight (rest := rest) w a) (filled a rest (actionRecord a.b c.count) q.key.length) ≤ 1164 :=
      boundInject (fun x => Sum.inr (Sum.inr (Sum.inr x))) _ _
        (openingCost a rest _ _ w data.small first second)
    exact boundAppend (boundAppend (paid w) (cost1 w)) cost2
  · obtain ⟨t,path2,last,out⟩ := terminalFields false e a0 p0 room b0 d0
    refine ⟨[],t,run.append (.block path2 (terminalScope e room false)),last,out,rfl,?_⟩
    intro w
    exact Nat.le_trans (boundAppend (paid w)
      (chargeTerminal a rest (actionRecord a.b c.count) false w)) (by decide)
  · have dst := room.field g (i := 16) (by decide)
    obtain ⟨log,v,handle,a1,p1,b1,bound,start,seen⟩ :=
      publishConn (closing := true) e z.handle (copyChildren a rest) a0 p0 d0.handle b0 dst
        (room.align g (i := 16) (by decide) (by decide))
    have d1 := d0.store g dst q.connection
    have path1 := run.append (includeConn rest handle)
    have cost1 (w : rest.Log → Nat) : cost (noticeWeight (rest := rest) w a)
        (handled a rest true log) ≤ 17 :=
      boundInject (fun x => Sum.inr (Sum.inr x)) _ _
        (connCost (closing := true) a (copyChildren a rest) log (Sum.elim List.length w) bound)
    obtain ⟨t,path2,last,out⟩ := terminalFields true e a1 p1 room b1 d1
    refine ⟨log,t,path1.append (.block path2 (terminalScope e room true)),last,out,⟨start,v,seen⟩,?_⟩
    intro w
    exact Nat.le_trans (boundAppend (boundAppend (paid w) (cost1 w))
      (chargeTerminal a rest (actionRecord a.b c.count) true w)) (by decide)

end Quic.ConnTell.ARM64
