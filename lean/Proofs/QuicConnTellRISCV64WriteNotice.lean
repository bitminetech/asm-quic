import Proofs.QuicConnTellRISCV64Notices
import Proofs.QuicConnTellNoticeState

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

variable {j : NoticeSite} {q : Request} {c : Cursor} {m : Bytes}
    {slots : List (Nat × Address)}

def publishedPC : NoticeSite → Nat
  | .opened => 226
  | _ => 504

theorem chargeTerminal (a : Invocation) (rest : Children RAMMachine) (record : Address)
    (known : Bool) (w : rest.Log → Nat) :
    cost (noticeWeight (rest := rest) w a) ((terminalLog a.b record known).map Observation.step) ≤ 10 := by
  rw [costSteps]
  cases known
  · exact (show 10 ≤ 10 by decide)
  · exact (show 9 ≤ 10 by decide)

theorem writeNotice (e : Loaded l a) (z : NoticeImages a) (rest : Children RAMMachine)
    (act : Active l a s (roomFitsPC j)) (bank : Installed .linuxRV a.b m (bytes a s) slots)
    (space : ActionSpace .linuxRV slots) (fresh : CopySpace .linuxRV slots)
    (ready : ListReady a.b m c.count j.size) (data : Details a.b m q c) :
    ∃ log t, Route engine .linuxRV a.b (noticeChildren a rest) (publishLog a rest j c.count q.key.length log) s t ∧
      Active l a t (publishedPC j) ∧ Installed .linuxRV a.b (notification a.b m q c j) (bytes a t) slots ∧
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

end Quic.ConnTell.RISCV64
