import Proofs.QuicStreamTellRISCV64PutCode
import Proofs.QuicStreamTellRISCV64MarkReset
import Proofs.QuicStreamTellRISCV64PutAck
import Proofs.QuicStreamTellRISCV64MarkFin
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

def afterLate : Late → Nat
  | .fin => 526
  | .reset => 626
  | .ack => 718

def lateEndLog (b : Buffers) (count : Nat) : Late → List Event
  | .fin => markFinLog b
  | .reset => putCodeLog b (actionRecord b count) ++ markResetLog b
  | .ack => putAckLog b (actionRecord b count)

theorem lateEndLength (b : Buffers) (count : Nat) (f : Late) :
    (lateEndLog b count f).length ≤ 8 := by
  cases f <;> simp [lateEndLog,markFinLog,putCodeLog,markResetLog,putAckLog]

theorem finishLate (e : Loaded l a) (c : Children RAMMachine) (f : Late)
    (act : Active l a s (callOffset f.site.handleCall + 4))
    (bank : Installed .linuxRV a.b (f.header a.b m q state.count) (bytes a s) (staged a))
    (ptr : HeadReg s (actionRecord a.b state.count))
    (src : Snapshot a.b m q state) (ready : ListReady a.b m state.count f.size) :
    ∃ t, Route engine .linuxRV a.b c ((lateEndLog a.b state.count f).map Observation.step) s t ∧
      Active l a t (afterLate f) ∧
      Installed .linuxRV a.b (f.updated a.b m q state) (bytes a t) (staged a) := by
  have g := e.geometry
  have em : Emission a.b m (f.header a.b m q state.count) state.count f.size :=
    ready.putField g (d := 16) (by cases f <;> decide) (ready.emit g f.kind) q.stream
  have view := src.emit g em
  have entry := Installed.start .linuxRV a.b (f.header a.b m q state.count)
  obtain ⟨dst,aligned⟩ := ready.record g
  cases f with
  | fin =>
    have flag := (entry.streamField g (d := 48) (by decide)).trans view.flag
    obtain ⟨t,path,next,stored⟩ := markFin e act bank flag
    exact ⟨t,.block path (markFinScope e),next,stored⟩
  | reset =>
    have code := (entry.streamField g (d := 56) (by decide)).trans view.code
    obtain ⟨field,al⟩ := recordField (d := 24) g dst aligned (by decide) (by decide)
    obtain ⟨u,path,next,stored⟩ := putCode e act bank ptr field al code
    have body := src.emit g (Late.frame (j := .reset) (s := state) ready g q)
    have flag := ((Installed.start .linuxRV a.b (Late.reset.record a.b m q state)).streamField g
      (d := 48) (by decide)).trans body.flag
    obtain ⟨t,last,done,result⟩ := markReset e next stored flag
    rw [lateEndLog,List.map_append]
    exact ⟨t,(Route.block path (putCodeScope e field)).append (.block last (markResetScope e)),done,result⟩
  | ack =>
    have ack := (entry.streamField g (d := 112) (by decide)).trans view.acked
    have old := (entry.streamField g (d := 344) (by decide)).trans view.ackTold
    obtain ⟨field,al⟩ := recordField (d := 24) g dst aligned (by decide) (by decide)
    obtain ⟨t,path,next,stored⟩ := putAck e act bank ptr field al ack old
    exact ⟨t,.block path (putAckScope e field),next,stored⟩

def lateLog (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine) (f : Late)
    (count : Nat) (rs : RoomLog) (ys : StreamLog) :=
  lateCalls a inner rest f count rs ys ++ (lateEndLog a.b count f).map Observation.step

theorem runLate (e : Loaded l a) (z : NoticeImages a inner) (rest : Children RAMMachine) (f : Late)
    (act : Active l a s (roomStart f.site))
    (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (ok : LoopReady a.b initial m start q state tx top)
    (reserve : q.reserve = (readRequest a.b (bytes a a.initial)).reserve)
    (fits : f.size ≤ room q state) :
    ∃ rs ys t, Route engine .linuxRV a.b (noticeChildren a inner rest)
        (lateLog a inner rest f state.count rs ys) s t ∧
      Active l a t (afterLate f) ∧
      Installed .linuxRV a.b (f.updated a.b m q state) (bytes a t) (staged a) ∧
      LoopReady a.b initial (f.updated a.b m q state) start q (f.result q state) tx top ∧
      LateSeen a inner f state.count rs ys := by
  obtain ⟨rs,ys,u,path,next,stored,ptr,seen⟩ := produce e z rest f act bank ok reserve fits
  obtain ⟨t,last,done,result⟩ := finishLate e (noticeChildren a inner rest) f next stored ptr ok.fields
    (f.ready ok.list fits)
  exact ⟨rs,ys,t,path.append last,done,result,ok.notify e.geometry fits,seen⟩

end Quic.StreamTell.RISCV64
