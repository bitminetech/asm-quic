import Proofs.QuicStreamTellRISCV64OpenEnd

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

variable {kind : Address} {count n : Nat}

variable {inner : Load .linuxRV} {mode : OpenMode}

structure NoticeImages (a : Invocation) (inner : Load .linuxRV) : Prop where
  room : RoomImage a
  action : ActionImage a
  stream : StreamImage a inner
  connection : ConnImage a

def openLog (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine) (mode : OpenMode)
    (count : Nat) (rs : RoomLog) (xs : StreamLog) (ys : ConnHandleLog) :
    List (Observation (noticeChildren a inner rest).Log) :=
  openingCalls a inner rest mode count rs xs ys ++ (finishOpenLog a.b count).map Observation.step

def openMemory (a : Invocation) :=
  opened a.b (bytes a a.initial) (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue).count (flags (readState a.b (bytes a a.initial) a.queue))

structure Published (l : Load .linuxRV) (a : Invocation) (inner : Load .linuxRV) (rest : Children RAMMachine)
    (mode : OpenMode) (rs : RoomLog) (xs : StreamLog) (ys : ConnHandleLog) (t : RAMMachine) : Prop where
  route : Route engine .linuxRV a.b (noticeChildren a inner rest)
    (openLog a inner rest mode (readState a.b (bytes a a.initial) a.queue).count rs xs ys) a.initial t
  active : Active l a t 178
  bank : Installed .linuxRV a.b (openMemory a) (bytes a t) (staged a)
  checked : CheckedRoom a .opened rs
  seen : BothSeen a inner (actionRecord a.b (readState a.b (bytes a a.initial) a.queue).count) xs ys
  costAction : (actionTrace a NoticeSite.opened.index (readState a.b (bytes a a.initial) a.queue).count 40).length ≤ 31

theorem runOpen (e : Loaded l a) (z : NoticeImages a inner) (rest : Children RAMMachine)
    (h : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) mode) (ok : Opening mode)
    (enough : 40 ≤ room (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue)) :
    ∃ rs xs ys t, Published l a inner rest mode rs xs ys t := by
  obtain ⟨input⟩ := e.fields
  obtain ⟨rs,xs,ys,u,first,act,ptr,bank,checked,seen,bound⟩ :=
    openingHandles e z.room z.action z.stream z.connection rest h ok enough
  have fields := ((input.source e.geometry).ready input.valid.aligned enough
    (by decide) (by decide)).openFields e.geometry a.queue
  obtain ⟨t,path,active,final⟩ := finishOpen e act ptr fields bank
  exact ⟨rs,xs,ys,t,first.append (.block path (finishOpenScope e fields)),active,final,checked,seen,bound⟩

theorem openLogSame {other : Invocation} (rest : Children RAMMachine) (mode : OpenMode) (count : Nat)
    (rs : RoomLog) (xs : StreamLog) (ys : ConnHandleLog)
    (same : a.b = other.b) (links : a.calls = other.calls) :
    openLog a inner rest mode count rs xs ys = openLog other inner rest mode count rs xs ys := by
  unfold openLog openingCalls decisionLog queryLog allocateLog appendLog actionTrace bothLog streamLog connLog
  rw [same,links]
  rfl

theorem pairOpen {other : Invocation} {l' : Load .linuxRV} (rest : Children RAMMachine)
    (left : Loaded l a) (right : Loaded l' other) (same : a.b = other.b) (links : a.calls = other.calls)
    (z : NoticeImages a inner) (z' : NoticeImages other inner) (ok : Opening mode)
    (one : OnEntry (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue) mode)
    (two : OnEntry (readRequest other.b (bytes other other.initial)) (readState other.b (bytes other other.initial) other.queue) mode)
    (enough : 40 ≤ room (readRequest a.b (bytes a a.initial)) (readState a.b (bytes a a.initial) a.queue))
    (enough' : 40 ≤ room (readRequest other.b (bytes other other.initial)) (readState other.b (bytes other other.initial) other.queue))
    (counts : (readState a.b (bytes a a.initial) a.queue).count = (readState other.b (bytes other other.initial) other.queue).count) :
    ∃ rs xs ys t u, Published l a inner rest mode rs xs ys t ∧
      Published l' other inner rest mode rs xs ys u ∧
      Route engine .linuxRV other.b (noticeChildren other inner rest)
        (openLog a inner rest mode (readState a.b (bytes a a.initial) a.queue).count rs xs ys) other.initial u := by
  obtain ⟨rs,xs,ys,t,ht⟩ := runOpen left z rest one ok enough
  obtain ⟨rs',xs',ys',u,hu⟩ := runOpen right z' rest two ok enough'
  obtain rfl := ht.checked.same hu.checked same links
  have seen := ht.seen
  rw [counts,same] at seen
  obtain ⟨rfl,rfl⟩ := seen.pair hu.seen same links
  refine ⟨_,_,_,t,u,ht,hu,?_⟩
  rw [openLogSame rest mode _ _ _ _ same links,counts]
  exact hu.route

end Quic.StreamTell.RISCV64
