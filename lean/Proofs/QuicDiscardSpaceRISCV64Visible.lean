import Proofs.QuicDiscardSpaceRISCV64TimerCompare
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {b : Invocation} {l' : Load .linuxRV} {z : Deployment l a} {z' : Deployment l' b}

set_option maxHeartbeats 540000
variable {d : Children l} {d' : Children l'}

theorem observed_children (le : Loaded l a) (re : Loaded l' b) (buf : buffers a = buffers b)
    (d : Children l) (d' : Children l') (k : Site) :
    (d.load k).actualEntry = (d'.load k).actualEntry ∧
    continuation (d.load k) = continuation (d'.load k) := by
  rw [destination (bound_calls le d),destination (bound_calls re d'),
    continuation_eq (bound_calls le d),continuation_eq (bound_calls re d'),buf]
  exact ⟨rfl,rfl⟩

theorem observed_free (le : Loaded l a) (re : Loaded l' b) (buf : buffers a = buffers b)
    (d : Children l) (d' : Children l') (k : BufferKind) :
    freeBuffers (buffers a) d k = freeBuffers (buffers b) d' k := by
  obtain ⟨dest,link⟩ := observed_children le re buf d d' k.site
  unfold freeBuffers
  rw [dest,link,buf]

theorem observed_records (le : Loaded l a) (re : Loaded l' b) (buf : buffers a = buffers b)
    (d : Children l) (d' : Children l') (same : FirstAgrees a.input b.input) :
    recordTrace a d = recordTrace b d' := by
  obtain ⟨dest,link⟩ := observed_children le re buf d d' .records
  have layout : recordBuffers (buffers a) d = recordBuffers (buffers b) d' := by
    unfold recordBuffers
    rw [dest,link,buf]
  apply congrArg DropSpaceRecords.RISCV64.schedule.events
  have agree := same.records (recordBuffers (buffers a) d)
  refine agree.trans ?_
  exact congrArg (fun p => recordKey p (arena b b.initial) (requestBytes (bytes b b.initial) (buffers b))) layout

theorem observed_position (same : Agrees a.input b.input) : pn a = pn b := by
  have c : connection a = connection b := same.conn
  have key : space a = space b := same.space
  unfold pn spaceResult
  rw [c,key]

theorem observed_prefix (buf : buffers a = buffers b) : leadLog a = leadLog b := by
  unfold leadLog pnTrace pnKey
  rw [buf]

theorem Shown.unique {log log' : History} (le : Ready l a z) (re : Ready l' b z')
    (same : Agrees a.input b.input) (left : Shown a z log) (right : Shown b z' log') :
    log = log' := by
  have flags : repeated a = repeated b := same.flag
  have p : buffers a = buffers b := same.buffers
  have lead := observed_prefix p
  have pos := observed_position same
  cases left with
  | already was =>
    cases right with
    | already =>
      unfold afterSpace
      rw [lead,p,pos]
    | fresh live => exact False.elim (Bool.noConfusion (was.symm.trans (flags.trans live)))
  | fresh live step first second timer =>
    cases right with
    | already was => exact False.elim (Bool.noConfusion (live.symm.trans (flags.trans was)))
    | fresh live' step' first' second' timer' =>
      have details := same.fresh live
      have next := transition_unique step step' details.heap details.tx
      have released := observed_free le.loaded re.loaded p z.calls z'.calls
      have tx := ReleaseShown.unique le.loaded re.loaded (released .send) first first' details.heap details.tx
      have rx := ReleaseShown.unique le.loaded re.loaded (released .receive) second second' next details.rx
      have records := observed_records le.loaded re.loaded p z.calls z'.calls details
      have deadline := TimerShown.unique le re same live timer timer'
      have conn : connection a = connection b := same.conn
      unfold fullLog releaseLog beforeRecords afterSpace beforeTimer resetTrace
      simp only [lead,records,tx,rx,deadline,p,pos,conn]

end Quic.DiscardSpace.Machine.RISCV64
