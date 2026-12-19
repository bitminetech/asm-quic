import Proofs.QuicFrameNewCidIntent
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Plan

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)

def Endpoint (a : Invocation) (load : Load .linuxRV) (h : Prefix) (d : Controls) (s : RAMMachine) : Intent → Prop
  | .protocol => CheckLength a h d s ∧ At (a := a) load s 452
  | .limit => Planned a h d d.queued (original a) s ∧ At (a := a) load s 456
  | .keep id => Planned a h d id (original a) s ∧ At (a := a) load s 444
  | .removeCurrent => Planned a h d d.inUse (original a) s ∧ At (a := a) load s 234
  | .removeSpare => Planned a h d d.extra (original a) s ∧ At (a := a) load s 336
  | .fillSpare => Planned a h d d.queued (original a) s ∧ At (a := a) load s 364

def skipToKeepLog (p : Buffers) : List Event :=
  [⟨p.entry + 212, 4, []⟩]

theorem skipToKeep (e : Loaded load a) {h : Prefix} {d : Controls} {m : Bytes} {id : Nat}
    (q : Planned a h d id m s) (p73 : At (a := a) load s 212) :
    ∃ t, Runs a (skipToKeepLog a.b) s t ∧ Planned a h d id m t ∧ At (a := a) load t 444 := by
  have c := q.base
  obtain ⟨run,next⟩ := one_jal e p73 (by decide) (dest := 444) 232 rfl (pc_relative _ _ rfl) (by decide)
  refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,q.conn.jump,q.src.jump,q.output.jump,q.next.jump,q.seq.jump,q.prior.jump,q.len.jump,q.queued.jump,q.live.jump,q.spare.jump,q.init.jump⟩,next⟩
  simpa only [observe,skipToKeepLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def skipToLimitLog (p : Buffers) : List Event :=
  [⟨p.entry + 362, 2, []⟩]

theorem skipToLimit (e : Loaded load a) {h : Prefix} {d : Controls} {m : Bytes} {id : Nat}
    (q : Planned a h d id m s) (p116 : At (a := a) load s 362) :
    ∃ t, Runs a (skipToLimitLog a.b) s t ∧ Planned a h d id m t ∧ At (a := a) load t 456 := by
  have c := q.base
  obtain ⟨run,next⟩ := one_jal e p116 (by decide) (dest := 456) 94 rfl (pc_relative _ _ rfl) (by decide)
  refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,q.conn.jump,q.src.jump,q.output.jump,q.next.jump,q.seq.jump,q.prior.jump,q.len.jump,q.queued.jump,q.live.jump,q.spare.jump,q.init.jump⟩,next⟩
  simpa only [observe,skipToLimitLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def skipToFillLog (p : Buffers) : List Event :=
  [⟨p.entry + 318, 2, []⟩]

theorem skipToFill (e : Loaded load a) {h : Prefix} {d : Controls} {m : Bytes} {id : Nat}
    (q : Planned a h d id m s) (p102 : At (a := a) load s 318) :
    ∃ t, Runs a (skipToFillLog a.b) s t ∧ Planned a h d id m t ∧ At (a := a) load t 364 := by
  have c := q.base
  obtain ⟨run,next⟩ := one_jal e p102 (by decide) (dest := 364) 46 rfl (pc_relative _ _ rfl) (by decide)
  refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,q.conn.jump,q.src.jump,q.output.jump,q.next.jump,q.seq.jump,q.prior.jump,q.len.jump,q.queued.jump,q.live.jump,q.spare.jump,q.init.jump⟩,next⟩
  simpa only [observe,skipToFillLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def afterClearLog (p : Buffers) : List Event :=
  [⟨p.entry + 346, 2, []⟩]

theorem afterClear (e : Loaded load a) {h : Prefix} {d : Controls} {m : Bytes} {id : Nat}
    (q : Planned a h d id m s) (p111 : At (a := a) load s 346) :
    ∃ t, Runs a (afterClearLog a.b) s t ∧ Planned a h d id m t ∧ At (a := a) load t 444 := by
  have c := q.base
  obtain ⟨run,next⟩ := one_jal e p111 (by decide) (dest := 444) 98 rfl (pc_relative _ _ rfl) (by decide)
  refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,q.conn.jump,q.src.jump,q.output.jump,q.next.jump,q.seq.jump,q.prior.jump,q.len.jump,q.queued.jump,q.live.jump,q.spare.jump,q.init.jump⟩,next⟩
  simpa only [observe,afterClearLog,List.cons_append,List.nil_append,e.entry,e.width] using run

end Quic.FrameNewCid.RISCV64
