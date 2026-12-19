import Proofs.QuicOnCRX86Events
import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidX86Promote

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.X86_64 (carry)
open Quic.DerTime.X86_64 (different)
open Quic.OnCR.X86_64 (eqCompare)

set_option maxHeartbeats 450000

def freshSlotLog (p : Buffers) : List Event :=
  [⟨p.entry + 362, 4, []⟩,
   ⟨p.entry + 366, 6, []⟩]

theorem freshSlot (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d) {m : Bytes} {id : Nat}
    (z : Complete h a.b.stop)
    (q : Destination a h d id m 104 s) (p93 : At a s 362) :
    ∃ t, Runs a (freshSlotLog a.b) s t ∧ Destination a h d id m 104 t ∧
      At a t (if d.extra = absent then 527 else 372) := by
  obtain ⟨q,addr⟩ := q
  have c := q.base
  have same : BitVec.ofNat 64 (d.extra) = BitVec.ofNat 64 (absent) ↔ d.extra = absent :=
    same64 ((hd ▸ entrySpareBound a : d.extra < 2^64)) (by decide)
  let u94 := op4983fbff s
  have r93 := site93 e p93
  have p94 : At a u94 366 := by
    refine ⟨?_,p93.live,p93.frame⟩
    change s.rip + 4 = _
    rw [p93.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.e.eval u94.flags = decide (d.extra = absent) := by
    change Cc.e.eval (Flags.sub .q s.regs.r11 (BitVec.ofNat 64 absent) s.flags) = _
    rw [eqCompare,q.spare]
    exact decide_eq_decide.mpr same
  have r94 := site94 e p94
  have run := r93.append (r94)
  let t := {u94 with rip := (buffers a).entry + BitVec.ofNat 64 (if d.extra = absent then 527 else 372)}
  have eq : op0f849b000000 u94 = t := by
    unfold op0f849b000000 t
    rw [bit,p94.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 366 + 6+155 =
        a.b.entry + BitVec.ofNat 64 527 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 527) (by decide),if_true]
    by_cases b : d.extra = absent <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,addr⟩,rfl,c.live,c.frame⟩
  simpa only [observe,freshSlotLog,List.cons_append,List.nil_append,p93.pc,p94.pc] using run

def samePromotedLog (p : Buffers) : List Event :=
  [⟨p.entry + 448, 3, []⟩,
   ⟨p.entry + 451, 2, []⟩]

theorem samePromoted (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d) {m : Bytes} {id : Nat}
    (z : Complete h a.b.stop)
    (q : Planned a h d id m s) (p109 : At a s 448) :
    ∃ t, Runs a (samePromotedLog a.b) s t ∧ Planned a h d id m t ∧
      At a t (if h.seq = d.extra then 483 else 453) := by
  have c := q.base
  have same : BitVec.ofNat 64 (h.seq) = BitVec.ofNat 64 (d.extra) ↔ h.seq = d.extra :=
    same64 (Nat.lt_trans z.seqBound (by decide)) ((hd ▸ entrySpareBound a : d.extra < 2^64))
  let u110 := op4d39dd s
  have r109 := site109 e p109
  have p110 : At a u110 451 := by
    refine ⟨?_,p109.live,p109.frame⟩
    change s.rip + 3 = _
    rw [p109.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.e.eval u110.flags = decide (h.seq = d.extra) := by
    change Cc.e.eval (Flags.sub .q s.regs.r13 s.regs.r11 s.flags) = _
    rw [eqCompare,q.seq,q.spare]
    exact decide_eq_decide.mpr same
  have r110 := site110 e p110
  have run := r109.append (r110)
  let t := {u110 with rip := (buffers a).entry + BitVec.ofNat 64 (if h.seq = d.extra then 483 else 453)}
  have eq : op741e u110 = t := by
    unfold op741e t
    rw [bit,p110.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 451 + 2+30 =
        a.b.entry + BitVec.ofNat 64 483 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 483) (by decide),if_true]
    by_cases b : h.seq = d.extra <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,samePromotedLog,List.cons_append,List.nil_append,p109.pc,p110.pc] using run

def replaceSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 478, 3, []⟩,
   ⟨p.entry + 481, 2, []⟩]

theorem replaceSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d) {m : Bytes} {id : Nat}
    (z : Complete h a.b.stop)
    (q : Planned a h d id m s) (p119 : At a s 478) :
    ∃ t, Runs a (replaceSpareLog a.b) s t ∧ Planned a h d id m t ∧
      At a t (if h.seq ≠ d.inUse then 520 else 483) := by
  have c := q.base
  have same : BitVec.ofNat 64 (h.seq) = BitVec.ofNat 64 (d.inUse) ↔ h.seq = d.inUse :=
    same64 (Nat.lt_trans z.seqBound (by decide)) ((hd ▸ entryLiveBound a : d.inUse < 2^64))
  let u120 := op4d39c5 s
  have r119 := site119 e p119
  have p120 : At a u120 481 := by
    refine ⟨?_,p119.live,p119.frame⟩
    change s.rip + 3 = _
    rw [p119.pc,BitVec.add_assoc]
    rfl
  have bit : Cc.ne.eval u120.flags = decide (h.seq ≠ d.inUse) := by
    change Cc.ne.eval (Flags.sub .q s.regs.r13 s.regs.r8 s.flags) = _
    rw [different,q.seq,q.live]
    exact decide_eq_decide.mpr (not_congr same)
  have r120 := site120 e p120
  have run := r119.append (r120)
  let t := {u120 with rip := (buffers a).entry + BitVec.ofNat 64 (if h.seq ≠ d.inUse then 520 else 483)}
  have eq : op7525 u120 = t := by
    unfold op7525 t
    rw [bit,p120.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 481 + 2+37 =
        a.b.entry + BitVec.ofNat 64 520 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 520) (by decide),if_true]
    by_cases b : h.seq ≠ d.inUse <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,rfl,c.live,c.frame⟩
  simpa only [observe,replaceSpareLog,List.cons_append,List.nil_append,p119.pc,p120.pc] using run

def clearLog (p : Buffers) : List Event :=
  [⟨p.entry + 483, 7, []⟩,
   ⟨p.entry + 490, 7, [(.write, slotBase p + 192, 8)]⟩]

theorem clearSlot (e : Loaded load a) {m : Bytes} {h : Prefix} {d : Controls} {id : Nat}
    (q : Planned a h d id m s) (p121 : At a s 483) :
    ∃ t, Runs a (clearLog a.b) s t ∧ Planned a h d id (cleared a.b m) t ∧
      At a t 497 := by
  have c := q.base
  let u122 := op48c7c0ffffffff s
  have r121 := site121 e p121
  have p122 : At a u122 490 := by
    refine ⟨?_,p121.live,p121.frame⟩
    change s.rip + 7 = _
    rw [p121.pc,BitVec.add_assoc]
    rfl
  have c122 : Epilogue a m u122 := ⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩
  have b122 : u122.regs.rbx = slotBase a.b := q.conn
  have cell122_0 : LimitCell a.b.arena (slotBase a.b + 192) := by
    exact e.geometry.slot_cell 192 (by decide) (by decide)
  have pos122_0 : u122.regs.rbx + 192 = (slotBase a.b + 192) := by
    rw [b122]
    all_goals simp [BitVec.add_assoc]
  have val122_0 : u122.regs.rax = BitVec.ofNat 64 absent := rfl
  let mid122_0 := storeMem u122 (u122.regs.rbx + 192) (u122.regs.rax)
  have kept122_0 : Epilogue a (written (m) (slotBase a.b + 192) (BitVec.ofNat 64 absent)) mid122_0 := by
    unfold mid122_0
    rw [pos122_0,val122_0]
    exact c122.store e (.inl cell122_0.hit) _
  let u123 := op488983c0000000 u122
  have r122 := site122 e p122
  have c123 : Epilogue a (written (m) (slotBase a.b + 192) (BitVec.ofNat 64 absent)) u123 := ⟨kept122_0.frame,kept122_0.view,kept122_0.spill,kept122_0.live,kept122_0.ambient,kept122_0.r14,kept122_0.r15,kept122_0.sp⟩
  have p123 : At a u123 497 := by
    refine c123.atPC ?_
    change u122.rip + 7 = _
    rw [p122.pc,BitVec.add_assoc]
    rfl
  have run := r121.append (r122)
  refine ⟨u123,?_,⟨c123,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare⟩,p123⟩
  simpa [observe,clearLog,List.cons_append,List.nil_append,p121.pc,p122.pc,b122,Ea.addr,Ea.offset,Regs.get,Size.bytes] using run

def clearReturnLog (p : Buffers) := clearLog p ++ afterClearLog p ++ commitLog p

theorem clearReturn (e : Loaded load a) {m : Bytes} {h : Prefix} {d : Controls} {id : Nat}
    (q : Planned a h d id m s) (pc : At a s 483) :
    ∃ t, Runs a (clearReturnLog a.b) s t ∧ Done 0 a
      (report a.b (saveDecision a.b (cleared a.b m) (max d.floor h.prior) id) 0
        (h.cursor+1+h.size+16)) t := by
  obtain ⟨u,r,qu,pu⟩ := clearSlot e q pc
  obtain ⟨v,b,qv,pv⟩ := afterClear e qu pu
  obtain ⟨t,c,out⟩ := commitReturn e qv.committing pv
  exact ⟨t,(r.append b).append c,out⟩

end Quic.FrameNewCid.X86_64
