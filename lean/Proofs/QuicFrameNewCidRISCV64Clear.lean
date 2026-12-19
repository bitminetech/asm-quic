import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Promote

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

set_option maxHeartbeats 450000

def freshSlotLog (p : Buffers) : List Event :=
  [⟨p.entry + 252, 4, []⟩,
   ⟨p.entry + 254, 4, []⟩]

theorem freshSlot (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d) {m : Bytes} {id : Nat}
    (z : Complete h a.b.stop)
    (q : Destination a h d id m 104 s) (p85 : At (a := a) load s 252) :
    ∃ t, Runs a (freshSlotLog a.b) s t ∧ Destination a h d id m 104 t ∧
      At (a := a) load t (if d.extra = absent then 368 else 258) := by
  obtain ⟨q,addr⟩ := q
  have c := q.base
  have same : BitVec.ofNat 64 (d.extra) = BitVec.ofNat 64 (absent) ↔ d.extra = absent :=
    same64 ((hd ▸ entrySpareBound a : d.extra < 2^64)) (by decide)
  obtain ⟨r85,p86⟩ := one_addi e p85 (by decide) (src := 0) (dst := 7)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u86 := regStep load.actualEntry 252 s 7 (BitVec.ofNat 64 absent)
  change At (a := a) load u86 254 at p86
  have w85 : HasWord u86 7 (BitVec.ofNat 64 absent) := word_set (validReg _ (by decide)) _
  have path := one_branch e p86 (by decide) (lhs := 16) (rhs := 7) (target := 368)
    .eq 114 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (q.spare.regKeep (by decide)) w85 rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,same] at path
  by_cases b : d.extra = absent
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r86,next⟩ := path
    have run := r85.append (r86)
    refine ⟨_,?_,⟨⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).jump⟩,(q.conn.regKeep (by decide)).jump,(q.src.regKeep (by decide)).jump,(q.output.regKeep (by decide)).jump,(q.next.regKeep (by decide)).jump,(q.seq.regKeep (by decide)).jump,(q.prior.regKeep (by decide)).jump,(q.len.regKeep (by decide)).jump,(q.queued.regKeep (by decide)).jump,(q.live.regKeep (by decide)).jump,(q.spare.regKeep (by decide)).jump,q.init.write.jump⟩,(addr.regKeep (by decide)).jump⟩,next⟩
    simpa only [observe,freshSlotLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r86,next⟩ := path
    have run := r85.append (r86)
    refine ⟨_,?_,⟨⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).skip⟩,(q.conn.regKeep (by decide)).skip,(q.src.regKeep (by decide)).skip,(q.output.regKeep (by decide)).skip,(q.next.regKeep (by decide)).skip,(q.seq.regKeep (by decide)).skip,(q.prior.regKeep (by decide)).skip,(q.len.regKeep (by decide)).skip,(q.queued.regKeep (by decide)).skip,(q.live.regKeep (by decide)).skip,(q.spare.regKeep (by decide)).skip,q.init.write.skip⟩,(addr.regKeep (by decide)).skip⟩,next⟩
    simpa only [observe,freshSlotLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def samePromotedLog (p : Buffers) : List Event :=
  [⟨p.entry + 314, 4, []⟩]

theorem samePromoted (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d) {m : Bytes} {id : Nat}
    (z : Complete h a.b.stop)
    (q : Planned a h d id m s) (p101 : At (a := a) load s 314) :
    ∃ t, Runs a (samePromotedLog a.b) s t ∧ Planned a h d id m t ∧
      At (a := a) load t (if h.seq = d.extra then 340 else 318) := by
  have c := q.base
  have same : BitVec.ofNat 64 (h.seq) = BitVec.ofNat 64 (d.extra) ↔ h.seq = d.extra :=
    same64 (Nat.lt_trans z.seqBound (by decide)) ((hd ▸ entrySpareBound a : d.extra < 2^64))
  have path := one_branch e p101 (by decide) (lhs := 20) (rhs := 16) (target := 340)
    .eq 26 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (q.seq) q.spare rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,same] at path
  by_cases b : h.seq = d.extra
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r101,next⟩ := path
    have run := r101
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.src).jump,(q.output).jump,(q.next).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,(q.queued).jump,(q.live).jump,(q.spare).jump,q.init.jump⟩,next⟩
    simpa only [observe,samePromotedLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r101,next⟩ := path
    have run := r101
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.src).skip,(q.output).skip,(q.next).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,(q.queued).skip,(q.live).skip,(q.spare).skip,q.init.skip⟩,next⟩
    simpa only [observe,samePromotedLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def replaceSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 336, 4, []⟩]

theorem replaceSpare (e : Loaded load a) {h : Prefix} {d : Controls} (hd : entries a = d) {m : Bytes} {id : Nat}
    (z : Complete h a.b.stop)
    (q : Planned a h d id m s) (p108 : At (a := a) load s 336) :
    ∃ t, Runs a (replaceSpareLog a.b) s t ∧ Planned a h d id m t ∧
      At (a := a) load t (if h.seq ≠ d.inUse then 364 else 340) := by
  have c := q.base
  have same : BitVec.ofNat 64 (h.seq) = BitVec.ofNat 64 (d.inUse) ↔ h.seq = d.inUse :=
    same64 (Nat.lt_trans z.seqBound (by decide)) ((hd ▸ entryLiveBound a : d.inUse < 2^64))
  have path := one_branch e p108 (by decide) (lhs := 20) (rhs := 14) (target := 364)
    .ne 28 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (q.seq) q.live rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ne_eq,same] at path
  by_cases b : h.seq ≠ d.inUse
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r108,next⟩ := path
    have run := r108
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.src).jump,(q.output).jump,(q.next).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,(q.queued).jump,(q.live).jump,(q.spare).jump,q.init.jump⟩,next⟩
    simpa only [observe,replaceSpareLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r108,next⟩ := path
    have run := r108
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.src).skip,(q.output).skip,(q.next).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,(q.queued).skip,(q.live).skip,(q.spare).skip,q.init.skip⟩,next⟩
    simpa only [observe,replaceSpareLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def clearLog (p : Buffers) : List Event :=
  [⟨p.entry + 340, 4, []⟩,
   ⟨p.entry + 342, 4, [(.write, slotBase p + 192, 8)]⟩]

theorem clearSlot (e : Loaded load a) {m : Bytes} {h : Prefix} {d : Controls} {id : Nat}
    (q : Planned a h d id m s) (p109 : At (a := a) load s 340) :
    ∃ t, Runs a (clearLog a.b) s t ∧ Planned a h d id (cleared a.b m) t ∧
      At (a := a) load t 346 := by
  have c := q.base
  obtain ⟨r109,p110⟩ := one_addi e p109 (by decide) (src := 0) (dst := 17)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (-1) rfl
  let u110 := regStep load.actualEntry 340 s 17 (BitVec.ofNat 64 absent)
  change At (a := a) load u110 342 at p110
  have w109 : HasWord u110 17 (BitVec.ofNat 64 absent) := word_set (validReg _ (by decide)) _
  have c110 : Epilogue a (m) u110 := ⟨c.frame.mem p110.frame rfl,c.view,c.spill,c.sp.regKeep (by decide)⟩
  have b110 : HasWord u110 9 (slotBase a.b) := q.conn.regKeep (by decide)
  have see110 : reg u110 .x9 = slotBase a.b := by
    have val : u110.regs.get? .x9 = some (slotBase a.b) := b110
    simp [reg,val]
  have cell110_0 : LimitCell a.b.arena (slotBase a.b + 192) := by
    exact e.geometry.slot_cell 192 (by decide) (by decide)
  have ok110 : canWrite a.b (slotBase a.b + 192) 8 := ⟨by decide,cell110_0.align,.inr (.inl cell110_0.hit)⟩
  have val110 : HasWord u110 17 (BitVec.ofNat 64 absent) := w109
  let u111 := storeStep load.actualEntry 342 u110 (a.physical (slotBase a.b + 192)) 8 ((BitVec.ofNat 64 absent).setWidth 64)
  obtain ⟨r110,p111⟩ := one_store8 e p110 (by decide) (base := 9) (src := 17) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    _ _ (slotBase a.b + 192) b110 val110 192 rfl (by rfl) ok110 cell110_0.align
  change At (a := a) load u111 346 at p111
  have c111 : Epilogue a (written (m) (slotBase a.b + 192) (BitVec.ofNat 64 absent)) u111 :=
    c110.store e (.inl cell110_0.hit) cell110_0.align (off := 342) _ p111.frame
  have run := r109.append (r110)
  refine ⟨u111,?_,⟨c111,((q.conn).regKeep (by decide)).storeKeep,((q.src).regKeep (by decide)).storeKeep,((q.output).regKeep (by decide)).storeKeep,((q.next).regKeep (by decide)).storeKeep,((q.seq).regKeep (by decide)).storeKeep,((q.prior).regKeep (by decide)).storeKeep,((q.len).regKeep (by decide)).storeKeep,((q.queued).regKeep (by decide)).storeKeep,((q.live).regKeep (by decide)).storeKeep,((q.spare).regKeep (by decide)).storeKeep,q.init.write.store⟩,p111⟩
  simpa only [observe,clearLog,List.cons_append,List.nil_append,e.entry,e.width,see110] using run

def clearReturnLog (p : Buffers) := clearLog p ++ afterClearLog p ++ commitLog p

theorem clearReturn (e : Loaded load a) {m : Bytes} {h : Prefix} {d : Controls} {id : Nat}
    (q : Planned a h d id m s) (pc : At (a := a) load s 340) :
    ∃ t, Runs a (clearReturnLog a.b) s t ∧ Done 0 a
      (report a.b (saveDecision a.b (cleared a.b m) (max d.floor h.prior) id) 0
        (h.cursor+1+h.size+16)) t := by
  obtain ⟨u,r,qu,pu⟩ := clearSlot e q pc
  obtain ⟨v,b,qv,pv⟩ := afterClear e qu pu
  obtain ⟨t,c,out⟩ := commitReturn e qv.committing pv
  exact ⟨t,(r.append b).append c,out⟩

end Quic.FrameNewCid.RISCV64
