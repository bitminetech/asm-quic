import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Duplicate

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

structure Planned (a : Invocation) (h : Prefix) (d : Controls) (queued : Nat) (m : Bytes) (s : RAMMachine) : Prop where
  base : Epilogue a m s
  conn : HasWord s 9 (slotBase a.b)
  src : HasWord s 18 (relativeAddress a.b.packet (h.cursor+1))
  output : HasWord s 19 (a.b.output)
  next : HasWord s 11 (BitVec.ofNat 64 (h.cursor+1+h.size+16))
  seq : HasWord s 20 (BitVec.ofNat 64 h.seq)
  prior : HasWord s 15 (BitVec.ofNat 64 (max d.floor h.prior))
  len : HasWord s 13 (BitVec.ofNat 64 h.size)
  queued : HasWord s 12 (BitVec.ofNat 64 queued)
  live : HasWord s 14 (BitVec.ofNat 64 d.inUse)
  spare : HasWord s 16 (BitVec.ofNat 64 d.extra)
  init : Initialized s

theorem Choices.plan {h : Prefix} {d : Controls} (q : Choices a h d s) :
    Planned a h d d.queued (original a) s :=
  ⟨q.base,q.conn,q.src,q.output,q.next,q.seq,q.prior,q.len,q.queued,q.live,q.spare,q.init⟩

theorem Retirement.floorReady {h : Prefix} {d : Controls} (q : Retirement a h d s)
    (le : d.floor ≤ h.prior) : Floored a h d s := by
  refine ⟨q.base,q.conn,q.src,q.output,q.next,q.seq,?_,q.len,q.queued,q.init⟩
  rw [Nat.max_eq_right le]
  exact q.prior

def raiseFloorLog (p : Buffers) : List Event :=
  [⟨p.entry + 188, 4, []⟩]

theorem raiseFloor (e : Loaded load a) {h : Prefix} {d : Controls}
    (lt : ¬ d.floor ≤ h.prior) (q : Retirement a h d s) (p65 : At (a := a) load s 188) :
    ∃ t, Runs a (raiseFloorLog a.b) s t ∧ Floored a h d t ∧
      At (a := a) load t 190 := by
  have c := q.base
  obtain ⟨r65,p66⟩ := one_add e p65 (by decide) (lhs := 0) (rhs := 17) (dst := 15)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl q.floor rfl
  rw [show (0 : Address) + BitVec.ofNat 64 d.floor = BitVec.ofNat 64 d.floor from BitVec.zero_add _] at r65 p66
  let u66 := regStep load.actualEntry 188 s 15 (BitVec.ofNat 64 d.floor)
  change At (a := a) load u66 190 at p66
  have w65 : HasWord u66 15 (BitVec.ofNat 64 d.floor) := word_set (validReg _ (by decide)) _
  have run := r65
  refine ⟨u66,?_,⟨⟨c.frame.mem p66.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide))⟩,q.conn.regKeep (by decide),q.src.regKeep (by decide),q.output.regKeep (by decide),q.next.regKeep (by decide),q.seq.regKeep (by decide),?_,q.len.regKeep (by decide),q.queued.regKeep (by decide),q.init.write⟩,p66⟩
  · simpa only [observe,raiseFloorLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [Nat.max_eq_left (Nat.le_of_not_ge lt)]
    exact w65

def retireSeqLog (p : Buffers) : List Event :=
  [⟨p.entry + 210, 2, []⟩]

theorem retireSeq (e : Loaded load a) {h : Prefix} {d : Controls}
    (q : Choices a h d s) (p72 : At (a := a) load s 210) :
    ∃ t, Runs a (retireSeqLog a.b) s t ∧ Planned a h d (h.seq) (original a) t ∧
      At (a := a) load t 212 := by
  have c := q.base
  obtain ⟨r72,p73⟩ := one_add e p72 (by decide) (lhs := 0) (rhs := 20) (dst := 12)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl q.seq rfl
  rw [show (0 : Address) + BitVec.ofNat 64 h.seq = BitVec.ofNat 64 h.seq from BitVec.zero_add _] at r72 p73
  let u73 := regStep load.actualEntry 210 s 12 (BitVec.ofNat 64 h.seq)
  change At (a := a) load u73 212 at p73
  have w72 : HasWord u73 12 (BitVec.ofNat 64 h.seq) := word_set (validReg _ (by decide)) _
  have run := r72
  refine ⟨u73,?_,⟨⟨c.frame.mem p73.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide))⟩,q.conn.regKeep (by decide),q.src.regKeep (by decide),q.output.regKeep (by decide),q.next.regKeep (by decide),q.seq.regKeep (by decide),q.prior.regKeep (by decide),q.len.regKeep (by decide),w72,q.live.regKeep (by decide),q.spare.regKeep (by decide),q.init.write⟩,p73⟩
  · simpa only [observe,retireSeqLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def retireLiveLog (p : Buffers) : List Event :=
  [⟨p.entry + 232, 4, []⟩]

theorem retireLive (e : Loaded load a) {h : Prefix} {d : Controls}
    (q : Choices a h d s) (p79 : At (a := a) load s 232) :
    ∃ t, Runs a (retireLiveLog a.b) s t ∧ Planned a h d (d.inUse) (original a) t ∧
      At (a := a) load t 234 := by
  have c := q.base
  obtain ⟨r79,p80⟩ := one_add e p79 (by decide) (lhs := 0) (rhs := 14) (dst := 12)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl q.live rfl
  rw [show (0 : Address) + BitVec.ofNat 64 d.inUse = BitVec.ofNat 64 d.inUse from BitVec.zero_add _] at r79 p80
  let u80 := regStep load.actualEntry 232 s 12 (BitVec.ofNat 64 d.inUse)
  change At (a := a) load u80 234 at p80
  have w79 : HasWord u80 12 (BitVec.ofNat 64 d.inUse) := word_set (validReg _ (by decide)) _
  have run := r79
  refine ⟨u80,?_,⟨⟨c.frame.mem p80.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide))⟩,q.conn.regKeep (by decide),q.src.regKeep (by decide),q.output.regKeep (by decide),q.next.regKeep (by decide),q.seq.regKeep (by decide),q.prior.regKeep (by decide),q.len.regKeep (by decide),w79,q.live.regKeep (by decide),q.spare.regKeep (by decide),q.init.write⟩,p80⟩
  · simpa only [observe,retireLiveLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def retireSpareLog (p : Buffers) : List Event :=
  [⟨p.entry + 334, 2, []⟩]

theorem retireSpare (e : Loaded load a) {h : Prefix} {d : Controls}
    (q : Choices a h d s) (p107 : At (a := a) load s 334) :
    ∃ t, Runs a (retireSpareLog a.b) s t ∧ Planned a h d (d.extra) (original a) t ∧
      At (a := a) load t 336 := by
  have c := q.base
  obtain ⟨r107,p108⟩ := one_add e p107 (by decide) (lhs := 0) (rhs := 16) (dst := 12)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl q.spare rfl
  rw [show (0 : Address) + BitVec.ofNat 64 d.extra = BitVec.ofNat 64 d.extra from BitVec.zero_add _] at r107 p108
  let u108 := regStep load.actualEntry 334 s 12 (BitVec.ofNat 64 d.extra)
  change At (a := a) load u108 336 at p108
  have w107 : HasWord u108 12 (BitVec.ofNat 64 d.extra) := word_set (validReg _ (by decide)) _
  have run := r107
  refine ⟨u108,?_,⟨⟨c.frame.mem p108.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide))⟩,q.conn.regKeep (by decide),q.src.regKeep (by decide),q.output.regKeep (by decide),q.next.regKeep (by decide),q.seq.regKeep (by decide),q.prior.regKeep (by decide),q.len.regKeep (by decide),w107,q.live.regKeep (by decide),q.spare.regKeep (by decide),q.init.write⟩,p108⟩
  · simpa only [observe,retireSpareLog,List.cons_append,List.nil_append,e.entry,e.width] using run

end Quic.FrameNewCid.RISCV64
