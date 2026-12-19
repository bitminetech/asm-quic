import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Locate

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

def sequenceOrderLog (p : Buffers) : List Event :=
  [⟨p.entry + 126, 4, []⟩]

theorem sequenceOrder (e : Loaded load a) {seq prior : Varint} {i : Nat}
    (q : Positioned a seq prior i s) (p47 : At (a := a) load s 126) :
    ∃ t, Runs a (sequenceOrderLog a.b) s t ∧ Positioned a seq prior i t ∧
      At (a := a) load t (if seq.val < prior.val then 470 else 130) := by
  have c := q.base
  have left : (BitVec.ofNat 64 seq.val).toNat = seq.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans seq.isLt (by decide))]
  have right : (BitVec.ofNat 64 prior.val).toNat = prior.val := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_trans prior.isLt (by decide))]
  have path := one_bltu e p47 (by decide) (lhs := 20) (rhs := 15) (target := 470)
    344 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (q.seq) (q.prior) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,left,right,decide_eq_true_eq] at path
  by_cases b : seq.val < prior.val
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r47,next⟩ := path
    have run := r47
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.packet).jump,(q.output).jump,(q.stop).jump,(q.cursor).jump,(q.seq).jump,(q.prior).jump,q.init.jump⟩,next⟩
    simpa only [observe,sequenceOrderLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r47,next⟩ := path
    have run := r47
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.packet).skip,(q.output).skip,(q.stop).skip,(q.cursor).skip,(q.seq).skip,(q.prior).skip,q.init.skip⟩,next⟩
    simpa only [observe,sequenceOrderLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def lengthRoomLog (p : Buffers) : List Event :=
  [⟨p.entry + 130, 4, []⟩]

theorem lengthRoom (e : Loaded load a) {seq prior : Varint} {i : Nat}
    (cursor : i ≤ a.input.q.stop) (q : Positioned a seq prior i s) (p48 : At (a := a) load s 130) :
    ∃ t, Runs a (lengthRoomLog a.b) s t ∧ Positioned a seq prior i t ∧
      At (a := a) load t (if a.input.q.stop ≤ i then 470 else 134) := by
  have c := q.base
  have left : (BitVec.ofNat 64 i).toNat = i := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt cursor e.cap)]
  have right : (BitVec.ofNat 64 a.input.q.stop).toNat = a.input.q.stop := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (e.cap)]
  have path := one_branch e p48 (by decide) (lhs := 5) (rhs := 11) (target := 470)
    .ge 340 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (q.cursor) (q.stop) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,left,right,decide_eq_true_eq] at path
  by_cases b : a.input.q.stop ≤ i
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r48,next⟩ := path
    have run := r48
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.packet).jump,(q.output).jump,(q.stop).jump,(q.cursor).jump,(q.seq).jump,(q.prior).jump,q.init.jump⟩,next⟩
    simpa only [observe,lengthRoomLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r48,next⟩ := path
    have run := r48
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.packet).skip,(q.output).skip,(q.stop).skip,(q.cursor).skip,(q.seq).skip,(q.prior).skip,q.init.skip⟩,next⟩
    simpa only [observe,lengthRoomLog,List.cons_append,List.nil_append,e.entry,e.width] using run

end Quic.FrameNewCid.RISCV64
