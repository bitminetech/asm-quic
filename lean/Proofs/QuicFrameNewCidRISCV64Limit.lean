import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Measure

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

def testZeroLog (p : Buffers) : List Event :=
  [⟨p.entry + 144, 4, []⟩]

theorem testZero (e : Loaded load a) {seq prior : Varint} {i n : Nat}
    (hn : n < 256) (q : Measured a seq prior i n s) (p52 : At (a := a) load s 144) :
    ∃ t, Runs a (testZeroLog a.b) s t ∧ Measured a seq prior i n t ∧
      At (a := a) load t (if n = 0 then 470 else 148) := by
  have c := q.base
  have size : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have zero : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by rw [← BitVec.toNat_inj,size]; rfl
  have path := one_branch e p52 (by decide) (lhs := 13) (rhs := 0) (target := 470)
    .eq 326 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl) q.len rfl rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,zero] at path
  by_cases b : n = 0
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r52,next⟩ := path
    have run := r52
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).jump⟩,(q.conn).jump,(q.packet).jump,(q.output).jump,(q.stop).jump,(q.cursor).jump,(q.seq).jump,(q.prior).jump,(q.len).jump,q.init.jump⟩,next⟩
    simpa only [observe,testZeroLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r52,next⟩ := path
    have run := r52
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp).skip⟩,(q.conn).skip,(q.packet).skip,(q.output).skip,(q.stop).skip,(q.cursor).skip,(q.seq).skip,(q.prior).skip,(q.len).skip,q.init.skip⟩,next⟩
    simpa only [observe,testZeroLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def testLimitLog (p : Buffers) : List Event :=
  [⟨p.entry + 148, 4, []⟩,
   ⟨p.entry + 150, 4, []⟩]

theorem testLimit (e : Loaded load a) {seq prior : Varint} {i n : Nat}
    (hn : n < 256) (q : Measured a seq prior i n s) (p53 : At (a := a) load s 148) :
    ∃ t, Runs a (testLimitLog a.b) s t ∧ Measured a seq prior i n t ∧
      At (a := a) load t (if 20 < n then 470 else 154) := by
  have c := q.base
  have size : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r53,p54⟩ := one_addi e p53 (by decide) (src := 0) (dst := 17)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 20 rfl
  let u54 := regStep load.actualEntry 148 s 17 (20#64)
  change At (a := a) load u54 150 at p54
  have w53 : HasWord u54 17 (20#64) := word_set (validReg _ (by decide)) _
  have top : (20#64).toNat = 20 := rfl
  have path := one_bltu e p54 (by decide) (lhs := 17) (rhs := 13) (target := 470)
    320 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (w53) (q.len.regKeep (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,top,size,decide_eq_true_eq] at path
  by_cases b : 20 < n
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r54,next⟩ := path
    have run := r53.append (r54)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).jump⟩,(q.conn.regKeep (by decide)).jump,(q.packet.regKeep (by decide)).jump,(q.output.regKeep (by decide)).jump,(q.stop.regKeep (by decide)).jump,(q.cursor.regKeep (by decide)).jump,(q.seq.regKeep (by decide)).jump,(q.prior.regKeep (by decide)).jump,(q.len.regKeep (by decide)).jump,q.init.write.jump⟩,next⟩
    simpa only [observe,testLimitLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r54,next⟩ := path
    have run := r53.append (r54)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).skip⟩,(q.conn.regKeep (by decide)).skip,(q.packet.regKeep (by decide)).skip,(q.output.regKeep (by decide)).skip,(q.stop.regKeep (by decide)).skip,(q.cursor.regKeep (by decide)).skip,(q.seq.regKeep (by decide)).skip,(q.prior.regKeep (by decide)).skip,(q.len.regKeep (by decide)).skip,q.init.write.skip⟩,next⟩
    simpa only [observe,testLimitLog,List.cons_append,List.nil_append,e.entry,e.width] using run

end Quic.FrameNewCid.RISCV64
