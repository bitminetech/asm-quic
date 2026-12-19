import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64Limit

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

structure Counted (a : Invocation) (seq prior : Varint) (i n : Nat) (s : RAMMachine) : Prop where
  base : Epilogue a (original a) s
  conn : HasWord s 9 (a.b.state + BitVec.ofNat 64 a.b.conn)
  packet : HasWord s 18 (a.b.packet)
  output : HasWord s 19 (a.b.output)
  need : HasWord s 11 (BitVec.ofNat 64 (n+16))
  cursor : HasWord s 5 (BitVec.ofNat 64 (i+1))
  seq : HasWord s 20 (BitVec.ofNat 64 seq.val)
  prior : HasWord s 15 (BitVec.ofNat 64 prior.val)
  len : HasWord s 13 (BitVec.ofNat 64 n)
  init : Initialized s

def totalLog (p : Buffers) : List Event :=
  [⟨p.entry + 154, 4, []⟩,
   ⟨p.entry + 158, 4, []⟩,
   ⟨p.entry + 162, 4, []⟩]

theorem testTotal (e : Loaded load a) {seq prior : Varint} {i n : Nat}
    (hi : i < a.input.q.stop) (hn : n < 256)
    (q : Measured a seq prior i n s) (p55 : At (a := a) load s 154) :
    ∃ t, Runs a (totalLog a.b) s t ∧ Counted a seq prior i n t ∧
      At (a := a) load t (if a.input.q.stop - (i+1) < n + 16 then 470 else 166) := by
  have c := q.base
  have cap := e.cap
  have avail : (BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 (i+1)).toNat =
      a.input.q.stop - (i+1) := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega)]
    simp only [BitVec.toNat_ofNat]
    omega
  have count : (BitVec.ofNat 64 (n+16)).toNat = n + 16 := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r55,p56⟩ := one_sub e p55 (by decide) (lhs := 11) (rhs := 5) (dst := 17)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ q.stop q.cursor rfl
  let u56 := regStep load.actualEntry 154 s 17 (BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 (i+1))
  change At (a := a) load u56 158 at p56
  have w55 : HasWord u56 17 (BitVec.ofNat 64 a.input.q.stop - BitVec.ofNat 64 (i+1)) := word_set (validReg _ (by decide)) _
  obtain ⟨r56,p57⟩ := one_addi e p56 (by decide) (src := 13) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (q.len.regKeep (by decide)) 16 rfl
  let u57 := regStep load.actualEntry 158 u56 11 (BitVec.ofNat 64 n + 16)
  change At (a := a) load u57 162 at p57
  have w56 : HasWord u57 11 (BitVec.ofNat 64 n + 16) := word_set (validReg _ (by decide)) _
  have needed : HasWord u57 11 (BitVec.ofNat 64 (n+16)) := by rw [BitVec.ofNat_add]; exact w56
  have path := one_bltu e p57 (by decide) (lhs := 17) (rhs := 11) (target := 470)
    308 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (w55.regKeep (by decide)) (needed) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,avail,count,decide_eq_true_eq] at path
  by_cases b : a.input.q.stop - (i+1) < n + 16
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r57,next⟩ := path
    have run := r55.append (r56.append (r57))
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,((c.sp.regKeep (by decide)).regKeep (by decide)).jump⟩,((q.conn.regKeep (by decide)).regKeep (by decide)).jump,((q.packet.regKeep (by decide)).regKeep (by decide)).jump,((q.output.regKeep (by decide)).regKeep (by decide)).jump,(needed).jump,((q.cursor.regKeep (by decide)).regKeep (by decide)).jump,((q.seq.regKeep (by decide)).regKeep (by decide)).jump,((q.prior.regKeep (by decide)).regKeep (by decide)).jump,((q.len.regKeep (by decide)).regKeep (by decide)).jump,q.init.write.write.jump⟩,next⟩
    simpa only [observe,totalLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r57,next⟩ := path
    have run := r55.append (r56.append (r57))
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,((c.sp.regKeep (by decide)).regKeep (by decide)).skip⟩,((q.conn.regKeep (by decide)).regKeep (by decide)).skip,((q.packet.regKeep (by decide)).regKeep (by decide)).skip,((q.output.regKeep (by decide)).regKeep (by decide)).skip,(needed).skip,((q.cursor.regKeep (by decide)).regKeep (by decide)).skip,((q.seq.regKeep (by decide)).regKeep (by decide)).skip,((q.prior.regKeep (by decide)).regKeep (by decide)).skip,((q.len.regKeep (by decide)).regKeep (by decide)).skip,q.init.write.write.skip⟩,next⟩
    simpa only [observe,totalLog,List.cons_append,List.nil_append,e.entry,e.width] using run

end Quic.FrameNewCid.RISCV64
