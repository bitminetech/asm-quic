import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidRISCV64ByteStep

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

variable {h : Prefix} {d : Controls} {id src dst n i : Nat} {m : Bytes}

def idTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 406, 2, []⟩,
   ⟨p.entry + 408, 4, []⟩]

theorem idTest (e : Loaded load a) (small : n ≤ 20) (lt : i < n)
    (q : Moving a h d id m src dst n i s) (p129 : At (a := a) load s 406) :
    ∃ t, Runs a (idTestLog a.b) s t ∧ Moving a h d id m src dst n (i+1) t ∧
      At (a := a) load t (if i+1 < n then 390 else 412) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (i+1)).toNat = i+1 := nat64 (by omega)
  have right : (BitVec.ofNat 64 n).toNat = n := nat64 (by omega)
  obtain ⟨r129,p130⟩ := one_addi e p129 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ q.cursor 1 rfl
  have inc : BitVec.ofNat 64 i + sign_extend (m := 64) (1 : BitVec 12) = BitVec.ofNat 64 (i+1) :=
    (BitVec.ofNat_add i 1).symm
  rw [inc] at r129 p130
  let u130 := regStep load.actualEntry 406 s 5 (BitVec.ofNat 64 (i+1))
  change At (a := a) load u130 408 at p130
  have w129 : HasWord u130 5 (BitVec.ofNat 64 (i+1)) := word_set (validReg _ (by decide)) _
  have path := one_bltu e p130 (by decide) (lhs := 5) (rhs := 13) (target := 390)
    (-18) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (w129) (q.len.regKeep (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,left,right,decide_eq_true_eq] at path
  by_cases b : i+1 < n
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r130,next⟩ := path
    have run := r129.append (r130)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).jump⟩,(q.conn.regKeep (by decide)).jump,(q.output.regKeep (by decide)).jump,(q.next.regKeep (by decide)).jump,(q.prior.regKeep (by decide)).jump,(q.queued.regKeep (by decide)).jump,(q.src.regKeep (by decide)).jump,(q.dst.regKeep (by decide)).jump,(q.len.regKeep (by decide)).jump,(w129).jump,q.init.write.jump⟩,next⟩
    simpa only [observe,idTestLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r130,next⟩ := path
    have run := r129.append (r130)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).skip⟩,(q.conn.regKeep (by decide)).skip,(q.output.regKeep (by decide)).skip,(q.next.regKeep (by decide)).skip,(q.prior.regKeep (by decide)).skip,(q.queued.regKeep (by decide)).skip,(q.src.regKeep (by decide)).skip,(q.dst.regKeep (by decide)).skip,(q.len.regKeep (by decide)).skip,(w129).skip,q.init.write.skip⟩,next⟩
    simpa only [observe,idTestLog,List.cons_append,List.nil_append,e.entry,e.width] using run

def tokenTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 438, 2, []⟩,
   ⟨p.entry + 440, 4, []⟩]

theorem tokenTest (e : Loaded load a) (small : n ≤ 20) (lt : i < n)
    (q : Moving a h d id m src dst n i s) (p139 : At (a := a) load s 438) :
    ∃ t, Runs a (tokenTestLog a.b) s t ∧ Moving a h d id m src dst n (i+1) t ∧
      At (a := a) load t (if i+1 < n then 422 else 444) := by
  have c := q.base
  have left : (BitVec.ofNat 64 (i+1)).toNat = i+1 := nat64 (by omega)
  have right : (BitVec.ofNat 64 n).toNat = n := nat64 (by omega)
  obtain ⟨r139,p140⟩ := one_addi e p139 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ q.cursor 1 rfl
  have inc : BitVec.ofNat 64 i + sign_extend (m := 64) (1 : BitVec 12) = BitVec.ofNat 64 (i+1) :=
    (BitVec.ofNat_add i 1).symm
  rw [inc] at r139 p140
  let u140 := regStep load.actualEntry 438 s 5 (BitVec.ofNat 64 (i+1))
  change At (a := a) load u140 440 at p140
  have w139 : HasWord u140 5 (BitVec.ofNat 64 (i+1)) := word_set (validReg _ (by decide)) _
  have path := one_bltu e p140 (by decide) (lhs := 5) (rhs := 13) (target := 422)
    (-18) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (w139) (q.len.regKeep (by decide)) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,left,right,decide_eq_true_eq] at path
  by_cases b : i+1 < n
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r140,next⟩ := path
    have run := r139.append (r140)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).jump⟩,(q.conn.regKeep (by decide)).jump,(q.output.regKeep (by decide)).jump,(q.next.regKeep (by decide)).jump,(q.prior.regKeep (by decide)).jump,(q.queued.regKeep (by decide)).jump,(q.src.regKeep (by decide)).jump,(q.dst.regKeep (by decide)).jump,(q.len.regKeep (by decide)).jump,(w139).jump,q.init.write.jump⟩,next⟩
    simpa only [observe,tokenTestLog,List.cons_append,List.nil_append,e.entry,e.width] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r140,next⟩ := path
    have run := r139.append (r140)
    refine ⟨_,?_,⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(c.sp.regKeep (by decide)).skip⟩,(q.conn.regKeep (by decide)).skip,(q.output.regKeep (by decide)).skip,(q.next.regKeep (by decide)).skip,(q.prior.regKeep (by decide)).skip,(q.queued.regKeep (by decide)).skip,(q.src.regKeep (by decide)).skip,(q.dst.regKeep (by decide)).skip,(q.len.regKeep (by decide)).skip,(w139).skip,q.init.write.skip⟩,next⟩
    simpa only [observe,tokenTestLog,List.cons_append,List.nil_append,e.entry,e.width] using run

end Quic.FrameNewCid.RISCV64
