import Proofs.QuicFrameNewCidSize
import Proofs.QuicFrameNewCidARM64Measure

namespace Quic.FrameNewCid.ARM64

open Arm64
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open EthLib.Networking.Quic (Varint)

open Quic.Vget (relativeAddress)
open Quic.Vget.ARM64 (compareFlags compareCarry)

def testZeroLog (p : Buffers) : List Event :=
  [⟨p.entry + 184, 4, []⟩]

theorem testZero (e : Loaded load a) {seq prior : Varint} {i n : Nat}
    (hn : n < 256) (q : Measured a seq prior i n s) (p46 : At a s 184) :
    ∃ t, Runs a (testZeroLog a.b) s t ∧ Measured a seq prior i n t ∧
      At a t (if n = 0 then 596 else 188) := by
  have c := q.base
  have size : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have zero : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by rw [← BitVec.toNat_inj,size]; rfl
  have bit : (reg s 3 == 0#64) = decide (n = 0) := by
    apply Bool.eq_iff_iff.mpr; simp only [q.len,beq_iff_eq,zero,decide_eq_true_eq]
  have r46 := site46 e p46
  have run := r46
  let t := {s with pc := (buffers a).entry + BitVec.ofNat 64 (if n = 0 then 596 else 188)}
  have eq : opb4000ce3 s = t := by
    unfold opb4000ce3 t
    rw [bit,p46.pc]
    by_cases b : n = 0 <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.packet,q.output,q.stop,q.cursor,q.seq,q.prior,q.len⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testZeroLog,List.cons_append,List.nil_append] using run

def testLimitLog (p : Buffers) : List Event :=
  [⟨p.entry + 188, 4, []⟩,
   ⟨p.entry + 192, 4, []⟩,
   ⟨p.entry + 196, 4, []⟩]

theorem testLimit (e : Loaded load a) {seq prior : Varint} {i n : Nat}
    (hn : n < 256) (q : Measured a seq prior i n s) (p47 : At a s 188) :
    ∃ t, Runs a (testLimitLog a.b) s t ∧ Measured a seq prior i n t ∧
      At a t (if 20 < n then 596 else 200) := by
  have c := q.base
  have size : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  let u48 := opd2800287 s
  have r47 := site47 e p47
  have p48 : At a u48 192 := by
    refine ⟨?_,p47.live,p47.frame⟩
    change s.pc + 4 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  have lim : reg u48 7 = 20#64 := rfl
  have lengthReg : reg u48 3 = BitVec.ofNat 64 n := q.len
  have top : (20#64).toNat = 20 := rfl
  let u49 := opeb0300ff u48
  have r48 := site48 e p48
  have p49 : At a u49 196 := by
    refine ⟨?_,p48.live,p48.frame⟩
    change u48.pc + 4 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  have bit : ConditionHolds .CC u49.pstate = decide (20 < n) := by
    change (!(compareFlags (reg u48 7) (reg u48 3)).c) = _
    rw [compareCarry,lim,lengthReg,top,size]
    apply Bool.eq_iff_iff.mpr
    simp
  have r49 := site49 e p49
  have run := r47.append (r48.append (r49))
  let t := {u49 with pc := (buffers a).entry + BitVec.ofNat 64 (if 20 < n then 596 else 200)}
  have eq : op54000c83 u49 = t := by
    unfold op54000c83 t
    rw [bit,p49.pc]
    by_cases b : 20 < n <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28,c.sp⟩,q.conn,q.packet,q.output,q.stop,q.cursor,q.seq,q.prior,q.len⟩,rfl,c.live,c.frame⟩
  simpa only [observe,testLimitLog,List.cons_append,List.nil_append] using run

end Quic.FrameNewCid.ARM64
