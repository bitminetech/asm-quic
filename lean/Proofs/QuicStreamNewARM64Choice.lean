import Proofs.QuicStreamNewARM64Identity

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

theorem pendingTest (x : Address) :
    ConditionHolds .EQ (AddWithCarry64 x 1 false).2 = decide (x = -1) := by
  change (((0#65 + (1#65 + x.setWidth 65)).setWidth 64) == 0#64) = _
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq,decide_eq_true_eq,← BitVec.toNat_inj,BitVec.toNat_add,
    BitVec.toNat_setWidth,BitVec.toNat_neg,BitVec.toNat_ofNat,BitVec.toNat_one,BitVec.toNat_zero,
    show (1 : BitVec 64).toNat = 1 by rfl]
  omega

def flagsLog (p : Buffers) (l : Layout) (i : Nat) : List Event :=
  [⟨p.entry + 140, 4, []⟩,
   ⟨p.entry + 144, 4, []⟩,
   ⟨p.entry + 148, 4, []⟩,
   ⟨p.entry + 152, 4, [(.write, ptr p (l.base.slot i) + 48, 8)]⟩]

theorem flags_field (e : Loaded load a) (k : Building a i 4 s 140)
    (id : reg s 20 = BitVec.ofNat 64 ((StreamNew.decode (request a)).id)) :
    ∃ t, Runs a (flagsLog (buffers a) a.input.layout i) s t ∧
      Building a i 5 t 156 ∧ ConditionHolds .EQ t.pstate = (StreamNew.decode (request a)).pending := by
  let c := k.control
  have room := Resources.room (p := buffers a) a.input
  have fit := room.slot i k.ok
  have p35 := c.atPC (off := 140) k.pc
  let u36 := opb100069f s
  have r35 := site35 e p35
  have p36 : At a u36 144 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p35.pc,BitVec.add_assoc]
    rfl
  let u37 := op9a9f17f5 u36
  have r36 := site36 e p36
  have p37 : At a u37 148 := by
    refine ⟨?_,c.live,c.frame⟩
    change u36.pc + 4 = _
    rw [p36.pc,BitVec.add_assoc]
    rfl
  let u38 := opb27f02a9 u37
  have r37 := site37 e p37
  have p38 : At a u38 152 := by
    refine ⟨?_,c.live,c.frame⟩
    change u37.pc + 4 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  have test : ConditionHolds .EQ u36.pstate = (StreamNew.decode (request a)).pending := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 20) 1 false).2 = _
    rw [id,pendingTest]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,pending_iff]
  have ne : ConditionHolds .NE u36.pstate = !(StreamNew.decode (request a)).pending := congrArg Bool.not test
  have fitW : (a.input.layout.base.slot i) + 48 + 8 ≤ (buffers a).extent := by omega
  have dst : reg u38 22 + 48 = ptr (buffers a) ((a.input.layout.base.slot i) + 48) := by
    have eq : reg u38 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
    rw [eq]
    exact ptr_add _ _ 48
  have grant : inside (buffers a).stateRegion (reg u38 22 + 48) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : reg u38 9 = BitVec.ofNat 64 (if (StreamNew.decode (request a)).pending then 3 else 2) := by
    change (if ConditionHolds .NE u36.pstate then (0 : Address) else 1) ||| 2#64 = _
    rw [ne]
    cases (StreamNew.decode (request a)).pending <;> rfl
  let u39 := opf9001ac9 u38
  have r38 := site38 e p38 (c.frame.write e _ _ (.inl grant))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u39) (w := reg u38 9) (.inl grant) rfl
  rw [dst,val] at mem
  have bound : (if (StreamNew.decode (request a)).pending then 3 else 2) < 2^64 := by split <;> decide
  obtain ⟨view,spill⟩ := c.stored e (t := u39) fitW bound mem
  have p39 : At a u39 156 := by
    refine ⟨?_,c.live,f⟩
    change u38.pc + 4 = _
    rw [p38.pc,BitVec.add_assoc]
    rfl
  have path := (((r35.append r36).append r37).append r38)
  have storeAddr : reg u38 22 = ptr (buffers a) (a.input.layout.base.slot i) := k.slot
  simp only [observe,storeAddr,List.cons_append,List.nil_append] at path
  exact ⟨u39,path,⟨k.ok,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,p39.pc,k.conn,k.slot⟩,test⟩

end Quic.StreamNew.ARM64
