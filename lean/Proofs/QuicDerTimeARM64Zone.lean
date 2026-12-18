import Proofs.QuicDerTimeARM64Year

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def zoneAddr (b : Buffers) (x : Input) := b.cursor + BitVec.ofNat 64 (x.content.length-1)

theorem zone_eq (b : Buffers) (x : Input) (h : 0 < x.content.length) :
    b.cursor + BitVec.ofNat 64 x.content.length + (-1) = zoneAddr b x := by
  unfold zoneAddr
  have e : x.content.length = x.content.length - 1 + 1 := by omega
  conv => lhs; rw [e,BitVec.ofNat_add]
  bv_omega

theorem last_test (z : BitVec 8) : (some (UInt8.ofBitVec z) ≠ some 90) ↔ z ≠ 90#8 := by
  rw [ne_eq,ne_eq,Option.some.injEq]
  exact not_congr ⟨fun h => congrArg UInt8.toBitVec h,fun h => congrArg UInt8.ofBitVec h⟩

theorem zoneTest (z : BitVec 8) :
    ConditionHolds .NE (AddWithCarry32 ((z.setWidth 64).setWidth 32) (~~~90#32) true).2 =
      decide (z ≠ 90#8) := by
  change (!((AddWithCarry32 _ _ _).1 == 0)) = _
  apply Bool.eq_iff_iff.mpr
  simp [AddWithCarry32,BitVec.setWidth_add]
  bv_omega

structure CheckedZone (a : Invocation os) (s : State) (n off : Nat) : Prop where
  active : Live a s off
  pos : reg s 19 = a.b.cursor
  tag : reg s 23 = BitVec.ofNat 64 a.input.tag.toNat
  width : reg s 20 = BitVec.ofNat 64 n

def zoneLog (b : Buffers) (x : Input) : List Event :=
  [⟨b.entry + 92,4,[]⟩,
   ⟨b.entry + 96,4,[(.read,zoneAddr b x,1)]⟩,
   ⟨b.entry + 100,4,[]⟩,
   ⟨b.entry + 104,4,[]⟩]

theorem checkZone {n : Nat} (e : Loaded load a) (pos : 0 < a.input.content.length)
    (c : SizedYear a s n) :
    ∃ t, Runs a (zoneLog a.b a.input) s t ∧
      CheckedZone a t n (if a.input.content.getLast? ≠ some 90 then 536 else 108) := by
  have h := c.testing
  have live := h.active
  have last := e.source.lastByte e.geometry live.bank.view pos
  have fit := e.source.lastInside e.geometry pos
  let addr := zoneAddr a.b a.input
  change a.input.content.getLast? = some ((bytes s.mem) addr.toNat) at last
  rw [byteAt] at last
  have p := live.atPC
  let u24 := op8b0a0269 s
  have r23 := site23 e p
  have p24 : At a u24 96 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have v : reg u24 9 + (-1) = addr := by
    change reg s 19 + reg s 10 + (-1) = _
    rw [h.pos,h.len]
    exact zone_eq _ _ pos
  have v' : reg u24 9 - 1 = addr := by rw [BitVec.sub_eq_add_neg];exact v
  let u25 := op385ff129 u24
  have r24 := site24 e p24
    (Framed.read e p24.frame _ _ (.inr (.inl (by rw [v];exact fit))))
  have p25 : At a u25 100 := by
    refine ⟨?_,p24.live,p24.frame⟩
    change u24.pc + 4 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  let u26 := op7101693f u25
  have r25 := site25 e p25
  have p26 : At a u26 104 := by
    refine ⟨?_,p25.live,p25.frame⟩
    change u25.pc + 4 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  have q := site26 e p26
  have cond : ConditionHolds .NE u26.pstate = decide (a.input.content.getLast? ≠ some 90) := by
    change ConditionHolds .NE (AddWithCarry32 (((s.mem.read8 (reg u24 9+(-1))).setWidth 64).setWidth 32)
      (~~~90#32) true).2 = _
    rw [v,zoneTest,last]
    exact decide_eq_decide.mpr (last_test _).symm
  let dest := a.b.entry + BitVec.ofNat 64 (if a.input.content.getLast? ≠ some 90 then 536 else 108)
  let z := {u26 with pc := dest}
  have jump : op54000d81 u26 = z := by
    unfold op54000d81 z dest
    rw [cond,p26.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at q
  have path := r23.append (r24.append (r25.append q))
  simp only [observe,v',List.cons_append,List.nil_append] at path
  exact ⟨z,path,⟨⟨rfl,p26.live,p26.frame⟩,live.stack,live.bank,live.out,live.vector,live.thread,live.fpsr,live.reserved⟩,h.pos,h.tag,c.width⟩

end Quic.DerTime.ARM64
