import Proofs.QuicAppFramesARM64PutReturn
import Proofs.QuicAppFramesGateProtect
import Expected.QuicAppFramesARM64GateImage
import Proofs.QuicAppFramesARM64LoopSites

namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {start : Nat} {base : Bytes} {j : Field} {i n : Nat}

open Arm64

theorem cmpNE (x y : Address) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  have h : ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
    apply Bool.eq_iff_iff.mpr
    simp [ConditionHolds, AddWithCarry64, ← BitVec.toNat_inj]
    have := x.isLt
    have := y.isLt
    omega
  change (!ConditionHolds .EQ _) = _
  rw [h]
  by_cases eq : x = y <;> simp [eq]

theorem subOne (x y : Address) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp [AddWithCarry64, BitVec.setWidth_add, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  calc
    1#64 + (~~~y + x) = (1#64 + ~~~y) + x := (BitVec.add_assoc _ _ _).symm
    _ = x + (1#64 + ~~~y) := BitVec.add_comm _ _
    _ = x + (~~~y + 1#64) := congrArg (fun w => x + w) (BitVec.add_comm _ _)

open Quic.StreamFrame.Registered (ByteWrite)

theorem iterateField (e : Loaded l a) (m : Moving a base start j s i (n+1)) :
    ∃ t, Path engine os.profile a.b (iterLog os.profile a.b start j i) s t ∧
      Moving a base start j t (i+1) n := by
  have g := e.geometry
  have h : Active a s (loopPC j) (start+i) := m.active
  have endAt := m.remaining
  have hit : i < (j.encoded a.b.q).length := by omega
  have dst : reg s 21 = fieldDest a.b start i := m.active.cursor
  have wire := g.fieldWrite m.filled.reach hit
  have valid : Writable os.profile a.b (fieldDest a.b start i) :=
    .inr (.inr (.inl (by simpa using offset_in g.wire wire (d := 0) (by decide))))
  have read : s.mem.canRead (reg s 9) 1 = true :=
    h.frame.read e _ _ (by rw [m.source];exact .inr (.inr (.inr (g.fieldRead hit))))
  let u := inst392 s
  have r0 := loopAt0 j e h.frame h.live h.pc read
  have p1 : u.pc = a.b.entry + BitVec.ofNat 64 (loopPC j+4) := by
    change s.pc+4 = _
    rw [h.pc,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have write : s.mem.canWrite (reg s 21) 1 = true :=
    h.frame.write e _ _ (by rw [dst];exact .inr (.inr (.inl wire)))
  let v := inst396 u
  have r1 := loopAt4 j (s := u) e h.frame h.live p1 write
  have p2 : v.pc = a.b.entry + BitVec.ofNat 64 (loopPC j+8) := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc]; cases j <;> rfl
  have store : v.mem = s.mem.write8 (fieldDest a.b start i)
      (s.mem.read8 (fieldSource os.profile a.b j i)) := by
    change s.mem.write8 (reg s 21) (((s.mem.read8 (reg s 9)).setWidth 64).setWidth 8) = _
    rw [dst,m.source];simp
  let t := inst400 v
  have after : Framed a v := h.frame.extend (by rw [store];exact byteFrame _ valid _)
  have r2 := loopAt8 j (s := v) e after h.live p2
  have p3 : t.pc = a.b.entry + BitVec.ofNat 64 (loopPC j+12) := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc]; cases j <;> rfl
  have r3 := loopAt12 j (s := t) e after h.live p3
  have path : Path engine os.profile a.b (iterLog os.profile a.b start j i) s (inst404 t) := by
    change Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 (loopPC j),4,[(.read,reg s 9,1)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 (loopPC j+4),4,[(.write,reg s 21,1)]⟩] u v at r1
    rw [m.source] at r0
    rw [dst] at r1
    exact r0.append (r1.append (r2.append r3))
  have wrote : ByteWrite (bytes s.mem) (bytes v.mem) (fieldDest a.b start i)
      (bytes s.mem (fieldSource os.profile a.b j i).toNat) := by
    rw [store,byteAtAddress]
    exact byteWrite _ _ _
  have filled := m.filled.next g hit wrote
  have count : reg t 10 = BitVec.ofNat 64 n := by
    change (AddWithCarry64 (reg s 10) (~~~1#64) true).1 = _
    rw [subOne,m.count];exact stepRemaining n
  have cond : ConditionHolds .NE t.pstate = true ↔ n ≠ 0 := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 10) (~~~1#64) true).2 = true ↔ _
    rw [cmpNE,m.count,decide_eq_true_eq]
    have eq : i+1+n = (j.encoded a.b.q).length := by omega
    apply not_congr
    rw [← remainingZero eq,← stepRemaining]
    bv_omega
  have final (vpc : Address) (pc : vpc = a.b.entry + BitVec.ofNat 64 (progressPC j n)) :
      Moving a base start j {t with pc := vpc} (i+1) n := by
    refine ⟨⟨after,pc,h.sp,h.arena,h.packet,h.connection,?_,h.limit,h.start,h.report,h.space,h.live,h.vectors,h.platform⟩,filled,by omega,?_,count,m.retirement⟩
    · change reg s 21+1 = fieldDest a.b start (i+1)
      rw [dst,destNext]
    · change reg s 9+1 = _
      rw [m.source,sourceNext]
  by_cases zero : n = 0
  · rw [inst404,if_neg (fun yes => cond.mp yes zero)] at path
    refine ⟨_,path,final _ ?_⟩
    rw [p3,progressPC,if_pos zero,nextPC];cases j <;> simp only [loopPC,BitVec.add_assoc] <;> rfl
  · rw [inst404,if_pos (cond.mpr zero)] at path
    refine ⟨_,path,final _ ?_⟩
    rw [p3,progressPC,if_neg zero];cases j <;> simp only [loopPC,BitVec.add_assoc] <;> rfl

end Quic.AppFrames.ARM64
