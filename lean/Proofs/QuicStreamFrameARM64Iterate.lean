import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameARM64GateImage
import Proofs.QuicStreamFrameARM64LoopSites

namespace Quic.StreamFrame.ARM64
open Quic.Baseline Quic.StreamFrame.Registered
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

variable {fit : representable a.b.q} {j : Field} {i n : Nat}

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

theorem iterateField (e : Loaded l a) (m : Moving a fit j s i (n+1)) :
    ∃ t, Path engine os.profile a.b (iterLog os.profile a.b fit j i) s t ∧
      Moving a fit j t (i+1) n := by
  have g := e.geometry
  have w := m.writing
  have h : ExitAt a s (loopPC j) := w.exitAt
  have endAt := m.remaining
  have hit : i < (j.encoded a.b.q fit).length := by omega
  have dst : reg s 21 = fieldDest a.b fit j i := w.dest
  have wire := g.fieldWrite w.filled.reach hit
  have valid : Writable os.profile a.b (fieldDest a.b fit j i) :=
    .inr (.inl (by simpa using offset_in g.wire wire (d := 0) (by decide)))
  have read : s.mem.canRead (reg s 11) 1 = true :=
    h.frame.read e _ _ (by rw [m.source];exact .inr (.inr (.inr (.inr (g.fieldRead hit)))))
  let u := inst344 s
  have r0 := loopAt0 j e h.frame h.live h.pc read
  have p1 : u.pc = a.b.entry + BitVec.ofNat 64 (loopPC j+4) := by
    change s.pc+4 = _
    rw [h.pc,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have write : s.mem.canWrite (reg s 21) 1 = true :=
    h.frame.write e _ _ (by rw [dst];exact .inr (.inl wire))
  let v := inst348 u
  have r1 := loopAt4 j (s := u) e h.frame h.live p1 write
  have p2 : v.pc = a.b.entry + BitVec.ofNat 64 (loopPC j+8) := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc]; cases j <;> rfl
  have store : v.mem = s.mem.write8 (fieldDest a.b fit j i)
      (s.mem.read8 (fieldSource os.profile a.b j i)) := by
    change s.mem.write8 (reg s 21) (((s.mem.read8 (reg s 11)).setWidth 64).setWidth 8) = _
    rw [dst,m.source];simp
  let t := inst352 v
  have after : Framed a v := h.frame.extend (by rw [store];exact byteFrame _ valid _)
  have r2 := loopAt8 j (s := v) e after h.live p2
  have p3 : t.pc = a.b.entry + BitVec.ofNat 64 (loopPC j+12) := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc]; cases j <;> rfl
  have r3 := loopAt12 j (s := t) e after h.live p3
  have path : Path engine os.profile a.b (iterLog os.profile a.b fit j i) s (inst356 t) := by
    change Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 (loopPC j),4,[(.read,reg s 11,1)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 (loopPC j+4),4,[(.write,reg s 21,1)]⟩] u v at r1
    rw [m.source] at r0
    rw [dst] at r1
    exact r0.append (r1.append (r2.append r3))
  have wrote : ByteWrite (bytes s.mem) (bytes v.mem) (fieldDest a.b fit j i)
      (bytes s.mem (fieldSource os.profile a.b j i).toNat) := by
    rw [store,byteAtAddress]
    exact byteWrite _ _ _
  have filled := w.filled.next g hit wrote
  have count : reg t 12 = BitVec.ofNat 64 n := by
    change (AddWithCarry64 (reg s 12) (~~~1#64) true).1 = _
    rw [subOne,m.count];exact stepRemaining n
  have cond : ConditionHolds .NE t.pstate = true ↔ n ≠ 0 := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 12) (~~~1#64) true).2 = true ↔ _
    rw [cmpNE,m.count,decide_eq_true_eq]
    have eq : i+1+n = (j.encoded a.b.q fit).length := by omega
    apply not_congr
    rw [← remainingZero eq,← stepRemaining]
    bv_omega
  have final (vpc : Address) (pc : vpc = a.b.entry + BitVec.ofNat 64 (progressPC j n)) :
      Moving a fit j {t with pc := vpc} (i+1) n := by
    refine ⟨⟨⟨after,h.live,pc,h.sp,h.ambient,filled.restore g⟩,filled,?_,
      w.stream,w.request,w.packet,w.report,w.count,w.total,w.selectedFin⟩,by omega,?_,count⟩
    · change reg s 21+1 = fieldDest a.b fit j (i+1)
      rw [dst,destNext hit]
    · change reg s 11+1 = _
      rw [m.source,sourceNext]
  by_cases zero : n = 0
  · rw [inst356,if_neg (fun yes => cond.mp yes zero)] at path
    refine ⟨_,path,final _ ?_⟩
    rw [p3,progressPC,if_pos zero,nextPC];cases j <;> simp only [loopPC,BitVec.add_assoc] <;> rfl
  · rw [inst356,if_pos (cond.mpr zero)] at path
    refine ⟨_,path,final _ ?_⟩
    rw [p3,progressPC,if_neg zero];cases j <;> simp only [loopPC,BitVec.add_assoc] <;> rfl

end Quic.StreamFrame.ARM64
