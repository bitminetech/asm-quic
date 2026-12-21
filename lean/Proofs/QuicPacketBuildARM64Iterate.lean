import Proofs.QuicPacketBuildARM64PutReturn
import Proofs.QuicPacketBuildARM64LoopSites

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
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

variable {start : Nat} {base : Bytes} {j : VarField} {i n : Nat}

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

open Quic.StreamFrame.Registered (ByteWrite)

theorem iterateField (e : Loaded l a) (m : Moving a base start j s i (n+1)) :
    ∃ t, Path engine os.profile a.b (iterLog os.profile a.b start j i) s t ∧
      Moving a base start j t (i+1) n := by
  have g := e.geometry
  have h : Active a s (loopPC j) a.b.cursor := m.active
  have endAt := m.remaining
  have hit : i < (j.encoded a.b).length := by omega
  have dst : reg s 0 = fieldDest a.b start i := m.dest
  have wire := g.fieldWrite m.filled.reach hit
  have valid : Writable os.profile a.b (fieldDest a.b start i) :=
    .inr (.inr (.inl (by simpa using offset_in g.wire wire (d := 0) (by decide))))
  have read : s.mem.canRead (reg s 1) 1 = true :=
    h.frame.read e _ _ (by rw [m.source];exact .inr (.inr (.inr (g.fieldRead hit))))
  let u := inst316 s
  have r0 := loopAt0 j e h.frame h.live h.pc read
  have p1 : u.pc = a.b.entry + BitVec.ofNat 64 (loopPC j+4) := by
    change s.pc+4 = _
    rw [h.pc,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have write : s.mem.canWrite (reg s 0) 1 = true :=
    h.frame.write e _ _ (by rw [dst];exact .inr (.inr (.inl wire)))
  let v := inst320 u
  have r1 := loopAt4 j (s := u) e h.frame h.live p1 write
  have p2 : v.pc = a.b.entry + BitVec.ofNat 64 (loopPC j+8) := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc]; cases j <;> rfl
  have store : v.mem = s.mem.write8 (fieldDest a.b start i)
      (s.mem.read8 (fieldSource os.profile a.b j i)) := by
    change s.mem.write8 (reg s 0) (((s.mem.read8 (reg s 1)).setWidth 64).setWidth 8) = _
    rw [dst,m.source];simp
  let t := inst324 v
  have after : Framed a v := h.frame.extend (by rw [store];exact byteFrame _ valid _)
  have r2 := loopAt8 j (s := v) e after h.live p2
  have p3 : t.pc = a.b.entry + BitVec.ofNat 64 (loopPC j+12) := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc]; cases j <;> rfl
  have r3 := loopAt12 j (s := t) e after h.live p3
  have path : Path engine os.profile a.b (iterLog os.profile a.b start j i) s (inst328 t) := by
    change Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 (loopPC j),4,[(.read,reg s 1,1)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 (loopPC j+4),4,[(.write,reg s 0,1)]⟩] u v at r1
    rw [m.source] at r0
    rw [dst] at r1
    exact r0.append (r1.append (r2.append r3))
  have wrote : ByteWrite (bytes s.mem) (bytes v.mem) (fieldDest a.b start i)
      (bytes s.mem (fieldSource os.profile a.b j i).toNat) := by
    rw [store,byteAtAddress]
    exact byteWrite _ _ _
  have filled := m.filled.next g hit wrote
  have cond : ConditionHolds .NE t.pstate = true ↔ n ≠ 0 := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 0 + 1) (~~~(reg s 3)) true).2 = true ↔ _
    rw [cmpNE,dst,destNext,m.endPtr,decide_eq_true_eq]
    apply not_congr
    unfold fieldDest
    rw [← BitVec.toNat_inj]
    have := m.filled.reach
    rw [g.atByteNat (by omega),g.atByteNat (by omega)]
    omega
  have final (vpc : Address) (pc : vpc = a.b.entry + BitVec.ofNat 64 (progressPC j n)) :
      Moving a base start j {t with pc := vpc} (i+1) n := by
    refine ⟨⟨after,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,m.sprec,m.token,?_,filled,by omega,?_,m.endPtr⟩
    · change reg s 0+1 = fieldDest a.b start (i+1)
      rw [dst,destNext]
    · change reg s 1+1 = _
      rw [m.source,sourceNext]
  by_cases zero : n = 0
  · rw [inst328,if_neg (fun yes => cond.mp yes zero)] at path
    refine ⟨_,path,final _ ?_⟩
    rw [p3,progressPC,if_pos zero,nextPC];cases j <;> simp only [loopPC,BitVec.add_assoc] <;> rfl
  · rw [inst328,if_pos (cond.mpr zero)] at path
    refine ⟨_,path,final _ ?_⟩
    rw [p3,progressPC,if_neg zero];cases j <;> simp only [loopPC,BitVec.add_assoc] <;> rfl

end Quic.PacketBuild.ARM64
