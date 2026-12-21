import Proofs.QuicPacketBuildARM64Inline
import Proofs.QuicPacketBuildARM64Form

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
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Transfer}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i : Nat} {base : Bytes}

variable (j : MoveSite)

def nextMove (j : MoveSite) (n : Nat) := j.off+(if n = 0 then 20 else 4)

theorem inlineGate (e : Loaded l a) (m : Inline a q base s (j.off+0) i n) :
    ∃ t, Path engine os.profile a.b (gateLog j a.b) s t ∧
      Inline a q base t (nextMove j n) i n := by
  have h := m.active
  have path := at_move0 j e h.frame h.live h.pc
  cases n with
  | zero =>
    rw [move0,if_pos (show reg s 2 = 0 from m.count)] at path
    refine ⟨_,path,⟨h.frame,?_,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,m.sprec,m.filled,m.remaining,m.dst,m.src,m.count⟩
    change s.pc+20 = _
    rw [h.pc,BitVec.add_assoc];cases j <;> rfl
  | succ n =>
    rw [move0,if_neg (show reg s 2 ≠ 0 by rw [m.count];exact m.nonzero)] at path
    refine ⟨_,path,⟨h.frame,?_,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,m.sprec,m.filled,m.remaining,m.dst,m.src,m.count⟩
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];cases j <;> rfl

theorem inlineByte (e : Loaded l a) (m : Inline a q base s (j.off+4) i (n+1)) :
    ∃ t, Path engine os.profile a.b (inlineStepLog j a.b q i) s t ∧
      Inline a q base t (nextMove j n) (i+1) n := by
  have g := e.geometry
  have eq := m.remaining
  have hit : i+1 ≤ q.count := by omega
  have room := m.filled.room
  have src := room.srcByte g hit
  have dst := room.dstByte g hit
  have h := m.active
  have read : s.mem.canRead (reg s 1) 1 = true :=
    h.frame.read e _ _ (by rw [m.src];exact .inl src)
  have write : s.mem.canWrite (reg s 0) 1 = true :=
    h.frame.write e _ _ (by rw [m.dst];exact .inr (.inr (.inl dst)))
  let u := move4 s
  have r1 := at_move4 j e h.frame h.live h.pc read
  have p1 : u.pc = a.b.entry+BitVec.ofNat 64 (j.off+8) := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];cases j <;> rfl
  let v := move8 u
  have r2 := at_move8 j (s := u) e h.frame h.live p1 write
  have p2 : v.pc = a.b.entry+BitVec.ofNat 64 (j.off+12) := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];cases j <;> rfl
  have store : v.mem = s.mem.write8 (address (q.dst a.b) i) (s.mem.read8 (address (q.src) i)) := by
    change s.mem.write8 (reg s 0) (((s.mem.read8 (reg s 1)).setWidth 64).setWidth 8) = _
    rw [m.dst,m.src];simp
  have valid : Writable os.profile a.b (address (q.dst a.b) i) :=
    .inr (.inr (.inl (room.dstHit g hit)))
  have after : Framed a v := h.frame.extend (by rw [store];exact byteFrame _ valid _)
  have wrote : ByteWrite (bytes s.mem) (bytes v.mem) (address (q.dst a.b) i) (bytes s.mem (address (q.src) i).toNat) := by
    rw [store,byteAtAddress]
    exact byteWrite _ _ _
  have filled := m.filled.byte g hit wrote
  let t := move12 v
  have r3 := at_move12 j (s := v) e after h.live p2
  have p3 : t.pc = a.b.entry+BitVec.ofNat 64 (j.off+16) := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];cases j <;> rfl
  have r4 := at_move16 j (s := t) e after h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 (j.off+4),4,[(.read,reg s 1,1)]⟩] s u at r1
  change Path engine os.profile a.b [⟨a.b.entry+BitVec.ofNat 64 (j.off+8),4,[(.write,reg s 0,1)]⟩] u v at r2
  rw [m.src] at r1
  rw [m.dst] at r2
  have cond : ConditionHolds .NE t.pstate = true ↔ n ≠ 0 := by
    change (!ConditionHolds .EQ (AddWithCarry64 (reg s 2) (~~~(1#64)) true).2) = true ↔ _
    rw [cmpEq,m.count]
    simp only [Bool.not_eq_true',decide_eq_false_iff_not,← BitVec.toNat_inj,
      BitVec.toNat_ofNat,Nat.mod_eq_of_lt m.small]
    change (n+1 ≠ 1) ↔ _
    omega
  have path := r1.append (r2.append (r3.append r4))
  have dst' : reg t 0 = address (q.dst a.b) (i+1) := by
    change reg s 0+1 = _
    rw [m.dst,address,address,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have src' : reg t 1 = address q.src (i+1) := by
    change reg s 1+1 = _
    rw [m.src,address,address,BitVec.ofNat_add,BitVec.add_assoc];rfl
  have count : reg t 2 = BitVec.ofNat 64 n := by
    change reg s 2-1 = _
    rw [m.count,stepRemaining]
  have left : i+1+n = q.count := by omega
  have result (addr : Address) (pc : addr = a.b.entry + BitVec.ofNat 64 (nextMove j n)) :
      Inline a q base {t with pc := addr} (nextMove j n) (i+1) n :=
    ⟨⟨after,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,
      m.sprec,filled,left,dst',src',count⟩
  by_cases endLoop : n = 0
  · rw [move16,if_neg (mt cond.mp (fun h => h endLoop))] at path
    refine ⟨_,path,result _ ?_⟩
    rw [nextMove,if_pos endLoop,p3,BitVec.add_assoc];cases j <;> rfl
  · rw [move16,if_pos (cond.mpr endLoop)] at path
    refine ⟨_,path,result _ ?_⟩
    rw [nextMove,if_neg endLoop,p3,BitVec.add_assoc];cases j <;> rfl

end Quic.PacketBuild.ARM64
