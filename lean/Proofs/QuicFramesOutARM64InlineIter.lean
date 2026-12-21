import Proofs.QuicFramesOutARM64InlineBody
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

variable {q : Quic.FramesOut.State}


open Quic.StreamFrame.Registered (ByteWrite Placed)
open Quic.StreamRead (address)
variable {i : Nat} {base : Bytes}

theorem inlineByte (e : Loaded l a) (m : Inline a q base s 884 i (n+1)) :
    ∃ t, Path engine os.profile a.b (inlineStepLog a.b q i) s t ∧
      Inline a q base t 884 (i+1) n := by
  have g := e.geometry
  have eq := m.remaining
  have hit : i+1 ≤ sendCount a.b q := by omega
  have room := m.filled.room
  have src := subinside (room.src g) (inside_offset (subvalid g.state (room.src g)) hit (by decide))
  have dst := subinside (room.dst g) (inside_offset (subvalid g.wire (room.dst g)) hit (by decide))
  have a0 := m.active
  have r0 := at_inst884 e a0.frame a0.live a0.pc
  rw [inst884,if_neg (show reg s 2 ≠ 0 by rw [m.count];exact m.nonzero)] at r0
  let z := {s with pc := s.pc+4}
  have p0 : z.pc = a.b.entry+888 := by
    change s.pc+4 = _
    rw [a0.pc,BitVec.add_assoc];rfl
  have hz : Inline a q base z 888 i (n+1) :=
    ⟨⟨a0.frame,p0,a0.sp,a0.arena,a0.packet,a0.connection,a0.cursor,a0.limit,a0.start,a0.report,a0.sprec,a0.space,a0.live,a0.vectors,a0.platform⟩,m.filled,m.remaining,m.dst,m.src,m.count⟩
  have h := hz.active
  have read : z.mem.canRead (reg z 1) 1 = true :=
    h.frame.read e _ _ (by rw [hz.src];exact .inl src)
  have write : z.mem.canWrite (reg z 0) 1 = true :=
    h.frame.write e _ _ (by rw [hz.dst];exact .inr (.inr (.inl dst)))
  let u := inst888 z
  have r1 := at_inst888 e h.frame h.live h.pc read
  have p1 : u.pc = a.b.entry+892 := by
    change z.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let v := inst892 u
  have r2 := at_inst892 (s := u) e h.frame h.live p1 write
  have p2 : v.pc = a.b.entry+896 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : v.mem = z.mem.write8 (address (a.b.atByte (payloadStart a.b q)) i) (z.mem.read8 (address (sourceAt a.b q) i)) := by
    change z.mem.write8 (reg z 0) (((z.mem.read8 (reg z 1)).setWidth 64).setWidth 8) = _
    rw [hz.dst,hz.src];simp
  have valid : Writable os.profile a.b (address (a.b.atByte (payloadStart a.b q)) i) :=
    .inr (.inr (.inl (room.dstHit g hit)))
  have after : Framed a v := h.frame.extend (by rw [store];exact byteFrame _ valid _)
  have wrote : ByteWrite (bytes z.mem) (bytes v.mem) (address (a.b.atByte (payloadStart a.b q)) i) (bytes z.mem (address (sourceAt a.b q) i).toNat) := by
    rw [store,byteAtAddress]
    exact byteWrite _ _ _
  have filled := hz.filled.byte g hit wrote
  let t := inst896 v
  have r3 := at_inst896 (s := v) e after h.live p2
  have p3 : t.pc = a.b.entry+900 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r4 := at_inst900 (s := t) e after h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+888,4,[(.read,reg z 1,1)]⟩] z u at r1
  change Path engine os.profile a.b [⟨a.b.entry+892,4,[(.write,reg z 0,1)]⟩] u v at r2
  rw [hz.src] at r1
  rw [hz.dst] at r2
  have pc : (inst900 t).pc = a.b.entry+884 := by
    change t.pc+(-16) = _
    rw [p3,BitVec.add_assoc];rfl
  refine ⟨_,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨after,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,filled,by omega,?_,?_,?_⟩
  · change reg z 0+1 = _
    rw [hz.dst,address,address,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · change reg z 1+1 = _
    rw [hz.src,address,address,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · change reg z 2-1 = _
    rw [hz.count,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

def inlineWordLog (b : Buffers) (q : Quic.FramesOut.State) (i : Nat) : List Event :=
  [⟨b.entry+860,4,[]⟩,⟨b.entry+864,4,[]⟩,
   ⟨b.entry+868,4,[(.read,address (sourceAt b q) i,8)]⟩,
   ⟨b.entry+872,4,[(.write,address (b.atByte (payloadStart b q)) i,8)]⟩,
   ⟨b.entry+876,4,[]⟩,⟨b.entry+880,4,[]⟩]

theorem testEight (e : Loaded l a) (m : Inline a q base s 860 i n) :
    ∃ t, Path engine os.profile a.b [⟨a.b.entry+860,4,[]⟩,⟨a.b.entry+864,4,[]⟩] s t ∧
      Inline a q base t (if n < 8 then 884 else 868) i n := by
  have h := m.active
  have path := at_inst860 e h.frame h.live h.pc
  let u := inst860 s
  have p : u.pc = a.b.entry+864 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have next := at_inst864 (s := u) e h.frame h.live p
  have cond : ConditionHolds .CC u.pstate = true ↔ n < 8 := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 2) (~~~(8#64)) true).2 = true ↔ _
    rw [unsignedBelow,m.count,BitVec.toNat_ofNat,Nat.mod_eq_of_lt m.small,decide_eq_true_eq]
    rfl
  by_cases lt : n < 8
  · rw [inst864,if_pos (cond.mpr lt)] at next
    rw [if_pos lt]
    refine ⟨_,path.append next,⟨h.frame,?_,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,m.filled,m.remaining,m.dst,m.src,m.count⟩
    change u.pc+20 = _
    rw [p,BitVec.add_assoc];rfl
  · rw [inst864,if_neg (mt cond.mp lt)] at next
    rw [if_neg lt]
    refine ⟨_,path.append next,⟨h.frame,?_,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,m.filled,m.remaining,m.dst,m.src,m.count⟩
    change u.pc+4 = _
    rw [p,BitVec.add_assoc];rfl

theorem inlineWord (e : Loaded l a) (m : Inline a q base s 860 i (n+8)) :
    ∃ t, Path engine os.profile a.b (inlineWordLog a.b q i) s t ∧
      Inline a q base t 860 (i+8) n := by
  have g := e.geometry
  have eq := m.remaining
  have hit : i+8 ≤ sendCount a.b q := by omega
  have room := m.filled.room
  have src := subinside (room.src g) (inside_offset (subvalid g.state (room.src g)) hit (by decide))
  have dst := subinside (room.dst g) (inside_offset (subvalid g.wire (room.dst g)) hit (by decide))
  obtain ⟨z,r0,hz⟩ := testEight e m
  rw [if_neg (by omega)] at hz
  have h := hz.active
  have read : z.mem.canRead (reg z 1) 8 = true :=
    h.frame.read e _ _ (by rw [hz.src];exact .inl src)
  have write : z.mem.canWrite (reg z 0) 8 = true :=
    h.frame.write e _ _ (by rw [hz.dst];exact .inr (.inr (.inl dst)))
  let u := inst868 z
  have r1 := at_inst868 e h.frame h.live h.pc read
  have p1 : u.pc = a.b.entry+872 := by
    change z.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  let v := inst872 u
  have r2 := at_inst872 (s := u) e h.frame h.live p1 write
  have p2 : v.pc = a.b.entry+876 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have store : v.mem = z.mem.write64 (address (a.b.atByte (payloadStart a.b q)) i) (z.mem.read64 (address (sourceAt a.b q) i)) := by
    change z.mem.write64 (reg z 0) (z.mem.read64 (reg z 1)) = _
    rw [hz.dst,hz.src]
  obtain ⟨after,wrote⟩ := store_at (t := v) e h.frame (.inr (.inr (.inl dst))) store
  have valid : (address (sourceAt a.b q) i).toNat + 8 ≤ 2^64 := subvalid g.state src
  rw [read_word _ _ valid] at wrote
  have filled := hz.filled.chunk g hit (u := bytes v.mem) (by
    rw [wrote];exact copyWordPlaced _ _ _ (subvalid g.wire dst) valid)
  let t := inst876 v
  have r3 := at_inst876 (s := v) e after h.live p2
  have p3 : t.pc = a.b.entry+880 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  have r4 := at_inst880 (s := t) e after h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+868,4,[(.read,reg z 1,8)]⟩] z u at r1
  change Path engine os.profile a.b [⟨a.b.entry+872,4,[(.write,reg z 0,8)]⟩] u v at r2
  rw [hz.src] at r1
  rw [hz.dst] at r2
  have pc : (inst880 t).pc = a.b.entry+860 := by
    change t.pc+(-20) = _
    rw [p3,BitVec.add_assoc];rfl
  refine ⟨_,r0.append (r1.append (r2.append (r3.append r4))),
    ⟨after,pc,h.sp,h.arena,h.packet,h.connection,h.cursor,h.limit,h.start,h.report,h.sprec,h.space,h.live,h.vectors,h.platform⟩,filled,by omega,?_,?_,?_⟩
  · change reg z 0+8 = _
    rw [hz.dst,address,address,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · change reg z 1+8 = _
    rw [hz.src,address,address,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · change reg z 2-8 = _
    rw [hz.count,BitVec.ofNat_add]
    exact BitVec.add_sub_cancel _ _

end Quic.FramesOut.ARM64
