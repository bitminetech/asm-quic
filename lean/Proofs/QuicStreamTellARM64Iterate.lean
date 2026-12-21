import Proofs.QuicStreamTellARM64Moving

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Move} {len i n : Nat}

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

theorem iterateByte (e : Loaded l a) (z : Shift a.b q len)
    (loop : Moving a m slots q len s i (n+1)) :
    ∃ t, Path engine os.profile a.b (iterLog a.b q i) s t ∧
      Moving a m slots q len t (i+1) n := by
  have g := e.geometry
  have h : Active a s 508 := loop.active
  have endAt := loop.remaining
  have hit : i < len := by omega
  have dst := loop.dest
  have wire := z.write g hit
  have valid : Writable os.profile a.b (atByte q.dst i) :=
    .inl (offset_in g.state z.dst hit)
  have read : s.mem.canRead (reg s 1) 1 = true :=
    h.frame.read e _ _ (by rw [loop.source];exact .inl (z.read g hit))
  let u := inst508 s
  have r0 := at_inst508 e h.frame h.live h.pc read
  have p1 : u.pc = a.b.entry + 512 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have write : s.mem.canWrite (reg s 0) 1 = true :=
    h.frame.write e _ _ (by rw [dst];exact .inl wire)
  let v := inst512 u
  have r1 := at_inst512 (s := u) e h.frame h.live p1 write
  have p2 : v.pc = a.b.entry + 516 := by
    change u.pc+4 = _
    rw [p1,BitVec.add_assoc]; rfl
  have store : v.mem = s.mem.write8 (atByte q.dst i)
      (s.mem.read8 (atByte q.src i)) := by
    change s.mem.write8 (reg s 0) (((s.mem.read8 (reg s 1)).setWidth 64).setWidth 8) = _
    rw [dst,loop.source];simp
  let t := inst516 v
  have after : Framed a v := h.frame.extend (by rw [store];exact byteFrame _ valid _)
  have r2 := at_inst516 (s := v) e after h.live p2
  have p3 : t.pc = a.b.entry + 520 := by
    change v.pc+4 = _
    rw [p2,BitVec.add_assoc]; rfl
  have r3 := at_inst520 (s := t) e after h.live p3
  have path : Path engine os.profile a.b (iterLog a.b q i) s (inst520 t) := by
    change Path engine os.profile a.b [⟨a.b.entry+508,4,[(.read,reg s 1,1)]⟩] s u at r0
    change Path engine os.profile a.b [⟨a.b.entry+512,4,[(.write,reg s 0,1)]⟩] u v at r1
    rw [loop.source] at r0
    rw [dst] at r1
    exact r0.append (r1.append (r2.append r3))
  have wrote : ByteWrite (bytes s.mem) (bytes v.mem) (atByte q.dst i)
      (bytes s.mem (atByte q.src i).toNat) := by
    rw [store,show bytes s.mem (atByte q.src i).toNat = UInt8.ofBitVec (s.mem.read8 (atByte q.src i)) from Quic.StreamAdvance.ARM64.bytes_address _ _]
    exact byteWrite _ _ _
  have filled := z.step g hit loop.bank wrote
  have count : reg t 2 = BitVec.ofNat 64 n := by
    change (AddWithCarry64 (reg s 2) (~~~1#64) true).1 = _
    rw [subOne,loop.count];exact decrease n
  have cond : ConditionHolds .NE t.pstate = true ↔ n ≠ 0 := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 2) (~~~1#64) true).2 = true ↔ _
    rw [cmpNE,loop.count,decide_eq_true_eq]
    have eq : i+1+n = len := by omega
    apply not_congr
    rw [← z.zero eq,← decrease]
    bv_omega
  have final (vpc : Address) (pc : vpc = a.b.entry + BitVec.ofNat 64 (progressPC n)) :
      Moving a m slots q len {t with pc := vpc} (i+1) n := by
    refine ⟨⟨after,pc,h.sp,h.arena,h.actions,h.stream,h.connection,h.freed,h.live,h.vectors,h.platform⟩,
      filled,by omega,?_,?_,count⟩
    · change reg s 1+1 = _
      rw [loop.source,atByte_succ]
    · change reg s 0+1 = _
      rw [dst,atByte_succ]
  by_cases zero : n = 0
  · rw [inst520,if_neg (fun yes => cond.mp yes zero)] at path
    refine ⟨_,path,final _ ?_⟩
    rw [p3,progressPC,if_pos zero];rw [BitVec.add_assoc];rfl
  · rw [inst520,if_pos (cond.mpr zero)] at path
    refine ⟨_,path,final _ ?_⟩
    rw [p3,progressPC,if_neg zero];rw [BitVec.add_assoc];rfl

end Quic.StreamTell.ARM64
