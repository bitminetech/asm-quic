import Proofs.QuicPacketBuildARM64Role
import Proofs.QuicCryptoOutARM64Compare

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

open Quic.StreamFrame.Registered (ByteWrite)

def budgetLog (b : Buffers) : List Event :=
  [⟨b.entry+236,4,[]⟩,
   ⟨b.entry+240,4,[]⟩,
   ⟨b.entry+244,4,[]⟩,
   ⟨b.entry+248,4,[]⟩,
   ⟨b.entry+252,4,[]⟩]

theorem budgetScope (e : Loaded l a) : Scoped os.profile a.b (budgetLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 236)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 244)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 248)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 252)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem budgetPath (e : Loaded l a) (c : Positioned a s 236)
    (count : reg s 1 = (BitVec.ofNat 64 (retryCount a.b))) :
    ∃ t, Path engine os.profile a.b (budgetLog a.b) s t ∧
      Positioned a t (if retryBudget a.b < retryCount a.b then 532 else 256) ∧
      reg t 1 = (BitVec.ofNat 64 (retryCount a.b)) ∧
      reg t 0 = (longCursor a.b) := by
  have g := e.geometry
  have h := c.active
  have p0 : s.pc = a.b.entry+236 := h.pc
  let u1 := inst236 s
  have r0 := at_inst236 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨a.b.entry+236,4,[]⟩] s u1 at r0
  have p1 : u1.pc = a.b.entry+240 := by
    change s.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst240 u1
  have r1 := at_inst240 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨a.b.entry+240,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+244 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst244 u2
  have r2 := at_inst244 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨a.b.entry+244,4,[]⟩] u2 u3 at r2
  have p3 : u3.pc = a.b.entry+248 := by
    change u2.pc+4 = _
    rw [p2,BitVec.add_assoc];rfl
  let u4 := inst248 u3
  have r3 := at_inst248 (s := u3) e h.frame h.live p3
  change Path engine os.profile a.b [⟨a.b.entry+248,4,[]⟩] u3 u4 at r3
  have p4 : u4.pc = a.b.entry+252 := by
    change u3.pc+4 = _
    rw [p3,BitVec.add_assoc];rfl
  have r4 := at_inst252 (s := u4) e h.frame h.live p4
  have path : Path engine os.profile a.b (budgetLog a.b) s (inst252 u4) := by
    exact (r0.append (r1.append (r2.append (r3)))).append r4
  have flag : ConditionHolds .HI u4.pstate = true ↔
      retryBudget a.b < retryCount a.b := by
    change ConditionHolds .HI (AddWithCarry64 (reg s 1) (~~~(reg s 22+1176-reg s 24)) true).2 = true ↔ _
    rw [count,h.output,c.dst,longCursor,g.remaining,Quic.CryptoOut.ARM64.unsignedHi,decide_eq_true_eq]
    exact e.fields.tooLarge
  by_cases large : retryBudget a.b < retryCount a.b
  · rw [inst252,if_pos (flag.mpr large)] at path
    rw [if_pos large]
    refine ⟨_,path,⟨⟨h.frame,?_,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.sprec,c.placed,c.dst⟩,count,c.dst⟩
    change u4.pc+280 = _
    rw [p4,BitVec.add_assoc];rfl
  · rw [inst252,if_neg (mt flag.mp large)] at path
    rw [if_neg large]
    refine ⟨_,path,⟨⟨h.frame,?_,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.sprec,c.placed,c.dst⟩,count,c.dst⟩
    change u4.pc+4 = _
    rw [p4,BitVec.add_assoc];rfl

end Quic.PacketBuild.ARM64
