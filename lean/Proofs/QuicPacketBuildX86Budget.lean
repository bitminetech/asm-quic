import Proofs.QuicPacketBuildX86Role
import Proofs.QuicCryptoOutX86Compare

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

def budgetLog (b : Buffers) : List Event :=
  [⟨b.entry+224,7,[]⟩,
   ⟨b.entry+231,3,[]⟩,
   ⟨b.entry+234,3,[]⟩,
   ⟨b.entry+237,6,[]⟩]

theorem budgetScope (e : Loaded l a) : Scoped os.profile a.b (budgetLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 224)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 231)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 234)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 237)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem budgetPath (e : Loaded l a) (c : Positioned a s 224)
    (count : s.regs.rsi = (BitVec.ofNat 64 (retryCount a.b))) :
    ∃ t, Path engine os.profile a.b (budgetLog a.b) s t ∧
      Positioned a t (if retryBudget a.b < retryCount a.b then 534 else 243) ∧
      t.regs.rsi = (BitVec.ofNat 64 (retryCount a.b)) := by
  have g := e.geometry
  have h := c.active
  have p0 : s.rip = a.b.entry+224 := h.pc
  let u1 := inst224 s
  have r0 := at_inst224 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,7,[]⟩] s u1 at r0
  rw [p0] at r0
  have p1 : u1.rip = a.b.entry+231 := by
    change s.rip+7 = _
    rw [p0,BitVec.add_assoc];rfl
  let u2 := inst231 u1
  have r1 := at_inst231 (s := u1) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u1.rip,3,[]⟩] u1 u2 at r1
  rw [p1] at r1
  have p2 : u2.rip = a.b.entry+234 := by
    change u1.rip+3 = _
    rw [p1,BitVec.add_assoc];rfl
  let u3 := inst234 u2
  have r2 := at_inst234 (s := u2) e h.frame h.live p2
  change Path engine os.profile a.b [⟨u2.rip,3,[]⟩] u2 u3 at r2
  rw [p2] at r2
  have p3 : u3.rip = a.b.entry+237 := by
    change u2.rip+3 = _
    rw [p2,BitVec.add_assoc];rfl
  have r3 := at_inst237 (s := u3) e h.frame h.live p3
  have path : Path engine os.profile a.b (budgetLog a.b) s (inst237 u3) := by
    change Path engine os.profile a.b [⟨u3.rip,6,[]⟩] _ _ at r3
    rw [p3] at r3
    exact (r0.append (r1.append (r2))).append r3
  have flag : Cc.a.eval u3.flags = true ↔
      retryBudget a.b < retryCount a.b := by
    change Cc.a.eval (Flags.sub .q s.regs.rsi (s.regs.r13+1176-s.regs.rax) u2.flags) = true ↔ _
    rw [count,h.output,c.dst,longCursor,g.remaining,Quic.CryptoOut.X86_64.unsignedHi,decide_eq_true_eq]
    exact e.fields.tooLarge
  by_cases large : retryBudget a.b < retryCount a.b
  · rw [inst237,if_pos (flag.mpr large)] at path
    rw [if_pos large]
    have target : u3.rip+6+291 = a.b.entry+534 := by rw [p3];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+534) = true :=
      (e.executable _ (g.site (d := 534) (by rw [size os];decide))).2
    erw [target,Cpu.setRipChecked,if_pos canon] at path
    exact ⟨_,path,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.placed,c.dst⟩,count⟩
  · rw [inst237,if_neg (mt flag.mp large)] at path
    rw [if_neg large]
    have target : u3.rip+6 = a.b.entry+243 := by rw [p3];simp only [BitVec.add_assoc];rfl
    erw [target] at path
    exact ⟨_,path,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.space,h.connection,h.cursor,h.output,h.live,h.direction,h.ambient⟩,c.placed,c.dst⟩,count⟩

end Quic.PacketBuild.X86_64
