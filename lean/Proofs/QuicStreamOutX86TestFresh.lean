import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutX86Prefix
import Proofs.QuicStreamOutX86WantFin

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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
variable {ring : Load os.profile}

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


variable {tag : Address} {ans : StreamFrame.Result}

variable {f : Bool} {n : Nat}

def testNewFinLog (b : Buffers) : List Event :=
  [⟨b.entry+1141,3,[]⟩,
   ⟨b.entry+1144,2,[]⟩]

theorem testNewFinScope (e : Loaded l a) : Scoped os.profile a.b (testNewFinLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1141)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1144)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem testNewFin (e : Loaded l a) (credit : CreditAt a s q 1141 n)
    (flag : s.regs.rsi = (finWord f)) :
    ∃ t, Path engine os.profile a.b (testNewFinLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q (if f = true then 1155 else 1146) n ∧ t.regs.rsi = (finWord f) := by
  have h := credit.active
  have check : s.regs.rsi ≠ 0 ↔ f = true := by rw [flag];cases f <;> decide
  have p0 : s.rip = a.b.entry+1141 := h.pc
  let u := inst1141 s
  have r0 := at_inst1141 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u at r0
  rw [p0] at r0
  have p1 : u.rip = a.b.entry+1144 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1144 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,2,[]⟩] u (inst1144 u) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (testNewFinLog a.b) s (inst1144 u) := r0.append r1
  have branch : Cc.ne.eval u.flags = decide (f = true) := by
    change Cc.ne.eval (Flags.logic .q s.regs.rsi s.undefBit.1 s.flags) = _
    rw [logicNonzero];exact decide_eq_decide.mpr check
  rw [inst1144,branch] at path
  by_cases yes : f = true
  · have target : u.rip+2+9 = a.b.entry+1155 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1155) = true :=
      (e.executable _ (e.geometry.site (d := 1155) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos yes,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,credit.sent,credit.last,credit.bytesLeft⟩,flag⟩
  · have target : u.rip+2 = a.b.entry+1146 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg yes,target] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,credit.sent,credit.last,credit.bytesLeft⟩,flag⟩

def testNewCountLog (b : Buffers) : List Event :=
  [⟨b.entry+1146,3,[]⟩,
   ⟨b.entry+1149,6,[]⟩]

theorem testNewCountScope (e : Loaded l a) : Scoped os.profile a.b (testNewCountLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 1146)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 1149)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem testNewCount (e : Loaded l a) (credit : CreditAt a s q 1146 n)
    (flag : s.regs.rsi = (finWord f)) :
    ∃ t, Path engine os.profile a.b (testNewCountLog a.b) s t ∧ t.mem = s.mem ∧
      CreditAt a t q (if n = 0 then 1339 else 1155) n ∧ t.regs.rsi = (finWord f) := by
  have h := credit.active
  have check : s.regs.rdx = 0 ↔ n = 0 := by
    rw [← BitVec.toNat_inj,credit.bytesLeft];rfl
  have p0 : s.rip = a.b.entry+1146 := h.pc
  let u := inst1146 s
  have r0 := at_inst1146 (s := s) e h.frame h.live p0
  change Path engine os.profile a.b [⟨s.rip,3,[]⟩] s u at r0
  rw [p0] at r0
  have p1 : u.rip = a.b.entry+1149 := by
    change s.rip+3 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst1149 (s := u) e h.frame h.live p1
  change Path engine os.profile a.b [⟨u.rip,6,[]⟩] u (inst1149 u) at r1
  rw [p1] at r1
  have path : Path engine os.profile a.b (testNewCountLog a.b) s (inst1149 u) := r0.append r1
  have branch : Cc.e.eval u.flags = decide (n = 0) := by
    change Cc.e.eval (Flags.logic .q s.regs.rdx s.undefBit.1 s.flags) = _
    rw [logicZero];exact decide_eq_decide.mpr check
  rw [inst1149,branch] at path
  by_cases yes : n = 0
  · have target : u.rip+6+184 = a.b.entry+1339 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    have canon : canonical (a.b.entry+1339) = true :=
      (e.executable _ (e.geometry.site (d := 1339) (by rw [size os];decide))).2
    simp only [decide_eq_true_eq,if_pos yes,target,Cpu.setRipChecked,canon] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,credit.sent,credit.last,credit.bytesLeft⟩,flag⟩
  · have target : u.rip+6 = a.b.entry+1155 := by rw [p1,BitVec.add_assoc];rfl
    simp only [decide_eq_true_eq,if_neg yes,target] at path ⊢
    exact ⟨_,path,rfl,⟨⟨h.frame,rfl,h.sp,h.arena,h.packet,h.stream,h.connection,h.cursor,h.limit,h.live,h.direction,h.ambient⟩,credit.sent,credit.last,credit.bytesLeft⟩,flag⟩

end Quic.StreamOut.X86_64
