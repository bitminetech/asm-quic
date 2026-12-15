import Proofs.QuicV3X86_64Compare

namespace Quic.V3.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)
open Quic.Lookup.X86_64 (header)

set_option linter.unusedSimpArgs false
variable {vs : List Address} {i k j : Nat}

theorem link (h : Live c s vs) : s.mem.readSize .q s.regs.rsp = c.d.a.ret := by
  rw [h.sp,c.sp,h.kept.read64,c.link]
  intro i hi
  have stack : os.profile.stack = 8 := by cases os <;> rfl
  have ok : (c.d.a.stack os.profile).Valid := Nat.le_of_lt c.d.stack
  exact c.d.disjoint _ (by simp) _ (member (r := c.d.a.stack os.profile) (i := i) ok
    (by change i < os.profile.stack;omega))

theorem success (h : Live c s vs) (pc : s.rip = atByte c.d.a.entry 96) :
    ∃ t, Route c s [ev c.d.a 96,load c.d.a 98 c.d.a.sp 8] t ∧
      ReturnedWith (model os) c t 0 ∧ Published c.d.a (t.mem.readSize .q) vs := by
  let q := Vget.X86_64.cleared s
  let t := {q with regs := {q.regs with rsp := s.regs.rsp+8},rip := c.d.a.ret}
  have one : Route c s [ev c.d.a 96] q := by
    refine quiet (i := 29) (op := ⟨.bin .xor .d (.reg .rax) (.reg .rax),2⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    exact Vget.X86_64.clearRax _ h.running
  have pq : q.rip = atByte c.d.a.entry 98 := by
    change s.rip+2 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  have two : Route c q [load c.d.a 98 c.d.a.sp 8] t := by
    refine tick (i := 30) (op := ⟨.ret,1⟩) (by decide) pq h.running h.kept rfl ?_ ?_ ?_
      (fun _ _ bad => by cases bad)
    · change (q.rip,some (s.regs.rsp,8),none) = _
      rw [pq,h.sp,c.sp];rfl
    · have target : q.mem.readSize .q q.regs.rsp = c.d.a.ret := link (s := s) h
      have ret := Vget.X86_64.ret q h.running (by rw [target];exact c.canonicalReturn)
      rw [target] at ret
      exact ret
    · intro x n eq
      change some (c.d.a.sp,8) = some (x,n) at eq
      cases eq
      exact .inl ⟨rfl,.inr (.inr ⟨by cases os <;> rfl,rfl⟩)⟩
  refine ⟨t,one.append two,⟨⟨h.running,rfl,congrArg (· + 8) h.sp,h.amb,?_⟩,h.kept,rfl,rfl⟩,h.written⟩
  intro r hr
  refine Eq.trans ?_ (h.saved r hr)
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

theorem reject (h : Live c s vs) (pc : s.rip = atByte c.d.a.entry 99) :
    ∃ t, Route c s [ev c.d.a 99,load c.d.a 104 c.d.a.sp 8] t ∧
      ReturnedWith (model os) c t 2 ∧ Published c.d.a (t.mem.readSize .q) vs := by
  let q := {s with regs := {s.regs with rax := 2},rip := s.rip+5}
  let t := {q with regs := {q.regs with rsp := s.regs.rsp+8},rip := c.d.a.ret}
  have one : Route c s [ev c.d.a 99] q := by
    refine quiet (i := 31) (op := ⟨.mov .d (.reg .rax) (.imm 2),5⟩)
      (by decide) pc h.running h.kept rfl rfl ?_
    simp [X86.step,Cpu.stopped,Op.lockIllegal,h.running,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Regs.get,Regs.set,Value.writeView,
      Value.trunc,Size.mask,q]
  have pq : q.rip = atByte c.d.a.entry 104 := by
    change s.rip+5 = _;rw [pc,atByte,BitVec.add_assoc];rfl
  have two : Route c q [load c.d.a 104 c.d.a.sp 8] t := by
    refine tick (i := 32) (op := ⟨.ret,1⟩) (by decide) pq h.running h.kept rfl ?_ ?_ ?_
      (fun _ _ bad => by cases bad)
    · change (q.rip,some (s.regs.rsp,8),none) = _
      rw [pq,h.sp,c.sp];rfl
    · have target : q.mem.readSize .q q.regs.rsp = c.d.a.ret := link (s := s) h
      have ret := Vget.X86_64.ret q h.running (by rw [target];exact c.canonicalReturn)
      rw [target] at ret
      exact ret
    · intro x n eq
      change some (c.d.a.sp,8) = some (x,n) at eq
      cases eq
      exact .inl ⟨rfl,.inr (.inr ⟨by cases os <;> rfl,rfl⟩)⟩
  refine ⟨t,one.append two,⟨⟨h.running,rfl,congrArg (· + 8) h.sp,h.amb,?_⟩,h.kept,rfl,rfl⟩,h.written⟩
  intro r hr
  refine Eq.trans ?_ (h.saved r hr)
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end Quic.V3.X86_64
