import Proofs.QuicCertExtsX86TakeThree

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

structure ForPolicy (a : Invocation os) (s : Cpu) (pc : Nat) (d : Target) (i : Nat) : Prop where
  ready : Ready a s pc i (d.count+1)
  limit : s.regs.r13 = BitVec.ofNat 64 d.stop

theorem lowByte (b : UInt8) :
    Value.trunc .b (b.toBitVec.setWidth 64) = b.toBitVec.setWidth 64 := by
  exact (show ∀ v : BitVec 8, Value.trunc .b (v.setWidth 64) = v.setWidth 64 by decide +kernel) _

def preparePolicyLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 784,4,[(.write,b.slot os.profile 64,1)]⟩,
   ⟨b.entry + 788,4,[(.write,b.slot os.profile 65,1)]⟩,
   ⟨b.entry + 792,4,[(.write,b.slot os.profile 66,1)]⟩,
   ⟨b.entry + 796,5,[(.write,b.slot os.profile 72,8)]⟩]

theorem preparePolicyScope (e : Loaded load a) :
    Scoped os.profile a.b (preparePolicyLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 784) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 64,1) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 788) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 65,1) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 792) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 66,1) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 796) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 72,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  exact Scoped.empty

theorem preparePolicy (e : Loaded load a) (c : Triple a s d i x y z) :
    ∃ t, Runs a (preparePolicyLog a.b os) s t ∧
      bytes t.mem = policyBuffer os.profile a.b (bytes s.mem) x y z ∧
      ForPolicy a t 801 d i := by
  have h := c.ready.active
  have b := c.ready
  have g := e.geometry
  have delta : LocalChange os.profile a.b (bytes s.mem) (policyBuffer os.profile a.b (bytes s.mem) x y z) := by
    intro j ne
    have := (policyBuffer_ok g _ x y z).1 j ne
    unfold workStart;omega
  have p := h.atPC
  have cell0 := (g.slotInside (off := 64) (n := 1) (by decide) (by decide)).1
  have ptr0 : s.regs.rsp+96 = a.b.slot os.profile 64 := by
    change s.regs.rsp+96 = _
    rw [h.stack];exact slotAt a.b os 64
  have val0 : s.regs.rax = x.toBitVec.setWidth 64 := c.first
  let u188 := op88442460 s
  have r187 := site187 e p
  obtain ⟨f0,m0⟩ := saveByte e (t := u188) (x := x) cell0 p.frame
    (by unfold u188 op88442460;rw [ptr0,val0,lowByte])
  have p188 : At a u188 788 := by
    refine ⟨?_,p.live,f0⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have cell1 := (g.slotInside (off := 65) (n := 1) (by decide) (by decide)).1
  have ptr1 : u188.regs.rsp+97 = a.b.slot os.profile 65 := by
    change s.regs.rsp+97 = _
    rw [h.stack];exact slotAt a.b os 65
  have val1 : u188.regs.rcx = y.toBitVec.setWidth 64 := c.second
  let u189 := op884c2461 u188
  have r188 := site188 e p188
  obtain ⟨f1,m1⟩ := saveByte e (t := u189) (x := y) cell1 p188.frame
    (by unfold u189 op884c2461;rw [ptr1,val1,lowByte])
  have p189 : At a u189 792 := by
    refine ⟨?_,p.live,f1⟩
    change u188.rip + 4 = _
    rw [p188.pc,BitVec.add_assoc];rfl
  have cell2 := (g.slotInside (off := 66) (n := 1) (by decide) (by decide)).1
  have ptr2 : u189.regs.rsp+98 = a.b.slot os.profile 66 := by
    change s.regs.rsp+98 = _
    rw [h.stack];exact slotAt a.b os 66
  have val2 : u189.regs.rdx = z.toBitVec.setWidth 64 := c.third
  let u190 := op88542462 u189
  have r189 := site189 e p189
  obtain ⟨f2,m2⟩ := saveByte e (t := u190) (x := z) cell2 p189.frame
    (by unfold u190 op88542462;rw [ptr2,val2,lowByte])
  have p190 : At a u190 796 := by
    refine ⟨?_,p.live,f2⟩
    change u189.rip + 4 = _
    rw [p189.pc,BitVec.add_assoc];rfl
  have cell3 := (g.slotInside (off := 72) (n := 8) (by decide) (by decide)).1
  have ptr3 : u190.regs.rsp+104 = a.b.slot os.profile 72 := by
    change s.regs.rsp+104 = _
    rw [h.stack];exact slotAt a.b os 72
  have val3 : u190.regs.r11 = 3#64 := c.widthWord
  let u191 := op4c895c2468 u190
  have r190 := site190 e p190
  obtain ⟨f3,m3⟩ := store_at e p190.frame (t := u191) (w := 3) (.inr cell3)
    (by unfold u191 op4c895c2468;rw [ptr3,val3];rfl)
  have p191 : At a u191 801 := by
    refine ⟨?_,p.live,f3⟩
    change u190.rip + 5 = _
    rw [p190.pc,BitVec.add_assoc];rfl
  have path := r187.append (r188.append (r189.append (r190)))
  simp only [observe,p.pc,p188.pc,p189.pc,p190.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,
    Bool.false_eq_true,if_false,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,
    ptr0,ptr1,ptr2,ptr3,List.cons_append,List.nil_append] at path
  have eq : bytes u191.mem = policyBuffer os.profile a.b (bytes s.mem) x y z := by
    rw [m3,m2,m1,m0];rfl
  rw [←eq] at delta
  have bank := bank_update e h.bank delta
  have live : Live a u191 801 := ⟨p191,h.stack,bank,h.ambient,h.out⟩
  exact ⟨u191,path,eq,⟨live,b.base,b.pos,b.stop,b.table⟩,c.limit⟩

end Quic.CertExts.X86_64
