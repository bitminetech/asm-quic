import Proofs.QuicCertExtsARM64TakeThree

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



variable {d : Target} {i start : Nat} {critical : Bool}
variable {x y z : UInt8}

structure ForPolicy (a : Invocation os) (s : State) (pc : Nat) (d : Target) (i : Nat) : Prop where
  ready : Ready a s pc i (d.count+1)
  limit : reg s 22 = BitVec.ofNat 64 d.stop

def preparePolicyLog (b : Buffers) (os : OS) : List Event :=
  [⟨b.entry + 660,4,[(.write,b.slot os.profile 64,1)]⟩,
   ⟨b.entry + 664,4,[(.write,b.slot os.profile 65,1)]⟩,
   ⟨b.entry + 668,4,[(.write,b.slot os.profile 66,1)]⟩,
   ⟨b.entry + 672,4,[(.write,b.slot os.profile 72,8)]⟩]

theorem preparePolicyScope (e : Loaded load a) :
    Scoped os.profile a.b (preparePolicyLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 660) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 64,1) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 664) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 65,1) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 668) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 66,1) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  refine Scoped.cons (g.observed (d := 672) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.slot os.profile 72,8) from .inr (g.slotInside (by decide) (by decide)).1))) ?_
  exact Scoped.empty

theorem preparePolicy (e : Loaded load a) (c : Triple a s d i x y z) :
    ∃ t, Runs a (preparePolicyLog a.b os) s t ∧
      bytes t.mem = policyBuffer os.profile a.b (bytes s.mem) x y z ∧
      ForPolicy a t 676 d i := by
  have h := c.ready.active
  have b := c.ready
  have g := e.geometry
  have delta : LocalChange os.profile a.b (bytes s.mem) (policyBuffer os.profile a.b (bytes s.mem) x y z) := by
    intro j ne
    have := (policyBuffer_ok g _ x y z).1 j ne
    unfold workStart;omega
  have p := h.atPC
  have cell0 := (g.slotInside (off := 64) (n := 1) (by decide) (by decide)).1
  have ptr0 : s.sp+64 = a.b.slot os.profile 64 := by
    change s.sp+64 = _
    rw [h.stack];exact slotAt a.b os 64
  have val0 : reg s 10 = x.toBitVec.setWidth 64 := c.first
  let u166 := op390103ea s
  have r165 := site165 e p (aligned_sp e (s := s) h.stack)
    (by rw [ptr0];exact Framed.write e p.frame _ _ (.inr cell0))
  obtain ⟨f0,m0⟩ := saveByte e (t := u166) (x := x) cell0 p.frame
    (by unfold u166 op390103ea;rw [ptr0,val0];simp)
  have p166 : At a u166 664 := by
    refine ⟨?_,p.live,f0⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have cell1 := (g.slotInside (off := 65) (n := 1) (by decide) (by decide)).1
  have ptr1 : u166.sp+65 = a.b.slot os.profile 65 := by
    change s.sp+65 = _
    rw [h.stack];exact slotAt a.b os 65
  have val1 : reg u166 11 = y.toBitVec.setWidth 64 := c.second
  let u167 := op390107eb u166
  have r166 := site166 e p166 (aligned_sp e (s := u166) h.stack)
    (by rw [ptr1];exact Framed.write e p166.frame _ _ (.inr cell1))
  obtain ⟨f1,m1⟩ := saveByte e (t := u167) (x := y) cell1 p166.frame
    (by unfold u167 op390107eb;rw [ptr1,val1];simp)
  have p167 : At a u167 668 := by
    refine ⟨?_,p.live,f1⟩
    change u166.pc + 4 = _
    rw [p166.pc,BitVec.add_assoc];rfl
  have cell2 := (g.slotInside (off := 66) (n := 1) (by decide) (by decide)).1
  have ptr2 : u167.sp+66 = a.b.slot os.profile 66 := by
    change s.sp+66 = _
    rw [h.stack];exact slotAt a.b os 66
  have val2 : reg u167 12 = z.toBitVec.setWidth 64 := c.third
  let u168 := op39010bec u167
  have r167 := site167 e p167 (aligned_sp e (s := u167) h.stack)
    (by rw [ptr2];exact Framed.write e p167.frame _ _ (.inr cell2))
  obtain ⟨f2,m2⟩ := saveByte e (t := u168) (x := z) cell2 p167.frame
    (by unfold u168 op39010bec;rw [ptr2,val2];simp)
  have p168 : At a u168 672 := by
    refine ⟨?_,p.live,f2⟩
    change u167.pc + 4 = _
    rw [p167.pc,BitVec.add_assoc];rfl
  have cell3 := (g.slotInside (off := 72) (n := 8) (by decide) (by decide)).1
  have ptr3 : u168.sp+72 = a.b.slot os.profile 72 := by
    change s.sp+72 = _
    rw [h.stack];exact slotAt a.b os 72
  have val3 : reg u168 26 = 3#64 := c.widthWord
  let u169 := opf90027fa u168
  have r168 := site168 e p168 (aligned_sp e (s := u168) h.stack)
    (by rw [ptr3];exact Framed.write e p168.frame _ _ (.inr cell3))
  obtain ⟨f3,m3⟩ := store_at e p168.frame (t := u169) (w := 3) (.inr cell3)
    (by unfold u169 opf90027fa;rw [ptr3,val3];rfl)
  have p169 : At a u169 676 := by
    refine ⟨?_,p.live,f3⟩
    change u168.pc + 4 = _
    rw [p168.pc,BitVec.add_assoc];rfl
  have path := r165.append (r166.append (r167.append (r168)))
  simp only [observe,ptr0,ptr1,ptr2,ptr3,List.cons_append,List.nil_append] at path
  have eq : bytes u169.mem = policyBuffer os.profile a.b (bytes s.mem) x y z := by
    rw [m3,m2,m1,m0];rfl
  rw [←eq] at delta
  have bank := bank_update e h.bank delta
  have live : Live a u169 676 := ⟨p169,h.stack,bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  exact ⟨u169,path,eq,⟨live,b.base,b.pos,b.stop,b.table⟩,c.limit⟩

end Quic.CertExts.ARM64
