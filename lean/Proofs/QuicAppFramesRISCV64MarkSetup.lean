import Proofs.QuicAppFramesMark
import Expected.QuicAppFramesRISCV64MarkCall
import Proofs.QuicAppFramesRISCV64MarkSites

noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

structure BeforeMark (l : Load .linuxRV) (a : Invocation) (m : Bytes) (n : Nat)
    (c : Control) (s : RAMMachine) : Prop where
  active : Active l a s (callOffset (markCall c)) n
  bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)
  flags : HasWord s 10 (a.b.packet+40)

def beforeMarkPC : Control → Nat
  | .done => 142
  | .response => 252
  | .retire => 368
  | .data => 496
  | .streams => 624

def markSetupLog (b : Buffers) : Control → List Event
  | .done => [⟨address b.entry 142,fetchWidth (address b.entry 142) 142,[]⟩]
  | .response => [⟨address b.entry 252,fetchWidth (address b.entry 252) 252,[]⟩]
  | .retire => [⟨address b.entry 368,fetchWidth (address b.entry 368) 368,[]⟩]
  | .data => [⟨address b.entry 496,fetchWidth (address b.entry 496) 496,[]⟩]
  | .streams => [⟨address b.entry 624,fetchWidth (address b.entry 624) 624,[]⟩]

theorem setupMark (e : Loaded l a) (c : Control) (h : Active l a s (beforeMarkPC c) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (markSetupLog a.b c) s t ∧
      BeforeMark l a m n c t ∧ Scoped .linuxRV a.b (markSetupLog a.b c) := by
  cases c
  · have atPC : At (a := a) l s 142 := h.atSite
    obtain ⟨mv,pc⟩ := one_addi e atPC (src := 21) (dst := 10) (by decide +kernel)
      (inst142 s (e.controls _ atPC.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h.packet 40 rfl
    let u := regStep l.actualEntry 142 s 10 (a.b.packet+40)
    change At (a := a) l u 146 at pc
    have arg : HasWord u 10 (a.b.packet+40) := word_set (validReg _ (by decide)) _
    have pre := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 142,fetchWidth (address l.actualEntry 142) 142,[]⟩] s u at pre
    rw [← e.located.entry] at pre
    refine ⟨u,pre,⟨h.regNext pc (by decide),bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 142)
      (by change 142 + _ ≤ 774;unfold fetchWidth;split <;> decide)
      (by unfold fetchWidth;split <;> decide) noAccess) .empty
  · have atPC : At (a := a) l s 252 := h.atSite
    obtain ⟨mv,pc⟩ := one_addi e atPC (src := 21) (dst := 10) (by decide +kernel)
      (inst252 s (e.controls _ atPC.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h.packet 40 rfl
    let u := regStep l.actualEntry 252 s 10 (a.b.packet+40)
    change At (a := a) l u 256 at pc
    have arg : HasWord u 10 (a.b.packet+40) := word_set (validReg _ (by decide)) _
    have pre := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 252,fetchWidth (address l.actualEntry 252) 252,[]⟩] s u at pre
    rw [← e.located.entry] at pre
    refine ⟨u,pre,⟨h.regNext pc (by decide),bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 252)
      (by change 252 + _ ≤ 774;unfold fetchWidth;split <;> decide)
      (by unfold fetchWidth;split <;> decide) noAccess) .empty
  · have atPC : At (a := a) l s 368 := h.atSite
    obtain ⟨mv,pc⟩ := one_addi e atPC (src := 21) (dst := 10) (by decide +kernel)
      (inst368 s (e.controls _ atPC.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h.packet 40 rfl
    let u := regStep l.actualEntry 368 s 10 (a.b.packet+40)
    change At (a := a) l u 372 at pc
    have arg : HasWord u 10 (a.b.packet+40) := word_set (validReg _ (by decide)) _
    have pre := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 368,fetchWidth (address l.actualEntry 368) 368,[]⟩] s u at pre
    rw [← e.located.entry] at pre
    refine ⟨u,pre,⟨h.regNext pc (by decide),bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 368)
      (by change 368 + _ ≤ 774;unfold fetchWidth;split <;> decide)
      (by unfold fetchWidth;split <;> decide) noAccess) .empty
  · have atPC : At (a := a) l s 496 := h.atSite
    obtain ⟨mv,pc⟩ := one_addi e atPC (src := 21) (dst := 10) (by decide +kernel)
      (inst496 s (e.controls _ atPC.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h.packet 40 rfl
    let u := regStep l.actualEntry 496 s 10 (a.b.packet+40)
    change At (a := a) l u 500 at pc
    have arg : HasWord u 10 (a.b.packet+40) := word_set (validReg _ (by decide)) _
    have pre := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 496,fetchWidth (address l.actualEntry 496) 496,[]⟩] s u at pre
    rw [← e.located.entry] at pre
    refine ⟨u,pre,⟨h.regNext pc (by decide),bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 496)
      (by change 496 + _ ≤ 774;unfold fetchWidth;split <;> decide)
      (by unfold fetchWidth;split <;> decide) noAccess) .empty
  · have atPC : At (a := a) l s 624 := h.atSite
    obtain ⟨mv,pc⟩ := one_addi e atPC (src := 21) (dst := 10) (by decide +kernel)
      (inst624 s (e.controls _ atPC.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h.packet 40 rfl
    let u := regStep l.actualEntry 624 s 10 (a.b.packet+40)
    change At (a := a) l u 628 at pc
    have arg : HasWord u 10 (a.b.packet+40) := word_set (validReg _ (by decide)) _
    have pre := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 624,fetchWidth (address l.actualEntry 624) 624,[]⟩] s u at pre
    rw [← e.located.entry] at pre
    refine ⟨u,pre,⟨h.regNext pc (by decide),bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 624)
      (by change 624 + _ ≤ 774;unfold fetchWidth;split <;> decide)
      (by unfold fetchWidth;split <;> decide) noAccess) .empty

end Quic.AppFrames.RISCV64
