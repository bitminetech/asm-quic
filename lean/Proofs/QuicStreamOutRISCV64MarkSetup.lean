import Proofs.QuicStreamOutMark
import Expected.QuicStreamOutRISCV64MarkCall
import Proofs.QuicStreamOutRISCV64MarkSites

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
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

def markSetupLog (b : Buffers) : Control → List Event
  | .reset => [⟨address b.entry 282,fetchWidth (address b.entry 282) 282,[]⟩]
  | .stop => [⟨address b.entry 448,fetchWidth (address b.entry 448) 448,[]⟩]
  | .credit => [⟨address b.entry 614,fetchWidth (address b.entry 614) 614,[]⟩]

theorem setupMark (e : Loaded l a) (c : Control) (h : Active l a s (afterRecord c) n)
    (bank : Installed .linuxRV a.b m (bytes a s) (controlSlots a)) :
    ∃ t, Path engine .linuxRV a.b (markSetupLog a.b c) s t ∧
      BeforeMark l a m n c t ∧ Scoped .linuxRV a.b (markSetupLog a.b c) := by
  cases c
  · have atPC : At (a := a) l s 282 := h.atSite
    obtain ⟨mv,pc⟩ := one_addi e atPC (src := 21) (dst := 10) (by decide +kernel)
      (inst282 s (e.controls _ atPC.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h.packet 40 rfl
    let u := regStep l.actualEntry 282 s 10 (a.b.packet+40)
    change At (a := a) l u 286 at pc
    have arg : HasWord u 10 (a.b.packet+40) := word_set (validReg _ (by decide)) _
    have pre := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 282,fetchWidth (address l.actualEntry 282) 282,[]⟩] s u at pre
    rw [← e.located.entry] at pre
    refine ⟨u,pre,⟨h.regNext pc (by decide),bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 282)
      (by change 282 + _ ≤ 1040;unfold fetchWidth;split <;> decide)
      (by unfold fetchWidth;split <;> decide) noAccess) .empty
  · have atPC : At (a := a) l s 448 := h.atSite
    obtain ⟨mv,pc⟩ := one_addi e atPC (src := 21) (dst := 10) (by decide +kernel)
      (inst448 s (e.controls _ atPC.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h.packet 40 rfl
    let u := regStep l.actualEntry 448 s 10 (a.b.packet+40)
    change At (a := a) l u 452 at pc
    have arg : HasWord u 10 (a.b.packet+40) := word_set (validReg _ (by decide)) _
    have pre := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 448,fetchWidth (address l.actualEntry 448) 448,[]⟩] s u at pre
    rw [← e.located.entry] at pre
    refine ⟨u,pre,⟨h.regNext pc (by decide),bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 448)
      (by change 448 + _ ≤ 1040;unfold fetchWidth;split <;> decide)
      (by unfold fetchWidth;split <;> decide) noAccess) .empty
  · have atPC : At (a := a) l s 614 := h.atSite
    obtain ⟨mv,pc⟩ := one_addi e atPC (src := 21) (dst := 10) (by decide +kernel)
      (inst614 s (e.controls _ atPC.frame).2.2) (.inr (validReg _ (by decide))) (validReg _ (by decide))
      (by simp [duringCall,xreg,volatileReg,ScratchRegister]) _ h.packet 40 rfl
    let u := regStep l.actualEntry 614 s 10 (a.b.packet+40)
    change At (a := a) l u 618 at pc
    have arg : HasWord u 10 (a.b.packet+40) := word_set (validReg _ (by decide)) _
    have pre := mv.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 614,fetchWidth (address l.actualEntry 614) 614,[]⟩] s u at pre
    rw [← e.located.entry] at pre
    refine ⟨u,pre,⟨h.regNext pc (by decide),bank,arg⟩,?_⟩
    exact Scoped.cons (e.geometry.observed (d := 614)
      (by change 614 + _ ≤ 1040;unfold fetchWidth;split <;> decide)
      (by unfold fetchWidth;split <;> decide) noAccess) .empty

end Quic.StreamOut.RISCV64
