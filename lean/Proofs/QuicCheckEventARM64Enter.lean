import Proofs.QuicSlotARM64Integration
import Proofs.QuicCheckEventARM64Bits

namespace Quic.CheckEvent.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (header reg)


set_option linter.unusedSimpArgs false

open Quic.StreamDropRx.ARM64 (spAligned_of_mod)
variable (c)

theorem alignedSP : c.d.a.sp.toNat % 16 = 0 := by
  have h := c.d.aligned.2.2.2
  cases os <;> exact h

theorem frameWord {i : Nat} (hi : i+8 ≤ 16) (j : Nat) (hj : j < 8) :
    writable c.d.a (atByte (atByte (c.d.a.sp-16) i) j) := by
  right
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact member (r := c.d.a.frame) (frameValid c.d) (i := i+j) (by change i+j < 16;omega)

def base (c : Call os) := c.d.a.sp-16
def saved := (c.s.mem.write64 (base c) (reg c.s 29)).write64 (base c+8) c.d.a.ret
def start := ((c.s.setMem (saved c)).writeReg64 .sp (base c)).advancePC
def stack := set (start c) 29 (base c)

theorem stacked : Kept c (start c) := by
  have first : ∀ j < 8, writable c.d.a (base c + BitVec.ofNat 64 j) := by
    simpa [base,atByte] using frameWord c (i := 0) (by decide)
  exact (MemoryFrame.word _ _ _ first).trans (MemoryFrame.word _ _ _ (frameWord c (i := 8) (by decide)))

theorem push : Route c c.s [save c.d.a 0 (base c) 16] (start c) := by
  have pc : c.s.pc = address c.d.a.entry 0 := by simp [c.pc,address]
  have align : c.s.spAligned = true := spAligned_of_mod _ (by rw [c.sp];exact alignedSP c)
  have adj : c.s.sp + (-16#64) = base c := by rw [c.sp];unfold base;bv_omega
  have lo : c.s.mem.canWrite (base c) 8 = true :=
    c.write _ _ (.inr ⟨0,by decide,by decide,by simp [base,atByte]⟩)
  have hi : c.s.mem.canWrite (base c+8) 8 = true :=
    c.write _ _ (.inr ⟨8,by decide,by decide,rfl⟩)
  refine tick (i := 0) (op := .stp .W64 (.gpr 29) .lr (.PreIndex .sp (-16)))
    (by decide) pc c.live (MemoryFrame.refl _ _) rfl ?_ ?_
    (fun _ _ h => by cases h) ?_
  · change (c.s.pc,none,some (c.s.sp + (-16#64),16)) = (_ : Obs)
    rw [adj,c.pc];simp [save,atByte]
  · change (if !c.s.spAligned then _ else _) = _
    rw [align]
    change (if !(c.s.mem.canWrite (c.s.sp + (-16#64)) 8 && c.s.mem.canWrite (c.s.sp + (-16#64) + 8) 8) then _ else _) = _
    rw [adj,lo,hi]
    change (((c.s.setMem ((c.s.mem.write64 (c.s.sp + -16#64) (reg c.s 29)).write64
      (c.s.sp + -16#64 + 8) (reg c.s 30))).writeReg64 .sp (c.s.sp + -16#64)).advancePC) = _
    rw [adj,c.link];rfl
  · intro a w h
    cases h;exact .inr ⟨0,by decide,by decide,by simp [atByte,base]⟩

theorem enter (c : Call os) :
    ∃ s, Route c c.s (blocks c.d.a).start s ∧ At c (.test .room) s := by
  have pc : (start c).pc = address c.d.a.entry 1 := by
    change c.s.pc + 4 = _
    rw [c.pc];rfl
  have next : Route c (start c) [ev c.d.a 4] (stack c) := by
    refine quiet (i := 1) (op := .addSubImm .W64 .ADD (.gpr 29) .sp 0 false) (by decide) pc c.live
      (stacked c) rfl rfl ?_
    change set (start c) 29 (AddWithCarry64 (base c) ((0 : BitVec 12).zeroExtend 64) false).1 = _
    rw [addCarry]
    rw [show ((0 : BitVec 12).zeroExtend 64) = 0#64 by rfl,BitVec.add_zero];rfl
  refine ⟨stack c,(push c).append next,⟨stacked c,c.live,rfl,rfl,?_,?_,?_,c.event,c.room,c.output⟩,?_,True.intro⟩
  · intro i lo hi
    have ne : i ≠ 29#5 := by intro e;subst i;contradiction
    simp [stack,start,set,State.advancePC,State.writeReg64,State.setMem,RegFile.read,RegFile.write,ne,ne.symm]
  · let m := c.s.mem.write64 (base c) (reg c.s 29)
    have f := MemoryFrame.word (allowed := fun x => ∃ j < 8, x = atByte (base c+8) j)
      m (base c+8) c.d.a.ret (fun j hj => ⟨j,hj,rfl⟩)
    refine Eq.trans (f.read64 (base c) ?_) (Slot.ARM64.word_roundtrip _ _ _)
    rintro i hi ⟨j,hj,eq⟩
    unfold atByte at eq
    have same : BitVec.ofNat 64 i = 8#64 + BitVec.ofNat 64 j := by bv_omega
    have := congrArg BitVec.toNat same
    simp [BitVec.toNat_add,BitVec.toNat_ofNat] at this
    omega
  · change (saved c).read64 (c.d.a.sp-8) = _
    rw [show c.d.a.sp-8 = base c+8 by unfold base;bv_omega]
    exact Slot.ARM64.word_roundtrip _ _ _
  · change (start c).pc + 4 = atByte c.d.a.entry 8
    rw [pc];simp [address,atByte,BitVec.add_assoc]

end Quic.CheckEvent.ARM64
