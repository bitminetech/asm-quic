import Proofs.QuicOnCloseARM64Mark

namespace Quic.OnClose.ARM64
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
open Quic.Lookup.ARM64 (reg)
set_option linter.unusedSimpArgs false
variable (c)

def changed (t : State) := if c.d.d.v.answer = 0 then t.mem else
  t.mem.write64 c.d.flagAddr (mark (c.d.flags c.d.d.v.answer))

theorem byteWritten (m : Memory) (a v : Address) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (atByte a i) = (v >>> (8*i)).setWidth 8 := by
  have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [atByte,Memory.write64,Memory.write8,Memory.read8,BitVec.extractLsb'] <;> rfl

theorem frameDelta (e : s.mem = changed c t) : MemoryFrame c.d.updateAt t.mem s.mem := by
  rw [e,changed]
  split
  · exact MemoryFrame.refl _ _
  · next yes =>
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨yes,member (r := c.d.changed) (flagsFit c.d yes).1.1 hi⟩)

theorem savedAgain (e : s.mem = changed c t) {i : Nat} (hi : i+8 ≤ 48) :
    s.mem.read64 (atByte c.d.base i) = t.mem.read64 (atByte c.d.base i) := by
  apply (frameDelta c e).read64
  rintro j hj ⟨yes,hit⟩
  apply c.loans.data.2 _ _ ((flagsFit c.d yes).1.sub hit)
  have sz : ownSize os.profile = 48 := by cases os <;> rfl
  have mem := c.loans.localRead (i := i+j) (n := 1) (by omega)
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact ⟨mem.1,mem.2⟩

open Quic.StreamDropRx.ARM64 (spAligned_of_mod)
def localValue (s : State) := set s 9 1
def reasoned (s : State) :=
  ((localValue s).setMem (s.mem.write64 (c.d.base+16) 1)).advancePC

def reasonTrace : List Obs := [(c.d.entry+72,none,none),(c.d.entry+76,none,some (c.d.base+16,8))]
theorem reasonRun (f : Kept c s) (pc : s.pc = c.d.entry+72) (live : s.status = .Running)
    (sp : s.sp = c.d.base) :
    Route c s (reasonTrace c) (reasoned c s) ∧ Kept c (reasoned c s) := by
  have p : (localValue s).pc = c.d.entry+76 := by
    change s.pc+4 = _;rw [pc,BitVec.add_assoc];rfl
  have a : Route c s [(c.d.entry+72,none,none)] (localValue s) :=
    quiet (i := 18) (op := .moveWide .W64 .MOVZ (.gpr 9) 1 0)
      (by decide) pc live f (by decide +kernel) rfl rfl
  refine ⟨.cons a (tick (i := 19) (op := .str .X64 (.gpr 9) (.Offset .sp 16))
    (by decide) p live f (by decide +kernel) ?_ ?_ (fun _ _ h => by cases h) ?_),?_⟩
  · change ((localValue s).pc,none,some (s.sp+16,8)) = (_ : Obs)
    rw [p,sp]
  · have align : (localValue s).spAligned = true := spAligned_of_mod s (sp.symm ▸ stackAligned c)
    have ok := (f.writeable (c.d.base+16) 8).trans (c.write _ (by simp) _ _
      (stackFit c (i := 16) (n := 8) (by decide)))
    change (if !(localValue s).spAligned then _ else _) = _
    rw [align]
    change (if !(s.mem.canWrite (s.sp+16) 8) then _ else
      ((localValue s).setMem (s.mem.write64 (s.sp+16) 1)).advancePC) = _
    rw [sp,ok];rfl
  · intro a w h;cases h
    exact .inl (stackFit c (i := 16) (n := 8) (by decide))
  · exact f.trans (MemoryFrame.word _ _ _ (fun j hj => .inl (allowed c (i := 16) (by decide) j hj)))

theorem eventRead (h : Back c t es) (e : s.mem = changed c t) :
    (reasoned c s).mem.read64 (c.d.base+32) = c.d.event := by
  let r := fun x => ∃ j : Nat, j < 8 ∧ x = atByte (c.d.base+16) j
  have g : MemoryFrame r s.mem (reasoned c s).mem :=
    MemoryFrame.word _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
  refine (g.read64 _ ?_).trans ((savedAgain c e (i := 32) (by decide)).trans (reloaded c h).2.2.2)
  rintro a ha ⟨b,hb,eq⟩
  unfold atByte at eq
  have same : 32#64 + BitVec.ofNat 64 a = 16#64 + BitVec.ofNat 64 b := by bv_omega
  have x := congrArg BitVec.toNat same
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at x
  omega

end Quic.OnClose.ARM64
