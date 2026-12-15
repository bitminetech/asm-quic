import Proofs.QuicOnCloseX86_64Mark

namespace Quic.OnClose.X86_64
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

set_option linter.unusedSimpArgs false
variable (c)

def changed (t : Cpu) := if c.d.d.v.answer = 0 then t.mem else
  t.mem.writeSize .q c.d.flagAddr (mark (c.d.flags c.d.d.v.answer))

theorem byteWritten (m : Mem) (a v : Address) (i : Nat) (hi : i < 8) :
    (m.writeSize .q a v).read (atByte a i) = (v >>> (8*i)).setWidth 8 := by
  have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [atByte,Mem.writeSize,Mem.writeN,Mem.write,Mem.read,BitVec.add_assoc,← BitVec.shiftRight_add]

theorem frameDelta (e : s.mem = changed c t) : MemoryFrame c.d.updateAt t.mem s.mem := by
  rw [e,changed]
  split
  · exact MemoryFrame.refl _ _
  · next yes =>
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨yes,member (r := c.d.changed) (flagsFit c.d yes).1.1 hi⟩)

theorem savedAgain (e : s.mem = changed c t) {i : Nat} (hi : i+8 ≤ 32) :
    s.mem.readSize .q (atByte c.d.base i) = t.mem.readSize .q (atByte c.d.base i) := by
  apply (frameDelta c e).read64
  rintro j hj ⟨yes,hit⟩
  apply c.loans.data.2 _ _ ((flagsFit c.d yes).1.sub hit)
  have sz : ownSize os.profile = 32 := by cases os <;> rfl
  have mem := c.loans.localRead (i := i+j) (n := 1) (by omega)
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact ⟨mem.1,mem.2⟩

def reasoned (s : Cpu) : Cpu :=
  {s with mem := s.mem.writeSize .q c.d.base 1,rip := c.d.entry+64}
def reasonTrace : List Obs := [(c.d.entry+56,none,some (c.d.base,8))]
theorem reasonRun (f : Kept c s) (pc : s.rip = c.d.entry+56) (live : s.ms = none)
    (sp : s.regs.rsp = c.d.base) :
    Route c s (reasonTrace c) (reasoned c s) ∧ Kept c (reasoned c s) := by
  refine ⟨tick (i := 15) (op := ⟨.mov .q (.mem {base := some .rsp}) (.imm 1),8⟩)
    (by decide) pc live f rfl ?_ ?_ (fun _ _ h => by cases h) ?_,?_⟩
  · simp [observe,Ea.addr,Ea.offset,Regs.get,pc,sp]
  · simp [reasoned,step,Cpu.stopped,live,Op.lockIllegal,wellFormed2,Operand.isMem,
      Cpu.readOperand,Cpu.writeOperand,Cpu.setRip,Value.trunc,Size.mask,Ea.addr,Ea.offset,
      Cpu.writeMem,Regs.get,BitVec.add_assoc,pc,sp]
  · intro a w h;cases h
    left
    simpa [atByte] using c.loans.localFit (i := 0) (n := 8) (by cases os <;> decide)
  · refine f.trans (MemoryFrame.word _ c.d.base 1 ?_)
    intro j hj
    left
    simpa [atByte] using c.loans.localByte (i := 0) (j := j)
      (by cases os <;> change 0+j < 24 <;> omega)

theorem eventRead (h : Back c t es) (e : s.mem = changed c t) :
    (reasoned c s).mem.readSize .q (c.d.base+8) = c.d.event := by
  let r := fun x => ∃ j : Nat, j < 8 ∧ x = atByte c.d.base j
  have g : MemoryFrame r s.mem (reasoned c s).mem :=
    MemoryFrame.word _ _ _ (fun j hj => ⟨j,hj,rfl⟩)
  refine (g.read64 _ ?_).trans ((savedAgain c e (i := 8) (by decide)).trans (reloaded c h).2.2)
  rintro a ha ⟨b,hb,eq⟩
  unfold atByte at eq
  have same : 8#64 + BitVec.ofNat 64 a = BitVec.ofNat 64 b := by bv_omega
  have x := congrArg BitVec.toNat same
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at x
  omega

end Quic.OnClose.X86_64
