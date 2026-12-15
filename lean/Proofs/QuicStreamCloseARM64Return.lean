import Proofs.QuicStreamCloseARM64Mark

namespace Quic.StreamClose.ARM64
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

def conditional := if c.d.d.v.answer = 0 then [] else changesTrace c
def changed (t : State) := if c.d.d.v.answer = 0 then t.mem else
  t.mem.write64 c.d.flagAddr (mark (c.d.flags c.d.d.v.answer))

theorem byteWritten (m : Memory) (a v : Address) (i : Nat) (hi : i < 8) :
    (m.write64 a v).read8 (atByte a i) = (v >>> (8*i)).setWidth 8 := by
  have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [atByte,Memory.write64,Memory.write8,Memory.read8,BitVec.extractLsb'] <;> rfl

theorem output (e : s.mem = changed c t) : Exact c.d (fun a => some (s.mem.read8 a)) := by
  apply exactResult
  intro yes i hi
  rw [e,changed,if_neg yes]
  exact congrArg some (byteWritten _ _ _ i hi)

theorem frameDelta (e : s.mem = changed c t) : MemoryFrame c.d.updateAt t.mem s.mem := by
  rw [e,changed]
  split
  · exact MemoryFrame.refl _ _
  · next yes =>
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨yes,member (r := c.d.changed) (flagsFit c.d yes).1.1 hi⟩)

theorem savedAgain (e : s.mem = changed c t) {i : Nat} (hi : i+8 ≤ 32) :
    s.mem.read64 (atByte c.d.base i) = t.mem.read64 (atByte c.d.base i) := by
  apply (frameDelta c e).read64
  rintro j hj ⟨yes,hit⟩
  apply c.loans.data.2 _ _ ((flagsFit c.d yes).1.sub hit)
  have mem := c.loans.localRead (i := i+j) (n := 1) (by omega)
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact ⟨mem.1,mem.2⟩

structure Returning (t s : State) : Prop where
  path : Route c t (testTrace c ++ conditional c) s
  changedMem : s.mem = changed c t
  pc : s.pc = c.d.entry+56
  live : s.status = .Running
  sp : s.sp = t.sp
  vectors : s.vregs = t.vregs
  result : reg s 0 = reg t 0
  regs : ∀ i : BitVec 5, 18 ≤ i.toNat → s.regs.read i = t.regs.read i

theorem Returning.kept (r : Returning c t s) (h : Back c t es) : Kept c s :=
  (Private.kept (after c h)).trans ((frameDelta c r.changedMem).weaken (fun _ => Or.inr))

theorem returning (h : Back c t es) : ∃ s, Returning c t s := by
  have running : t.status = .Running := (show Lookup.ARM64.ABI (invoked c) t from h.run.abi).1
  by_cases z : c.d.d.v.answer = 0
  · refine ⟨tested c t,?_,by rw [changed,if_pos z];rfl,if_pos z,running,rfl,rfl,rfl,?_⟩
    · rw [conditional,if_pos z,List.append_nil];exact testRun c h
    · intro i hi
      simp [tested,pair,State.setPC,State.advancePC,State.writeReg64,RegFile.read,RegFile.write,
        show i ≠ 9#5 by bv_omega,show i ≠ 10#5 by bv_omega]
  · obtain ⟨p,pc⟩ := writeRun c h z
    refine ⟨written c t,?_,by rw [changed,if_neg z];rfl,pc,running,rfl,rfl,rfl,?_⟩
    · rw [conditional,if_neg z];exact .append (testRun c h) p
    · intro i hi
      simp [written,marked,flags,found,set,tested,pair,State.setPC,State.advancePC,
        State.writeReg64,State.setMem,RegFile.read,RegFile.write,
        show i ≠ 9#5 by bv_omega,show i ≠ 10#5 by bv_omega]

end Quic.StreamClose.ARM64
