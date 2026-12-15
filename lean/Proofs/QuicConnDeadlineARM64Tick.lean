import Proofs.QuicStreamDropRxARM64Memory
import Proofs.QuicConnDeadlineARM64First

namespace Quic.ConnDeadline.ARM64
open Arm64
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000
variable {os : OS} {s t u : State} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.ARM64 (MemoryFrame)
open Quic.Lookup.ARM64 (reg)

abbrev Kept (c : Call os) (s : State) := MemoryFrame c.d.writable c.s.mem s.mem
abbrev Private (c : Call os) (s : State) := MemoryFrame c.d.frame.Contains c.s.mem s.mem

theorem Private.kept (f : Private c s) : Kept c s :=
  f.weaken (fun _ hi => .inl hi)

theorem Kept.loaded (f : Kept c s) : Loaded c.d s.mem.read8 :=
  c.loans.loaded c.loaded f.outside

theorem codeWidth (c : Call os) : c.d.code.size = 192 := by cases os <;> rfl

theorem callerImage (f : Kept c s) : HasImage c.d.entry s.mem := by
  intro i
  obtain ⟨align,exec,got⟩ := c.code i
  refine ⟨align,(f.executable _ _).trans exec,?_⟩
  rw [← got,f.read32]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 48 := i.isLt
  have size : (c.d.code).size = 192 := by cases os <;> rfl
  have mem : c.d.code ∈ c.d.texts := by simp [Data.texts]
  exact c.loans.noText mem (member (c.loans.text _ mem).1 (i := 4*i.val+j) (by omega))

theorem wakeImage (f : Kept c s) : WakeAt.ARM64.HasImage c.d.target s.mem := by
  intro i
  obtain ⟨align,exec,got⟩ := c.child i
  refine ⟨align,(f.executable _ _).trans exec,?_⟩
  rw [← got,f.read32]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have bound : i.val < 7 := i.isLt
  have size : c.d.child.size = 28 := by cases os <;> rfl
  have mem : c.d.child ∈ c.d.texts := by simp [Data.texts]
  exact c.loans.noText mem (member (c.loans.text _ mem).1 (i := 4*i.val+j) (by omega))

theorem tick {i : Nat} {op : Instr} {e : Obs} (hi : i < words.length)
    (pc : s.pc = address c.d.entry i) (live : s.status = .Running)
    (f : Kept c s) (decoded : instruction i = op) (obs : observe s op = e)
    (step : (program c.d.entry).evalInst op s = t)
    (rd : ∀ a w, e.2.1 = some (a,w) → c.d.readable a w)
    (wr : ∀ a w, e.2.2 = some (a,w) → inside c.d.frame a w) :
    Route c s [e] t := by
  subst e t op
  refine .one ?_ live ?_ rd wr
  · rw [pc]
    have width : words.length = 48 := rfl
    exact member (r := c.d.code) (i := 4*i) (c.loans.text c.d.code (by simp [Data.texts])).1
      (by rw [codeWidth];omega)
  · rw [pc]
    exact fetchAt (callerImage f) ⟨i,hi⟩

theorem quiet {i : Nat} {op : Instr} (hi : i < words.length)
    (pc : s.pc = address c.d.entry i) (live : s.status = .Running)
    (f : Kept c s) (decoded : instruction i = op)
    (idle : observe s op = (s.pc,none,none))
    (step : (program c.d.entry).evalInst op s = t) :
    Route c s [(address c.d.entry i,none,none)] t :=
  tick hi pc live f decoded (idle.trans (by rw [pc])) step
    (fun _ _ h => by cases h) (fun _ _ h => by cases h)

end Quic.ConnDeadline.ARM64
