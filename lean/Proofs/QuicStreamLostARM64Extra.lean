import Proofs.QuicStreamLostARM64Kind
namespace Quic.StreamLoss.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

open Quic.StreamDropRx.ARM64 (MemoryFrame perm_write8)
open Quic.CrxTouches.Registered (Chain Obs)
open RangesAdd.ARM64 (ordinary locatedTransition)

private theorem allPerm_write8 (m : Memory) (p : Option Perm → Bool) (a q : Address)
    (v : BitVec 8) (n : Nat) : (m.write8 a v).allPerm p q n = m.allPerm p q n := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih => simp [Memory.allPerm, perm_write8, ih]

private theorem readable_write8 (m : Memory) (a q : Address) (v : BitVec 8) (n : Nat)
    (h : m.canRead q n = true) : (m.write8 a v).canRead q n = true := by
  simp only [Memory.canRead, Bool.and_eq_true, allPerm_write8] at h ⊢
  refine ⟨h.1, ?_⟩
  have noLazy := h.2
  clear h
  induction n generalizing q with
  | zero => simp [Memory.allNoLazyFree]
  | succ n ih =>
    simp only [Memory.allNoLazyFree, Bool.and_eq_true, Bool.not_eq_true'] at *
    refine ⟨?_, ih _ noLazy.2⟩
    by_cases eq : q = a
    · subst q
      cases raw : m.rawPerm a <;> simp [Memory.isLazyFree, Memory.write8, raw]
    · simpa [Memory.isLazyFree, Memory.write8, eq] using noLazy.1

private theorem written (m : Memory) (sz : MemWidth) (a v : Address) :
    MemoryFrame (fun _ => True) m (m.writeSized sz a v) := by
  refine ⟨fun _ no => (no trivial).elim,?_,?_⟩
  · intro x
    cases sz <;> simp only [Memory.writeSized,Memory.write64,Memory.write32,Memory.write16,perm_write8]
  · intro x n h
    cases sz <;> simp only [Memory.writeSized,Memory.write64,Memory.write32,Memory.write16]
    all_goals repeat' apply readable_write8
    all_goals exact h

structure Kept (s t : State) : Prop where
  memory : MemoryFrame (fun _ => True) s.mem t.mem
  raw : t.regs.read 31 = s.regs.read 31
  vectors : t.vregs = s.vregs

private theorem rawReg (s : State) (r : Reg) (v : Address) :
    (s.writeReg64 r v).regs.read 31 = s.regs.read 31 := by
  cases r with
  | gpr i =>
    by_cases e : i = 31#5
    · subst i;rfl
    · simp [State.writeReg64,e,RegFile.read,RegFile.write,Ne.symm e]
  | _ => rfl

private theorem stays (base : Address) (s : State) (ins : Instr) (ok : ordinary ins = true) :
    Kept s ((RangesAdd.ARM64.program base).evalInst ins s) := by
  cases ins <;> simp only [ordinary,Bool.false_eq_true] at ok
  all_goals simp only [Program.evalInst,execInstWithSvc,execLdr,execStr,execBitfield,execAddSubImm,
    execAddSubShift,execMoveWide,execLogicalShift,execCondSelect,execInst,evalAddSub,
    State.writeReg]
  all_goals repeat' split
  all_goals constructor
  all_goals first
    | rfl
    | apply MemoryFrame.refl
    | apply written
    | (simp only [State.setStatus,State.setPState,State.advancePC,State.setPC,State.setMem,rawReg];try rfl)

theorem kept {base cont : Address} {es : List Obs}
    (run : Chain (locatedTransition base cont) s es t) : Kept s t := by
  induction run with
  | nil => exact ⟨MemoryFrame.refl _ _,rfl,rfl⟩
  | @next a _ _ _ _ head _ ih =>
    obtain ⟨⟨_,_,i,got,_,rfl⟩,_,localOp,_⟩ := head
    have one := stays base a i (localOp _ got)
    exact ⟨one.memory.trans ih.memory,ih.raw.trans one.raw,ih.vectors.trans one.vectors⟩

end Quic.StreamLoss.ARM64
