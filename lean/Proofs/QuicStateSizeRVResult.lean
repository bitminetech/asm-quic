import Proofs.QuicStateSizeRVEntry
import Proofs.QuicStateSizeRVDecode
import Proofs.RISCV64WordRAM
import Proofs.QuicShellAddressRISCV64Effects

noncomputable section
namespace Quic.StateSize.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellSockaddr (Address TraceEvent Within Apart)
open Quic.Put24.Contract (Load)
open Quic.ShellInit.RISCV64 (executeSite Holds ReadGrant)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000





variable {c : Context} {n : Load .linuxRV} {s : RAMMachine}


open Quic.Layout (Result Outcome status)
open Quic.Layout.RISCV64 (finalMemory publishWords resultWords replay fetched_deterministic)
open Quic.StateSize.Registered (Returned outcomes)
private theorem shiftOffset (p : Address) (i : Nat) :
    (p + 8) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 8) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 i)]
  rfl

private theorem wordsFrame (m : RAMMachine) (p : Address) (index : Nat) (xs : List Address)
    (outside : ∀ i, i < xs.length * 8 → index ≠ (p + BitVec.ofNat 64 i).toNat) :
    (publishWords m p xs).mem[index]? = m.mem[index]? := by
  induction xs generalizing m p with
  | nil => rfl
  | cons x rest ih =>
    rw [publishWords, ih]
    · exact patchWord_outside _ _ _ _ (fun i hi => outside i (by simp; omega))
    · intro i hi
      rw [shiftOffset]
      exact outside (i + 8) (by simp; omega)


def slice (c : Context) (v : Address) := Within (c.physicalStack+128) 32 v

theorem sliceIn (c : Context) {v} (h : slice c v) : Within c.physicalStack 160 v := by
  obtain ⟨i,hi,rfl⟩ := h
  exact ⟨128 + i,by omega,by rw [BitVec.ofNat_add,BitVec.add_assoc]; rfl⟩

theorem sliceAway (c : Context) (k : Nat) (hk : k < 13) (i : Nat) (hi : i < 8) :
    ¬ slice c (phys c k + BitVec.ofNat 64 i) := by
  rintro ⟨j,hj,eq⟩
  change c.physicalStack + BitVec.ofNat 64 (8*k) + BitVec.ofNat 64 i =
    c.physicalStack + BitVec.ofNat 64 128 + BitVec.ofNat 64 j at eq
  rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
  have neq := congrArg (fun p : Address => (p-c.physicalStack).toNat) eq
  simp only [BitVec.add_comm c.physicalStack,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at neq
  omega

theorem afterFrame (c : Context) (s t : RAMMachine) (o : Outcome)
    (mem : t.mem = finalMemory (subContext c s) s o)
    (v : Address) (out : ¬ slice c v) : t.mem[v.toNat]? = s.mem[v.toNat]? := by
  rw [mem]
  cases o with
  | small | invalid => rfl
  | layout r =>
    exact wordsFrame s _ _ (resultWords r)
      (fun i hi eq => out ⟨i,hi,BitVec.eq_of_toNat_eq eq⟩)

theorem published (c : Context) (s t : RAMMachine) (r : Result)
    (mem : t.mem = finalMemory (subContext c s) s (.layout r)) :
    Holds t (c.physicalStack+128) (BitVec.ofNat 64 r.stateSize) := by
  intro i hi
  rw [mem,finalMemory,resultWords,publishWords,wordsFrame]
  · exact patchWord_byte s (c.physicalStack + 128) (BitVec.ofNat 64 r.stateSize) i hi
  · intro j hj eq
    have lim : j < 24 := hj
    have both := BitVec.eq_of_toNat_eq eq
    rw [shiftOffset] at both
    let p := c.physicalStack + 128
    change p + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (j+8) at both
    have neq := congrArg (fun x : Address => (x-p).toNat) both
    simp only [BitVec.add_comm p,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at neq
    omega

theorem fromLayout (e : Entry c n) (h : AtLayout c n s) {t : Quic.Layout.RISCV64.State}
    (out : Returned registered n c (embedded c s) t) :
    Ready c n t.machine 13 56 false ∧ t.machine.regs.get? .x9 = some c.dest ∧
    (∀ r, reference (cfg c) = .layout r →
      Holds t.machine (c.physicalStack+128) (BitVec.ofNat 64 r.stateSize)) := by
  have a := admit e h
  obtain ⟨u,path,fx⟩ := replay (load := c.child) (entry := embedded c s) a.admitted
  obtain ⟨tr,_,run⟩ := out.execution
  obtain ⟨_,same⟩ := fetched_deterministic path (u := t.machine) run
  have ref : Quic.Layout.RISCV64.outcome (subContext c s) = reference (cfg c) := a.agrees
  have mem : t.machine.mem = finalMemory (subContext c s) s (reference (cfg c)) := by
    rw [← same,← ref]; exact fx.mem
  have stay := afterFrame c s t.machine _ mem
  have regs : ControlsAgree s t.machine := out.abi.2
  have ok : StateOK c n t.machine 13 false := by
    refine ⟨⟨?_,?_⟩,?_,?_,fun eq => by cases eq⟩
    · intro q no
      refine (regs q ?_).symm.trans (h.ok.stable.1 q no)
      simp only [ScratchRegister]
      simp only [mutableRegs,List.mem_cons,List.not_mem_nil,or_false] at no
      rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> simp at no
    · intro i covered
      by_cases fit : i < 2^64
      · let v := BitVec.ofNat 64 i
        have eq : v.toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
        have diff : ¬ slice c v := fun hit => e.stackSafe v (sliceIn c hit) (eq.symm ▸ covered)
        have z := stay v diff
        rw [eq] at z
        exact z.trans (h.ok.stable.2 i covered)
      · have unchanged : t.machine.mem[i]? = s.mem[i]? := out.output.2.1 i (Nat.le_of_not_gt fit)
        exact unchanged.trans (h.ok.stable.2 i covered)
    · intro k hk i hi
      exact (stay _ (sliceAway c k hk i hi)).trans (h.ok.saved k hk i hi)
    · intro p away no
      exact (stay p (fun hit => away (sliceIn c hit))).trans (h.ok.frame p away no)
  refine ⟨⟨ok,?_,(regs .x2 (by simp [ScratchRegister])).symm.trans h.sp⟩,
    (regs .x9 (by simp [ScratchRegister])).symm.trans h.saved,?_⟩
  · rw [← same]; exact fx.pc
  · intro r good
    rw [good] at mem
    exact published c s t.machine r mem

end Quic.StateSize.RISCV64
