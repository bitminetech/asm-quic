import Proofs.QuicDerIntPutRISCV64Output
import Proofs.QuicDerIntPutRISCV64Trace

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

noncomputable section
namespace Quic.DerIntPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

theorem finish {l s} (h : Loaded l s) {t : RAMMachine}
    (st : CopyState l s t (32 - (key l s).skip)) :
    ∃ u, Executes (Quic.DerIntPut.sites l.actualEntry [78,80]) t u ∧
      u.regs.get? .PC = some (callReturn l) ∧
      u.regs.get? .nextPC = some (callReturn l) ∧
      u.regs.get? .x10 = some 0 ∧
      MachineFrame s u ∧ u.mem = t.mem := by
  let b := l.actualEntry
  let a := advance t .x10 0#64 (address b 80)
  let u := setPCs a (callReturn l)
  have pc : t.regs.get? .PC = some (address b 78) := by simpa using st.pc
  have rst : Executes [event b 78] t a := by
    simpa [a,b] using stepAdd h AddAt.result rfl st.frame.1 pc 0#64 (runZero _ _)
  have fa : MachineFrame s a := st.frame.advance _ _ _ (by simp [ScratchRegister])
  have ret : Executes [event b 80] a u := stepReturn h fa.1 (atAdvance _ _ _ _)
  refine ⟨u, rst.append ret, atSetPCs _ _, ?_, ?_, fa.pcs _, rfl⟩
  · simp [u,setPCs,read_put,read_put_other]
  · simp [u,a,setPCs,advance,read_put,read_put_other]

theorem witness {l s} (h : Loaded l s) :
    ∃ t, registered.run l s (traceRV (key l s)) t ∧
      t.machine.regs.get? .nextPC = some (callReturn l) ∧
      t.machine.regs.get? .x10 = some 0 ∧ Frame s t ∧
      t.machine.mem = (copyMem (key l s) s (32 - (key l s).skip)).mem := by
  let p := key l s
  obtain ⟨startup, init, atScan⟩ := scanStart h
  obtain ⟨scanned, trim, atStop⟩ := scanPrefix h atScan p.skip (Nat.le_refl _)
  obtain ⟨stopped, exit, atHeader⟩ := scanExit h atStop
  obtain ⟨header, writes, atCopy, hmem⟩ := headerRoutine h atHeader
  obtain ⟨copied, copies, atReturn, cmem⟩ := copyLoop h atCopy hmem (32 - p.skip) (Nat.le_refl _)
  obtain ⟨u, ret, pc, nextPC, status, frame, mem⟩ := finish h atReturn
  refine ⟨{s with machine := u}, ⟨rfl, ?_, pc, ?_⟩, nextPC, status,
    ⟨frame.1, frame.2, rfl⟩, mem.trans cmem⟩
  · rw [traceParts]
    exact ((((init.append trim).append exit).append writes).append copies).append ret
  · intro e he eq
    have safe := traceSafe p h.geometry (sourceBound l s) e he
    exact h.returnOutside (eq ▸ safe.1)

theorem allRuns {l s t es} (h : Loaded l s) (run : registered.run l s es t) :
    es = traceRV (key l s) ∧ t.machine.regs.get? .nextPC = some (callReturn l) ∧
      t.machine.regs.get? .x10 = some 0 ∧ Frame s t ∧
      t.machine.mem = (copyMem (key l s) s (32 - (key l s).skip)).mem := by
  obtain ⟨w, ⟨same, ex, pc, before⟩, nextPC, status, frame, mem⟩ := witness h
  obtain ⟨ev, final⟩ := run.2.1.unique ex run.2.2.1 pc run.2.2.2 before
  have eq : t = w := run.1.trans (final ▸ same.symm)
  exact ⟨ev, eq ▸ nextPC, eq ▸ status, eq ▸ frame, eq ▸ mem⟩

theorem output : Output registered := by
  intro l s t es h run
  let p := key l s
  let n := 32 - p.skip
  let input := slice (liveByte s s.machine) p.src 32
  have spec := reference_split (length_slice (liveByte s s.machine) p.src 32)
  obtain ⟨_, _, _, frame, mem⟩ := allRuns h run
  have bound : p.prefixSize + n ≤ 35 := by have := prefixSize_bound p; omega
  have encodedPrefix : p.prefixSize = 2 + (if p.pad then 1 else 0) := by
    unfold Public.prefixSize
    split <;> decide
  have spec' : reference input = [2, UInt8.ofNat (contentSize p)] ++
      (if p.pad then [0] else []) ++ slice (liveByte s s.machine) (address p.src p.skip) n := by
    have eq := spec.2.2
    change reference input = [2, UInt8.ofNat (contentSize p)] ++
      List.replicate (if p.pad then 1 else 0) 0 ++ input.drop p.skip at eq
    have sliceEq := slice_take_drop (liveByte s s.machine) p.src 32 p.skip (Nat.le_of_lt (sourceBound l s))
    change input.drop p.skip = slice (liveByte s s.machine) (address p.src p.skip) n at sliceEq
    cases pad : p.pad <;> simpa [pad, sliceEq] using eq
  have length : (reference input).length = p.prefixSize + n := by
    rw [spec',encodedPrefix]
    cases p.pad <;> simp [length_slice] <;> omega
  have length' : contentSize p + 2 = p.prefixSize + n := by
    rw [encodedPrefix]; unfold contentSize; dsimp [n]; omega
  have phys : t.physicalAt = s.physicalAt := by simpa using congrArg Guest.physicalAt run.1
  have live : liveByte t t.machine = liveByte s (copyMem p s n) := by
    funext a
    change t.machine.mem = (copyMem p s n).mem at mem
    simp [liveByte,phys,mem]
  have mapping : t.mapping = s.mapping := by simpa using congrArg Guest.mapping run.1
  have viewEq : view t t.machine = view s (copyMem p s n) := by simp [view,mapping,live]
  change (reference input).length ≤ 35 ∧ word t p.written =
    BitVec.ofNat 64 (reference input).length ∧
    slice (liveByte t t.machine) p.dst (reference input).length = reference input ∧
    (∀ a, ¬(region p.dst (reference input).length).Contains a →
      ¬(region p.written 8).Contains a → liveByte t t.machine a = liveByte s s.machine a) ∧ Frame s t
  rw [length, live]
  refine ⟨bound, ?_, ?_, copyFrame h n bound, frame⟩
  · unfold word
    rw [viewEq, copyLength h n bound, length']
  · rw [copyBytes h n bound, spec']

theorem baseline : Quic.Baseline.Equal (requirements registered) := by
  apply completed registered
  · intro l s t es h run
    have st := (allRuns h run).2.2.1
    change (t.machine.regs.get? .x10).getD 0 = 0
    rw [st]; rfl
  · exact output
  · intro l s es t h run e he
    rw [(allRuns h run).1] at he
    have safe := traceSafe (key l s) h.geometry (sourceBound l s) e he
    exact ⟨safe.1, safe.2.1, safe.2.2.1⟩
  · intro l s t es h run
    obtain ⟨_, nextPC, _, frame, _⟩ := allRuns h run
    exact ⟨run.2.2.1, nextPC, frame⟩
  · constructor
    · intro l s h
      obtain ⟨t, run, _⟩ := witness h
      exact ⟨_, t, run⟩
    · intro l s es t h run
      rw [(allRuns h run).1]
      exact traceBound _ (sourceBound l s)
  · intro l s es t h run
    exact (allRuns h run).1
  · intro l s es t h run
    rw [(allRuns h run).1]
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    have member := (traceSafe (key l s) h.geometry (sourceBound l s) e he).2.2.2
    exact if_pos member

end Quic.DerIntPut.RISCV64

namespace RISCV64.quic_der_int_put
open Quic.DerIntPut.RISCV64

theorem linux_equal : LinuxExpected := baseline

end RISCV64.quic_der_int_put
