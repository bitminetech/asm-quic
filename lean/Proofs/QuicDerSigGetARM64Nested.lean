import Proofs.QuicDerSigGetARM64Borrow

namespace Quic.DerSigGet.ARM64

open Arm64
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address callReturn region)
open Quic.DerIntGet.ARM64 (ByteFrame)
open Quic.Put24.Contract (Load)

theorem runPreparedCall {os : OS} {l inner : Load os.profile} {g : Invocation} {s : State}
    {site start slot : Nat} (loaded : Loaded os l g) (linked : Nested l inner site)
    (identity : inner.linkedEntry = Quic.DerIntGet.linkedEntry os.profile ∧
      inner.linkedCall ∈ Quic.DerIntGet.linkedCalls os.profile)
    (which : site = 116 ∨ site = 152) (offset : slot = 0 ∨ slot = 32)
    (enough : 64 ≤ (key (os := os) l g.state).signatureCapacity)
    (setup : Prepared (key (os := os) l g.state) s start slot)
    (pc : s.pc = address l.actualEntry site) (live : s.status = .Running)
    (frame : ByteFrame (LocalWrites (key (os := os) l g.state) g.extents) g.state.mem s.mem) :
    ∃ entry finish es,
      StableExecutes l.actualEntry (integerActual l) [⟨s.pc, none, none⟩] s entry ∧
      IntegerRun (os := os) l g.extents.input site es entry finish ∧
      StableExecutes l.actualEntry (integerActual l) es entry finish ∧
      finish.pc = callReturn inner ∧ finish.status = .Running ∧
      Quic.DerIntGet.ARM64.Frame entry finish ∧ finish.sp = s.sp ∧
      let q := integerPublic (key (os := os) l g.state) (callReturn inner) start slot
      es = Quic.DerIntGet.ARM64.traceArm q ∧
      (finish.readReg64 .x0).toNat = (Quic.DerIntGet.plannedResult q).1 ∧
      finish.mem = Quic.DerIntGet.ARM64.finalMem q s.mem ∧
      ByteFrame (fun a => (region q.next 8).Contains a ∨ (region q.magnitude 32).Contains a)
        s.mem finish.mem ∧ IntegerOutput q finish := by
  obtain ⟨entry, call, target, link, mem, sp, running, regs⟩ :=
    callStep loaded.linked linked which live (wrapperImageOfFrame loaded frame) pc
  have read (r : Reg) (i : BitVec 5) (expected : r = .gpr i) (apart : i ≠ 30) :
      entry.readReg64 r = s.readReg64 r := by
    subst r
    simp [State.readReg64, regs i apart]
  have prep : Prepared (key (os := os) l g.state) entry start slot := by
    constructor
    · exact (read .x0 0 rfl (by decide)).trans setup.input
    · exact sp.trans setup.stack
    · rw [read .x1 1 rfl (by decide), sp]
      exact setup.bounds
    · rw [read .x2 2 rfl (by decide), sp]
      exact setup.next
    · exact (read .x3 3 rfl (by decide)).trans setup.magnitude
    · rw [mem, sp]
      exact setup.count
    · rw [mem, sp]
      exact setup.offset
    · rw [mem, sp]
      exact setup.nextCapacity
    · rw [mem, sp]
      exact setup.magnitudeCapacity
    · rw [mem, sp]
      exact setup.readable
  have entryFrame : ByteFrame _ g.state.mem entry.mem := mem.symm ▸ frame
  have exactKey := preparedKey loaded linked prep entryFrame
  have h := loadPreparedInteger loaded linked identity which offset enough prep target link running entryFrame
  have next := invokeInteger linked h
  obtain ⟨finish, embedded, lifted, alive, abi, status, final, footprint, output⟩ := next
  obtain ⟨checked, mapping, checkedLoaded, run⟩ := embedded
  have sameReturn : callReturn checked = callReturn inner := by
    rw [callReturn, callReturn, mapping.2.2.2.2, linked.2.2.2.2]
  refine ⟨entry, finish, _, call, ⟨checked, mapping, checkedLoaded, run⟩, lifted,
    run.2.1.trans sameReturn, alive, abi, (congrArg State.sp abi.2).trans sp, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← exactKey]
  · rw [← exactKey]
    exact status
  · rw [← mem, ← exactKey]
    exact final
  · rw [← mem, ← exactKey]
    exact footprint
  · rw [← exactKey]
    exact output

end Quic.DerSigGet.ARM64
