import Expected.QuicStreamResetAckedRVBaseline
import Proofs.QuicStreamResetAckedContract
import Proofs.QuicStreamResetAckedRISCV64Equal

noncomputable section
namespace Quic.StreamResetAcked.RISCV64

open LeanRV64D Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

private theorem modeled_eq {load : Load .linuxRV} {s : State} (entry : LoadedEntry load s) :
    events s = Registered.trace .linuxRV (registered.publicKey load s) := by
  obtain ⟨pcs, addresses⟩ := observations s.context
  change events s = Registered.trace .linuxRV
    ⟨load.actualEntry, s.context.p.flags, s.context.p.flags, s.context.stack, load.actualCall + 4⟩
  unfold events
  rw [pcs, addresses, ← entry.atEntry]
  rfl

theorem linux_equal : LinuxExpected := by
  apply equal_from_fetched
  · intro load s entry
    let t : State := ⟨s.context, call5 s.context.p⟩
    have returned := callGuarantee s.context
    refine ⟨t, ⟨rfl, ?_, (modeled_eq entry).symm, by decide +kernel⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, returned.1⟩
    · rw [entry.initial]
      exact execution s.context
    · change (call5 s.context.p).mem = (patchWord s.machine s.context.p.physical (referenceWord s.context)).mem
      rw [entry.initial]
      exact exactEffect s.context
    · intro a outside
      change (call5 s.context.p).mem[a]? = s.machine.mem[a]?
      rw [entry.initial]
      exact frameGuarantee s.context a outside
    · exact referenceGuarantee s.context
    · exact returned.2.1.trans (congrArg some entry.link)
    · rw [entry.initial]
      exact returned.2.2
  · intro load s left right a b first second
    have machine := first.2.1.symm.trans second.2.1
    have context := first.1.trans second.1.symm
    cases a
    cases b
    cases context
    cases (EStateM.Result.ok.inj machine).2
    rfl
  · intro load s es t entry fetched
    exact fetched.2.2.1.trans (modeled_eq entry)
  · intro load s entry
    apply Registered.footprint_from_extents
    · rw [show (registered.publicKey load s).entry = load.actualEntry by rfl, ← entry.atEntry]
      exact s.context.codeExtent
    · exact s.context.flagsExtent
    · intro h
      contradiction

end Quic.StreamResetAcked.RISCV64
