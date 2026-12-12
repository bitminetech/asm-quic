import Expected.QuicStreamFindRISCV64
import Proofs.QuicStreamFindRISCV64Loop
import Proofs.QuicStreamFindContract

namespace Quic.StreamFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract Registered

private theorem replay (load : Load .linuxRV) (s : Invocation) (e : Entry load s) :
    ∃ t, registered.completed load s (trace .linuxRV (publicKey load s)) t ∧
      registered.Output load s t ∧ registered.returned load s t ∧ registered.status t = some 0 := by
  obtain ⟨cpu, events, returned, status, frame, output, pcs, _, r, w, executed⟩ :=
    runLeaf_correct s.call (logicalTable s) s.count s.slots e.valid e.listHead e.idGrant e.nextGrant
  let t := {s with cpu}
  have terminal : Complete load.actualEntry (publicKey load s).continuation s.cpu events cpu := by
    refine ⟨?_, returned.trans (congrArg some e.resume), ?_⟩
    · rw [e.initial, ← e.pc]
      exact executed
    · intro event member
      have matched := List.mem_map_of_mem (f := Prod.fst) member
      rw [pcs] at matched
      have inside := path_in_text .linuxRV _ _ _ matched
      exact ⟨inside, e.extents.resumeOutside event.1 inside⟩
  have traceEq : (⟨events.map (fun event => load.actualEntry + BitVec.ofNat 64 event.1),
      reads events, writes events⟩ : Registered.Trace) = trace .linuxRV (publicKey load s) := by
    have addresses := congrArg (List.map (fun off => load.actualEntry + BitVec.ofNat 64 off)) pcs
    rw [List.map_map, Function.comp_def] at addresses
    rw [addresses, r, w]
    simp [trace, expectedReads, Profile.stack, publicKey]
  have memory : cpu.mem = (Quic.RISCV64.WordRAM.patchWord s.cpu s.call.physical (publicKey load s).word).mem := by
    rw [e.initial]
    exact output
  refine ⟨t, ⟨events, terminal, rfl, traceEq.symm⟩, ⟨memory, ?_, ?_⟩, ?_, status⟩
  · intro a outside
    change cpu.mem[a]? = s.cpu.mem[a]?
    rw [memory]
    exact Quic.RISCV64.WordRAM.patchWord_outside _ _ _ _ outside
  · intro i hi
    change cpu.mem[(s.call.physical + BitVec.ofNat 64 i).toNat]? = _
    rw [memory]
    exact Quic.RISCV64.WordRAM.patchWord_byte _ _ _ _ hi
  · exact ⟨returned.trans (congrArg some e.resume), e.initial ▸ frame.1⟩

theorem linux_equal : LinuxExpected := by
  apply equal_from_completed
  · exact replay
  · intro load s left right x y run1 run2
    obtain ⟨first, firstRun, firstGhost, rfl⟩ := run1
    obtain ⟨second, secondRun, secondGhost, rfl⟩ := run2
    obtain ⟨rfl, states⟩ := Complete.deterministic firstRun secondRun
    exact ⟨rfl, firstGhost.trans ((congrArg (fun cpu => {s with cpu := cpu}) states).trans secondGhost.symm)⟩
  · intro load s admitted
    exact footprint_from_extents _ _ admitted.extents admitted.valid.linked admitted.layout

end Quic.StreamFind.RISCV64
