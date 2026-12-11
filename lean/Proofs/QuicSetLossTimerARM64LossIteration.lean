import Expected.QuicSetLossTimerARM64LossIteration
import Proofs.QuicSetLossTimerARM64Lookup

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.CloseTimer.ARM64 (stableImage word_roundtrip write64_canRead write64_readOutside)

theorem LinkedFetched.append {base : Word} {s u t : State} {first last : List Event}
    (before : LinkedFetched base s first u) (after : LinkedFetched base u last t) :
    LinkedFetched base s (first ++ last) t := by
  induction before with
  | done => exact after
  | timer execution _ ih => simpa only [List.append_assoc] using LinkedFetched.timer execution (ih after)
  | space execution _ ih => simpa only [List.append_assoc] using LinkedFetched.space execution (ih after)
  | period execution _ ih => simpa only [List.append_assoc] using LinkedFetched.period execution (ih after)

theorem loss_iteration_equal : LossIterationExpected := by
  intro base s e
  obtain ⟨start, ret, pre, leaf, pc, running, stack, memory, _, conn, index, incumbent, _⟩ :=
    lookup_equal .loss base s e.toLookupEntry
  let m := s.mem.write64 (s.sp + 48) (ptr s 20)
  let r := Quic.Space.Registered.result (ptr s 20)
  have retMem : ret.mem = m.write64 (s.sp + 56) r := memory
  have code : HasImage base ret.mem := by
    rw [retMem]
    exact stableImage (stableImage e.timerImage e.indexTimerCode) e.outputTimerCode
  have slotReadable : ret.mem.canRead (ret.sp + 56) 8 = true := by
    rw [stack, retMem]
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ e.outputReadable)
  have effective : lossReadAddress ret = lossAt s := by
    unfold lossReadAddress lossAt
    rw [conn, stack, retMem, word_roundtrip]
  have valueReadable : ret.mem.canRead (lossReadAddress ret) 8 = true := by
    rw [effective, retMem]
    exact write64_canRead _ _ _ _ _ (write64_canRead _ _ _ _ _ e.lossReadable)
  have value : ret.mem.read64 (lossReadAddress ret) = s.mem.read64 (lossAt s) := by
    rw [effective, retMem, write64_readOutside _ _ _ _ e.lossOutputSeparate]
    exact write64_readOutside _ _ _ _ e.lossIndexSeparate
  have one : LossStepEntry base ret := by
    refine ⟨code, pc, running, ?_, ?_, slotReadable, valueReadable⟩
    · simpa only [stack] using e.stackAligned
    · rw [index]
      have bound := e.validIndex
      unfold Quic.Space.Registered.validIndex at bound
      omega
  obtain ⟨t, after, dest, alive, tstack, tmem, tconn, tindex, candidate⟩ := loss_step_equal base ret one
  rw [index] at dest tindex
  rw [value, incumbent] at candidate
  let trace := lookupTrace .loss base s ++ (spaceTrace (spaceBase base) start).map asEvent ++
    lossStepTrace base ret
  have execution : LinkedFetched base s trace t := by
    have h := LinkedFetched.timer pre (LinkedFetched.space leaf
      (LinkedFetched.timer after (LinkedFetched.done t)))
    simpa only [List.append_nil, List.append_assoc, trace] using h
  exact ⟨trace, t, execution, rfl, dest, alive, tstack.trans stack, tmem.trans memory,
    tconn.trans conn, tindex, candidate⟩

end Quic.SetLossTimer.ARM64
