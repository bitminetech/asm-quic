import Proofs.QuicV2ARM64FirstLeaf
import Proofs.QuicV2ARM64SecondCall

namespace Quic.V2.ARM64
open Arm64

theorem second_leaf_fetched : SecondLeafExpected := by
  intro base s e
  obtain ⟨q, kept, pre, target, running, memory, stack, link, r0, r1, r2, saved⟩ :=
    second_call_fetched base s e.toSecondCallEntry
  have input : Quic.Vget.ARM64.input q = stagedPointer s := r0
  have countPtr : Quic.Vget.ARM64.availablePtr q = stagedPointer s + 8 := r1
  have out : Quic.Vget.ARM64.output q = stagedPointer s + 16 := r2
  have count : Quic.Vget.ARM64.available q = stagedCount s := by
    simp only [Quic.Vget.ARM64.available, memory, countPtr, stagedCount]
  have entered : Quic.Vget.ARM64.Entry (base - 57008) q := by
    constructor
    · simpa only [memory] using e.leafImage
    · exact target
    · exact running
    · simpa only [stack] using e.stackAligned
    · simpa only [show q.readReg64 (.gpr 30) = base + 144 from link] using e.linkAligned
    · exact e.leafCode
    · simpa only [input, count] using e.wire
    · simpa only [countPtr] using e.count
    · simpa only [out] using e.scratch
    · simpa only [out] using e.separateCode
    · simpa only [out, input, count] using e.separateWire
    · simpa only [out, countPtr] using e.separateCount
    · simpa only [memory, countPtr] using e.readCount
    · simpa only [memory, input, count] using e.wireReadable
    · simpa only [memory, out] using e.writeWidth
    · simpa only [memory, out] using e.writeValue
  obtain ⟨t, trace, changed, resumed, _⟩ :=
    Quic.Vget.ARM64.equal.referenceStatus (base - 57008) q entered
  obtain ⟨pc, active, ambient, status, preserved⟩ := resumed
  have same : platform t = platform q := Prod.ext
    (congrArg (fun st : State => {st with sp := 0}) ambient)
    (preserved 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  refine ⟨q, t, same.trans kept, entered, pre, trace, memory, link, input, countPtr, out,
    join pre (reuseLeaf trace), pc.trans link, active, ?_, ?_, ?_, ?_⟩
  · exact (congrArg State.sp ambient).trans stack
  · simpa only [input, count, memory] using status
  · simpa only [Quic.Vget.ARM64.referenceMemory, input, count, out, memory] using changed
  · intro r high notLink
    have below (i : Fin 8) : r ≠ BitVec.ofNat 5 i := by
      intro eq
      have bound := i.isLt
      rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at high
      omega
    exact (preserved r (below 0) (below 3) (below 4) (below 5) (below 6) (below 7)).trans
      (saved r (below 0) (below 1) (below 2) notLink)

#print axioms second_leaf_fetched

end Quic.V2.ARM64
