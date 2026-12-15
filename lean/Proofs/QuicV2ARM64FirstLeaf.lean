import Proofs.QuicV2ARM64FirstCall

namespace Quic.V2.ARM64
open Arm64

private abbrev leaf := Quic.Vget.ARM64.program

theorem reuseLeaf {base target : Word} {s t : State} {trace : List Quic.Vget.TraceEvent}
    (walk : Quic.Vget.ARM64.Fetched (leaf target) s trace t) :
    Quic.Vget.ARM64.Fetched (program base) s trace t := by
  induction walk with
  | done u => exact .done u
  | next running fetched _ ih => exact .next running fetched ih

theorem join {p : Program} {s q t : State} {a b : List Quic.Vget.TraceEvent}
    (pre : Quic.Vget.ARM64.Fetched p s a q) (post : Quic.Vget.ARM64.Fetched p q b t) :
    Quic.Vget.ARM64.Fetched p s (a ++ b) t := by
  induction pre with
  | done => exact post
  | next running fetched _ ih => exact .next running fetched (ih post)

theorem first_leaf_fetched : FirstLeafExpected := by
  intro base s e
  obtain ⟨q, kept, pre, target, running, memory, stack, link, r0, r1, r2, r19, r20, r21⟩ :=
    first_call_fetched base s e.toFirstCallEntry
  have input : Quic.Vget.ARM64.input q = s.readReg64 (.gpr 0) := r0
  have countPtr : Quic.Vget.ARM64.availablePtr q = s.readReg64 (.gpr 1) := r1
  have out : Quic.Vget.ARM64.output q = s.sp + 112 := r2
  have count : Quic.Vget.ARM64.available q = s.mem.read64 (s.readReg64 (.gpr 1)) := by
    simp only [Quic.Vget.ARM64.available, memory, countPtr]
  have entered : Quic.Vget.ARM64.Entry (base - 57008) q := by
    constructor
    · simpa only [memory] using e.leafImage
    · exact target
    · exact running
    · simpa only [stack] using e.stackAligned
    · simpa only [show q.readReg64 (.gpr 30) = base + 52 from link] using e.linkAligned
    · exact e.leafCode
    · simpa only [input, count] using e.wire
    · simpa only [countPtr] using e.count
    · simpa only [out] using e.scratch
    · simpa only [out] using e.separateCode
    · simpa only [out, input, count] using e.separateWire
    · simpa only [out, countPtr] using e.separateCount
    · simpa only [memory, countPtr] using e.countReadable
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
    join pre (reuseLeaf trace), pc.trans link, active, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (congrArg State.sp ambient).trans stack
  · simpa only [input, count, memory] using status
  · simpa only [Quic.Vget.ARM64.referenceMemory, input, count, out, memory] using changed
  · exact (preserved 19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r19
  · exact (preserved 20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r20
  · exact (preserved 21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans r21

#print axioms first_leaf_fetched

end Quic.V2.ARM64
