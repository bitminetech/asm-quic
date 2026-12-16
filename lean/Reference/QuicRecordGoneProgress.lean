import Requirements.QuicRecordGone
import Reference.QuicRefLost

namespace Quic.RecordGone

/-- State comparison is restricted to the borrowed arena. Extra addresses
    in a machine's byte view need not be stable across a call. -/
def Same (size : Nat) (m u : Bytes) : Prop := ∀ i < size, m i = u i

def FrameCall.lost (f : FrameCall) : RefLost.Request :=
  ⟨BitVec.ofNat 64 f.reference,BitVec.ofNat 64 f.connection,BitVec.ofNat 64 f.space⟩

/-- The transition relation records queue ownership and releases in order.
    A loss only schedules a retransmission. It does not release a chunk. -/
inductive Apply (size : Nat) (m : Bytes) (f : FrameCall) : List Nat → Bytes → Prop where
  | loss {out} (kind : f.acknowledged = false)
      (effect : Same size out (RefLost.update m f.lost)) : Apply size m f [] out
  | ack {queue freed final out} (kind : f.acknowledged = true)
      (heap : HeapAlloc.Heap m size)
      (owned : ∀ q, RefAcked.action m f.reference = .stream q →
        StreamAdvance.Queue heap q.stream queue)
      (prefixFreed : freed <+: queue) (distinct : freed.Nodup)
      (effect : RefAcked.Result size f.reference m queue freed final)
      (result : Same size out final) : Apply size m f freed out

/-- The two counters and the live bit are committed before visiting the
    first frame. Each subsequent frame sees the preceding handler's state. -/
inductive Progress (size : Nat) (state input : Bytes) :
    Nat → List Nat → Bytes → Prop where
  | start {m} (effect : Same size m (account state (request input))) :
      Progress size state input 0 [] m
  | advance {i old m f freed out}
      (prior : Progress size state input i old m)
      (atIndex : (frameCalls state (request input))[i]? = some f)
      (step : Apply size m f freed out) :
      Progress size state input (i+1) (old ++ freed) out

def Result (size : Nat) (state input out : Bytes) :=
  ∃ freed, Progress size state input (frameCalls state (request input)).length freed out ∧
    freed.Nodup ∧ ∀ heap : HeapAlloc.Heap out size, ∀ off ∈ freed,
      ¬ ∃ block, HeapFree.allocatedBlock heap off = some block

def status : BitVec 64 := 0

end Quic.RecordGone