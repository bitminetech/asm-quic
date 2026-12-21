import Proofs.QuicOnAckARM64Equal
import Proofs.QuicFrameAckARM64RecoveryGrant
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckARM64PairSites
import Proofs.QuicFrameAckARM64SaveFrame

namespace Quic.FrameAck.ARM64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

open Quic.OnAck.Registered (Batch)

abbrev RecoveryTrace := Quic.OnAck.ARM64.Trace

def recoveryChildren (z : Recovery a) : Children Arm64.State where
  Log := RecoveryTrace
  run k s t := k = .recovery ∧ ∃ f : Framed a s,
    let env := z.grant s f
    OnAck.Registered.First Quic.OnAck.ARM64.engine os.profile z.b
      (Quic.OnAck.ARM64.children (z.invokeAt s) env.gone env.detect) s t
  witness k s t log := k = .recovery ∧ ∃ f : Framed a s,
    let env := z.grant s f
    OnAck.Registered.Route Quic.OnAck.ARM64.engine os.profile z.b
      (Quic.OnAck.ARM64.children (z.invokeAt s) env.gone env.detect) log s t

abbrev children (z : Recovery a) := (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a (recoveryChildren z)))))

def recoveryEvent (z : Recovery a) (es : RecoveryTrace) : Observation (children z).Log :=
  .nested .recovery (.inr (.inr (.inr (.inr es))))

variable {s t : Arm64.State} {m : Bytes} {xs ys : Slots}
    {d : Batch} {loss : DetectLoss.Expected.Input}

theorem recoveryRun (e : Loaded l a) (z : Recovery a)
    (h : Launched a m xs ys .recover s)
    (arena : reg s 0 = a.b.arena)
    (request : reg s 1 = cell os.profile a.b (ackAt os.profile))
    (ranges : reg s 2 = a.b.work+128)
    (valid : d.Valid os.profile z.b (bytes s.mem) loss) :
    ∃ es t, Route engine os.profile a.b (children z) [recoveryEvent z es] s t ∧
      Quic.OnAck.ARM64.Checked (z.invokeAt s) d loss
        (z.grant s h.frame).gone (z.grant s h.frame).detect es t := by
  have loaded := recoveryLoaded e z h arena request ranges
  let env := z.grant s h.frame
  obtain ⟨es,t,w⟩ := Quic.OnAck.ARM64.total loaded env.code env.gone env.detect d valid
  refine ⟨es,t,?_,w⟩
  apply Route.call (k := .recovery) (Call.recover.present os.profile)
  · exact congrArg some h.pc
  · exact ⟨rfl,h.frame,w.run⟩
  · exact ⟨rfl,h.frame,w.fetched⟩
  · intro u other
    change (recoveryChildren z).run .recovery s u at other
    obtain ⟨_,f,run⟩ := other
    exact w.unique _ run

end Quic.FrameAck.ARM64
