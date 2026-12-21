import Proofs.QuicOnAckX86Equal
import Proofs.QuicFrameAckX86RecoveryGrant
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckX86PairSites
import Proofs.QuicFrameAckX86Prologue

namespace Quic.FrameAck.X86_64
open X86
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (subvalid wordAt)

open Quic.OnAck.Registered (Batch)

abbrev RecoveryTrace := Quic.OnAck.X86_64.Trace

def recoveryChildren (z : Recovery a) : Children Cpu where
  Log := RecoveryTrace
  run k s t := k = .recovery ∧ ∃ f : Framed a s,
    let env := z.grant s f
    OnAck.Registered.First Quic.OnAck.X86_64.engine os.profile z.b
      (Quic.OnAck.X86_64.children (z.invokeAt s) env.gone env.detect) s t
  witness k s t log := k = .recovery ∧ ∃ f : Framed a s,
    let env := z.grant s f
    OnAck.Registered.Route Quic.OnAck.X86_64.engine os.profile z.b
      (Quic.OnAck.X86_64.children (z.invokeAt s) env.gone env.detect) log s t

abbrev children (z : Recovery a) := (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a (recoveryChildren z)))))

def recoveryEvent (z : Recovery a) (es : RecoveryTrace) : Observation (children z).Log :=
  .nested .recovery (.inr (.inr (.inr (.inr es))))

variable {s t : Cpu} {m : Bytes} {xs ys : Slots}
    {d : Batch} {loss : DetectLoss.Expected.Input}

theorem recoveryRun (e : Loaded l a) (z : Recovery a)
    (h : Launched a m xs ys .recover s)
    (arena : s.regs.rdi = a.b.arena)
    (request : s.regs.rsi = cell os.profile a.b (ackAt os.profile))
    (ranges : s.regs.rdx = a.b.work+128)
    (valid : d.Valid os.profile z.b (bytes s.mem) loss) :
    ∃ es t, Route engine os.profile a.b (children z) [recoveryEvent z es] s t ∧
      Quic.OnAck.X86_64.Checked (z.invokeAt s) d loss
        (z.grant s h.frame).gone (z.grant s h.frame).detect es t := by
  have loaded := recoveryLoaded e z h arena request ranges
  let env := z.grant s h.frame
  obtain ⟨es,t,w⟩ := Quic.OnAck.X86_64.total loaded env.code env.gone env.detect d valid
  refine ⟨es,t,?_,w⟩
  apply Route.call (k := .recovery) (Call.recover.present os.profile)
  · exact congrArg some h.pc
  · exact ⟨rfl,h.frame,w.run⟩
  · exact ⟨rfl,h.frame,w.fetched⟩
  · intro u other
    change (recoveryChildren z).run .recovery s u at other
    obtain ⟨_,f,run⟩ := other
    exact w.unique _ run

end Quic.FrameAck.X86_64
