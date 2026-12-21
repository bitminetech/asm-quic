import Proofs.QuicOnAckRISCV64Equal
import Proofs.QuicFrameAckRISCV64RecoveryGrant
import Proofs.QuicFrameAckRestore
import Proofs.QuicFrameAckRISCV64PairSites
import Proofs.QuicFrameAckRISCV64Prologue

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 18000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM

open Quic.OnAck.Registered (Batch)

abbrev RecoveryTrace := Quic.OnAck.RISCV64.Trace

def recoveryChildren (z : Recovery a) : Children RAMMachine where
  Log := RecoveryTrace
  run k s t := k = .recovery ∧ ∃ f : CallFrame a s,
    let env := z.grant s f
    OnAck.Registered.First Quic.OnAck.RISCV64.engine .linuxRV z.b
      (Quic.OnAck.RISCV64.children (z.invokeAt s) env.gone env.detect) s t
  witness k s t log := k = .recovery ∧ ∃ f : CallFrame a s,
    let env := z.grant s f
    OnAck.Registered.Route Quic.OnAck.RISCV64.engine .linuxRV z.b
      (Quic.OnAck.RISCV64.children (z.invokeAt s) env.gone env.detect) log s t

abbrev children (z : Recovery a) := (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a (recoveryChildren z)))))

def recoveryEvent (z : Recovery a) (es : RecoveryTrace) : Observation (children z).Log :=
  .nested .recovery (.inr (.inr (.inr (.inr es))))

variable {s t : RAMMachine} {m : Bytes} {xs ys : Slots}
    {d : Batch} {loss : DetectLoss.Expected.Input}

theorem recoveryRun (e : Loaded l a) (z : Recovery a)
    (h : Launched a m xs ys .recover s)
    (arena : HasWord s 10 (a.b.arena))
    (request : HasWord s 11 (cell .linuxRV a.b (ackAt .linuxRV)))
    (ranges : HasWord s 12 (a.b.work+128))
    (valid : d.Valid .linuxRV z.b (bytes a s) loss) :
    ∃ es t, Route engine .linuxRV a.b (children z) [recoveryEvent z es] s t ∧
      Quic.OnAck.RISCV64.Checked (z.invokeAt s) d loss
        (z.grant s h.frame).gone (z.grant s h.frame).detect es t := by
  have loaded := recoveryLoaded e z h arena request ranges
  let env := z.grant s h.frame
  obtain ⟨es,t,w⟩ := Quic.OnAck.RISCV64.total loaded env.code env.gone env.detect d valid
  refine ⟨es,t,?_,w⟩
  apply Route.call (k := .recovery) (Call.recover.present .linuxRV)
  · exact h.pc
  · exact ⟨rfl,h.frame,w.run⟩
  · exact ⟨rfl,h.frame,w.fetched⟩
  · intro u other
    change (recoveryChildren z).run .recovery s u at other
    obtain ⟨_,f,run⟩ := other
    exact w.unique _ run

end Quic.FrameAck.RISCV64
