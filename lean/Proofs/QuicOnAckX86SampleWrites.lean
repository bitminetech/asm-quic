import Proofs.QuicOnAckSampleEffect
import Proofs.QuicOnAckX86SampleCore

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v w : Address}

open Quic.StreamFree.Registered (written)
open RTTSample.X86_64 (before confirmedHandshake cap latest delay now referenceMemory)
open Quic.StreamAdvance.X86_64 (MemoryFrame)

def samplerValues (s : Cpu) : SampleInput :=
  ⟨before s,confirmedHandshake s,cap s,latest s,delay s,now s⟩

theorem AtSample.values (h : AtSample a m slots v w s) (e : Loaded l a) :
    samplerValues s = sampleInput a.b m v w := by
  have conn : RTTSample.X86_64.conn s = a.b.connection := h.args.conn
  have ptr : RTTSample.X86_64.latestPtr s = latestPtr os.profile a.b := h.args.latest
  have dly : RTTSample.X86_64.delayPtr s = delayPtr os.profile a.b := h.args.delay
  have time : RTTSample.X86_64.nowPtr s = a.b.clock := h.args.now
  unfold samplerValues before confirmedHandshake cap latest delay now
  rw [conn,ptr,dly,time]
  exact sampleReads e.geometry h.bank (s.mem.readSize .q)
    (fun x ok => Quic.TPWrite.X86_64.read_word _ _ ok)

def SampleMemory (a : Invocation os) (slots : List (Nat × Address)) (t : Mem) (u : Bytes) :=
  MemoryFrame (Writable os.profile a.b) a.initial.mem t ∧
    Installed os.profile a.b u (bytes t) slots

theorem sampleStore (e : Loaded l a) {t : Mem} (h : SampleMemory a slots t m)
    (d : Address) (ok : EstimateField d) (w : Address) :
    SampleMemory a slots ((fun (m : Mem) a v => m.writeSize .q a v) t (a.b.connection+d) w)
      (written m (a.b.connection+d) w) := by
  have g := e.geometry
  have hit := g.estimateHit ok
  have scope : writes os.profile a.b (a.b.connection+d) 8 := .inl hit
  have fit := subvalid g.state hit
  exact ⟨MemoryFrame.trans h.1 (MemoryFrame.word _ _ _ (fun _ hi => g.writeByte scope hi)),
    h.2.update g hit (Quic.TPWrite.X86_64.store8_bytes _ _ _ fit)⟩

theorem AtSample.writes (h : AtSample a m slots v w s) (e : Loaded l a) :
    SampleMemory a slots (referenceMemory s)
      (sampleEffect a.b m v w) := by
  have init : SampleMemory a slots s.mem m := ⟨h.frame,h.bank.dropSample⟩
  have effect := estimateLift (fun (m : Mem) a v => m.writeSize .q a v)
    (SampleMemory a slots) a.b.connection (fun h => sampleStore e h) init
    (decide ((sampleInput a.b m v w).prior.first = RTTSample.unset)) (sampleInput a.b m v w).result
  unfold sampleEffect
  have conn : RTTSample.X86_64.conn s = a.b.connection := h.args.conn
  unfold referenceMemory
  rw [conn]
  rw [← h.values e] at effect
  rw [← h.values e]
  exact effect

end Quic.OnAck.X86_64
