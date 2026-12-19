import Proofs.QuicOnLossTimerRISCV64Rewind
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}


abbrev UnackedEvents := List CryptoUnacked.Access
variable {c : Children RAMMachine} {pack : UnackedEvents → c.Log} {r : SentRing}

structure SupportsUnacked (a : Invocation) (z : UnackedEnv a) (c : Children RAMMachine)
    (pack : UnackedEvents → c.Log) : Prop where
  raw : ∀ s t, c.run .unacked s t ↔
    unackedRaw (a.b.child .unacked) (a.b.resume .linuxRV 8) s t
  witnessed : ∀ q r s t log, UnackedLog a z q r s log t → c.witness .unacked s t (pack log)

def UnackedEventsFor (a : Invocation) (z : UnackedEnv a) (q : Space) (r : SentRing) (es : UnackedEvents) : Prop :=
  ∃ s t, UnackedLog a z q r s es t

theorem UnackedEventsFor.unique {z : UnackedEnv a} {es fs} (h : UnackedEventsFor a z q r es)
    (k : UnackedEventsFor a z q r fs) : es = fs := by
  obtain ⟨_,_,l⟩ := h
  obtain ⟨_,_,w⟩ := k
  exact l.same w

def unackedPath (pack : UnackedEvents → c.Log) (a : Invocation) (q : Space) (es : UnackedEvents) :=
  ((unackedSendLog a.b).map Observation.step ++ [.nested .unacked (pack es)]) ++
    (rewindLog a.b q).map Observation.step

theorem callUnacked (e : Loaded load a) (z : UnackedEnv a) (links : SupportsUnacked a z c pack)
    (input : SentInput a.b (original a) q r) (nonapp : q ≠ .application)
    (h : Pending a q 308 (posted a.b (original a) q) s) :
    ∃ es t, UnackedEventsFor a z q r es ∧ Walk a c (unackedPath (c := c) pack a q es) s t ∧
      Updated a t 332 (rewound a.b (original a) q r) := by
  obtain ⟨u,ru,start,held⟩ := unackedSend e z h
  obtain ⟨es,v,report,raw,ev⟩ := start.evidence e z input nonapp
  obtain ⟨t,rt,ret⟩ := rewind e (ev.back e start held) nonapp
  have pc : engine.pc u = some (a.b.child .unacked) := start.pc
  have call : Walk a c [.nested .unacked (pack es)] u v :=
    .call .unacked pc ((links.raw _ _).mpr raw) (links.witnessed _ _ _ _ _ report)
      (fun _ other => unacked_unique raw ((links.raw _ _).mp other))
  exact ⟨es,t,⟨u,v,report⟩,((tracked ru (unackedSendScope e)).append call).append
    (tracked rt (rewindScope e q)),ret⟩

end Quic.OnLossTimer.RISCV64
