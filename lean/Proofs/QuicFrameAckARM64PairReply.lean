import Proofs.QuicFrameAckARM64PairInvoke
import Proofs.QuicFrameAckPairOutside
import Proofs.QuicV2ARM64Equal

namespace Quic.FrameAck.ARM64
open Arm64
open Quic.Baseline Quic.FrameAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.Vget (relativeAddress Apart AlignedExtent)
open Quic.TPRead (Stores)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.FrameAck.Registered.PairCall (stack output key site loan)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Arm64.State} {wire : Wire}

open Quic.StreamAdvance.ARM64 (bytes_address)
open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (wordPreserved wordWritten)

theorem pairReply (e : Loaded l a) (h : PairReady a s wire)
    {b : V2.ARM64.Call (pairOS os)} (bs : b.s = s)
    (bk : b.key = key os.profile a.b wire) (data : b.bytes = window .extra wire)
    (res : V2.Registered.Matches (V2.ARM64.model (pairOS os)) b t) :
    PairCall.Outside os.profile a.b s.mem.read8 t.mem.read8 ∧
    PairReply os.profile a.b (bytes t.mem) wire (some (t.readReg64 (.gpr 0))) := by
  have g := e.geometry
  have left (v : Address) (no : ¬ (stack os.profile a.b).Contains v) :
      ∀ i < 144, v ≠ relativeAddress (V2.ARM64.frameBase b.s) i := by
    rw [bs,h.fp]
    have size : 144 ≤ (stack os.profile a.b).size := by change 144 ≤ V2.Registered.frameSize os.profile + os.profile.stack;cases os <;> decide
    exact fun i hi => PairCall.miss (PairCall.stackValid g) no i (by omega)
  obtain ⟨o8,o16⟩ := PairCall.offsets os.profile a.b
  simp only [V2.Registered.Matches,V2.ARM64.model,data,PairCall.result] at res
  unfold PairReply
  cases ref : V2.result wire with
  | error code =>
    rw [ref] at res
    obtain ⟨c,status,frame⟩ := res
    refine ⟨fun v no _ => ?_,c,status⟩
    rw [← bs]
    simp only [Memory.read8,frame v (left v no)]
  | ok val =>
    rw [ref] at res
    obtain ⟨status,m,frame,mem⟩ := res
    rw [show V2.ARM64.entryOut b.s = arg os.profile a.b 24 by rw [bs,h.dest]] at mem
    refine ⟨fun v no out => ?_,status,?_⟩
    · have miss := PairCall.miss (PairCall.outputValid g) out
      rw [mem,Quic.HeapAlloc.ARM64.read8_write64_other _ (arg os.profile a.b 24 + 16) v _ (PairCall.outMiss g out (i := 16) (by decide)),
        Quic.HeapAlloc.ARM64.read8_write64_other _ (arg os.profile a.b 24 + 8) v _ (PairCall.outMiss g out (i := 8) (by decide)),
        Quic.HeapAlloc.ARM64.read8_write64_other _ (arg os.profile a.b 24) v _ (fun j hj => miss j (by change j < 24;omega)),← bs]
      simp only [Memory.read8,frame v (left v no)]
    · rw [o8,o16] at mem
      have a24 := g.argNat (i := 24) (by decide)
      have a32 := g.argNat (i := 32) (by decide)
      have a40 := g.argNat (i := 40) (by decide)
      change PairStores _ _ (Quic.TPWrite.ARM64.bytes t.mem) _
      rw [mem,Quic.TPWrite.ARM64.store8_bytes _ _ _ (g.argFit (i := 40) (by decide)),
        Quic.TPWrite.ARM64.store8_bytes _ _ _ (g.argFit (i := 32) (by decide)),
        Quic.TPWrite.ARM64.store8_bytes _ _ _ (g.argFit (i := 24) (by decide))]
      refine ⟨?_,?_,wordWritten ..⟩
      · rw [wordPreserved _ _ _ _ (by omega),wordPreserved _ _ _ _ (by omega),wordWritten]
      · rw [wordPreserved _ _ _ _ (by omega),wordWritten]

end Quic.FrameAck.ARM64
