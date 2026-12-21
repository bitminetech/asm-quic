import Proofs.QuicFrameAckX86PairInvoke
import Proofs.QuicFrameAckPairOutside
import Proofs.QuicV2X86_64Equal

namespace Quic.FrameAck.X86_64
open X86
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

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {wire : Wire}

open Quic.StreamAdvance.X86_64 (bytes_address)
open Quic.TPWrite.X86_64 (read_word)
open Quic.StreamFree.Registered (wordPreserved wordWritten)

theorem pairReply (e : Loaded l a) (h : PairReady a s wire)
    {b : V2.X86_64.Call (pairOS os)} (bs : b.s = s)
    (bk : b.key = key os.profile a.b wire) (data : b.bytes = window .extra wire)
    (res : V2.Registered.Matches (V2.X86_64.model (pairOS os)) b t) :
    PairCall.Outside os.profile a.b s.mem.read t.mem.read ∧
    PairReply os.profile a.b (bytes t.mem) wire (some t.regs.rax) := by
  have g := e.geometry
  have left (v : Address) (no : ¬ (stack os.profile a.b).Contains v) :
      ∀ i < 144, v ≠ relativeAddress (V2.X86_64.fp b.key) i := by
    rw [bk,show V2.X86_64.fp (key os.profile a.b wire) = (stack os.profile a.b).base by cases os <;> rfl]
    have size : 144 ≤ (stack os.profile a.b).size := by change 144 ≤ V2.Registered.frameSize os.profile + os.profile.stack;cases os <;> decide
    exact fun i hi => PairCall.miss (PairCall.stackValid g) no i (by omega)
  obtain ⟨o8,o16⟩ := PairCall.offsets os.profile a.b
  simp only [V2.Registered.Matches,V2.X86_64.model,data,PairCall.result] at res
  unfold PairReply
  cases ref : V2.result wire with
  | error code =>
    rw [ref] at res
    obtain ⟨c,status,frame,_⟩ := res
    refine ⟨fun v no _ => ?_,c,status⟩
    rw [← bs]
    exact frame v (left v no) (by simp)
  | ok val =>
    rw [ref] at res
    obtain ⟨status,frame,x,y,z⟩ := res
    refine ⟨fun v no out => ?_,status,?_⟩
    · rw [← bs]
      apply frame v (left v no)
      rw [bk]
      exact PairCall.miss (PairCall.outputValid g) out
    · have addr : b.key.out = arg os.profile a.b 24 := by rw [bk];rfl
      rw [addr] at x y z
      rw [o8] at y
      rw [o16] at z
      rw [read_word _ _ (g.argFit (by decide))] at x y z
      exact ⟨x,y,z⟩

end Quic.FrameAck.X86_64
