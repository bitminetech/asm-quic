import Proofs.QuicFrameAckX86PairReply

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
open Quic.Vget (TraceEvent)
open Quic.HeapAlloc (Bytes)

def pairRun (a : Invocation os) (s t : Cpu) :=
  SetLossTimer.RFC9002.First (V2.X86_64.advance (a.b.child .pair))
    (fun t => t.rip = resume a.b .extra) s t

def pairWitness (a : Invocation os) (s t : Cpu) (es : List TraceEvent) :=
  ∃ b : V2.X86_64.Call (pairOS os), b.s = s ∧ b.l = pairLoad os (a.calls (site os.profile)) ∧
    V2.Registered.Witness (V2.X86_64.model (pairOS os)) b t es

def pairChildren (a : Invocation os) (rest : Children Cpu) :=
  withPair rest (pairRun a) (pairWitness a)

def pairLog (p : Profile) (b : Buffers) (wire : Wire) :=
  V2.X86_64.plan (key p b wire)

theorem PairReady.execute (h : PairReady a s wire) (e : Loaded l a)
    (d : PairGrant l a) (z : SingleGrant a) (rest : Children Cpu)
    {m : Bytes} {xs ys : Slots}
    (bank : Working os.profile a.b m (bytes s.mem) xs ys) (away : PairAway os.profile xs) :
    ∃ t, Route engine os.profile a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest))))
      [.nested .pair (.inr (.inr (.inr (.inl (pairLog os.profile a.b wire)))))] s t ∧
      Framed a t ∧ t.rip = resume a.b .extra ∧ V2.X86_64.ABI s t ∧
      PairResult os.profile a.b m (bytes t.mem) xs ys wire (some t.regs.rax) ∧
      (pairLog os.profile a.b wire).length ≤ 272 := by
  obtain ⟨b,bs,bl,bk,data⟩ := pairInvoke e d z h
  obtain ⟨t,es,w⟩ := V2.X86_64.total (pairOS os) b
  change Cpu at t
  have obs : es = V2.X86_64.plan b.key := w.observed
  rw [bk] at obs
  subst es
  have run : pairRun a s t := by
    have first := w.first
    simp only [V2.Registered.Returned,V2.X86_64.model,bs,bk] at first
    unfold pairRun
    rw [pairReturn a]
    exact first
  have cert : pairWitness a s t (pairLog os.profile a.b wire) := ⟨b,bs,bl,w⟩
  have unique : ∀ u, pairRun a s u → t = u :=
    fun _ alt => SetLossTimer.RFC9002.First.unique run alt
  have abi : V2.X86_64.ABI b.s t := w.abi
  rw [bs] at abi
  obtain ⟨out,reply⟩ := pairReply (t := t) e h bs bk data w.result
  have preserve : PairFrame os.profile a.b (bytes s.mem) (bytes t.mem) := by
    intro v ns no
    change Quic.StreamAdvance.X86_64.bytes t.mem v.toNat = Quic.StreamAdvance.X86_64.bytes s.mem v.toNat
    rw [bytes_address,bytes_address]
    exact congrArg UInt8.ofBitVec (out v ns no)
  have bound : (pairLog os.profile a.b wire).length ≤ V2.Registered.limit (pairOS os).profile := w.bound
  rw [show V2.Registered.limit (pairOS os).profile = 272 by cases os <;> rfl] at bound
  refine ⟨t,.call .pair (Call.extra.present os.profile) (congrArg some h.pc) run cert unique,
    h.frame.extend ?_,run.2,abi,pairOutcome e.geometry bank away preserve reply,bound⟩
  exact out.fixed e.geometry

end Quic.FrameAck.X86_64
