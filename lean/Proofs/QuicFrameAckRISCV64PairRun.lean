import Proofs.QuicFrameAckRISCV64PairGrant

noncomputable section
namespace Quic.FrameAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline (Region)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView)
open Quic.Put24.Contract (Load)
open Quic.FrameAck.Registered
open Quic.StreamFree.Registered (wordAt submem subvalid subinside)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.Vget (relativeAddress)
open Quic.TPRead (Stores)
open PairCall (stack output)
open Quic.V2.RISCV64 (Guest Grants slot outAt savePhys)

set_option maxRecDepth 50000
set_option maxHeartbeats 600000
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine} {wire : Wire}
  {i n : Nat} {v : Address}

theorem pairReply (e : Loaded l a) (d : PairGrant l a) (h : PairReady a s wire)
    (w : V2.Registered.Matches V2.RISCV64.model ⟨pairGuest a s,pairGrants e d h⟩ t) :
    PairReply .linuxRV a.b (bytes a t) wire (t.regs.get? .x10) := by
  simp only [V2.Registered.Matches,V2.RISCV64.model,h.bytes,PairCall.result] at w
  unfold PairReply
  cases ref : V2.result wire with
  | error c =>
    rw [ref] at w
    exact ⟨w.1,w.2.1⟩
  | ok val =>
    rw [ref] at w
    obtain ⟨status,_,x,y,z⟩ := w
    have g := e.geometry
    have valAt (i j : Nat) (ok : j ≤ 40) (addr : outAt (pairGuest a s) i = arg .linuxRV a.b j) :
        (pairGuest a s).word t (outAt (pairGuest a s) i) = wordAt (bytes a t) (arg .linuxRV a.b j) := by
      rw [addr]
      exact mappedWord (g.argFit ok) rfl
    obtain ⟨left,right⟩ := PairCall.offsets .linuxRV a.b
    rw [valAt 0 24 (by decide) (by change arg .linuxRV a.b 24 + 0 = _;simp)] at x
    rw [valAt 8 32 (by decide) left] at y
    rw [valAt 16 40 (by decide) right] at z
    exact ⟨status,x,y,z⟩

def pairRun (a : Invocation) (s t : RAMMachine) :=
  SetLossTimer.RFC9002.First (V2.RISCV64.advance (pairGuest a s)) (V2.RISCV64.stop (pairGuest a s)) s t

def pairWitness (a : Invocation) (s t : RAMMachine) (es : List Vget.TraceEvent) :=
  ∃ g : Grants (pairGuest a s), V2.Registered.Witness V2.RISCV64.model ⟨pairGuest a s,g⟩ t es

def pairChildren (a : Invocation) (rest : Children RAMMachine) :=
  withPair rest (pairRun a) (pairWitness a)

def pairLog (b : Buffers) (wire : Wire) := V2.RISCV64.plan (PairCall.key .linuxRV b wire)

theorem pairExecute (h : PairReady a s wire) (e : Loaded l a)
    (d : PairGrant l a) (rest : Children RAMMachine)
    {m : Bytes} {xs ys : Slots}
    (bank : Working .linuxRV a.b m (bytes a s) xs ys) (away : PairAway .linuxRV xs) :
    ∃ t, Route engine .linuxRV a.b (decoderChildren a (spaceChildren a (singleChildren a (pairChildren a rest))))
      [.nested .pair (.inr (.inr (.inr (.inl (pairLog a.b wire)))))] s t ∧
      CallFrame a t ∧ t.regs.get? .PC = some (resume a.b .extra) ∧
      V2.RISCV64.ABI (pairGuest a s) t ∧
      PairResult .linuxRV a.b m (bytes a t) xs ys wire (t.regs.get? .x10) ∧
      (pairLog a.b wire).length ≤ 288 := by
  let g := pairGuest a s
  let call : {k : Guest // Grants k} := ⟨g,pairGrants e d h⟩
  obtain ⟨t,es,w⟩ := V2.RISCV64.total call
  change RAMMachine at t
  have obs : es = V2.RISCV64.plan (pairGuest a s).key := w.observed
  rw [h.key e] at obs
  subst es
  have abi : V2.RISCV64.ABI g t := w.abi
  have pc : t.regs.get? .PC = some (resume a.b .extra) := by
    rw [← pairResume e s];exact abi.1
  have run : pairRun a s t := w.first
  have cert : pairWitness a s t (pairLog a.b wire) := ⟨call.property,w⟩
  have unique : ∀ u, pairRun a s u → t = u :=
    fun _ alt => SetLossTimer.RFC9002.First.unique run alt
  obtain ⟨f,present⟩ := V2.RISCV64.returnedFrame call w.first
  have back := pairPlatform e h.frame f
  have frame : CallFrame a t :=
    ⟨back.regs,back.ram,back.retains,fun r mem hr => present r (h.frame.present r mem hr)⟩
  have preserve : PairFrame .linuxRV a.b (bytes a s) (bytes a t) := by
    intro v ns no
    have eq : t.mem[(a.physical v).toNat]? = s.mem[(a.physical v).toNat]? :=
      f.ram _ (pairOutside e s ns no)
    simp [bytes,mappedBytesView,v.isLt,mappedRead,eq]
  exact ⟨t,.call .pair (Call.extra.present .linuxRV) h.pc run cert unique,
    frame,pc,abi,pairOutcome e.geometry bank away preserve (pairReply e d h w.result),w.bound⟩

end Quic.FrameAck.RISCV64
