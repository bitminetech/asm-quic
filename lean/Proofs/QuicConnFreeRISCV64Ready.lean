import Proofs.QuicConnFreeRISCV64Issue
import Expected.QuicConnFreeRISCV64Complete
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicConnFreeRISCV64Fetch

noncomputable section
namespace Quic.ConnFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}
variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

open Quic.HeapFree (allocatedBlock after)

def KeptRing (a : Invocation) (s : RAMMachine) : Prop :=
  HasWord s 20 (BitVec.ofNat 64 a.input.fields.ring)

def LoopRegs (a : Invocation) (s : RAMMachine) : Prop :=
  HasWord s 19 0 ∧ KeptRing a s

def Cursor (a : Invocation) (s : RAMMachine) (i : Nat) : Prop :=
  HasWord s 18 (ptr (buffers a) (a.input.layout.space i)) ∧
  HasWord s 19 (BitVec.ofNat 64 (3 - i)) ∧ KeptRing a s

def Ring (a : Invocation) (s : RAMMachine) : Prop :=
  HasWord s 20 (BitVec.ofNat 64 a.input.fields.ring) ∧ a.input.fields.ring < 2^64

def Locals (a : Invocation) (s : RAMMachine) : Phase → Prop
  | .tx i | .rx i | .clear i => Cursor a s i
  | .history => Ring a s ∧ HasWord s 10 (BitVec.ofNat 64 a.input.fields.history) ∧
      a.input.fields.history < 2^64
  | .ring => Ring a s
  | .token | .spaces => KeptRing a s
  | .head => LoopRegs a s
  | .loop j => HasWord s 18 (BitVec.ofNat 64 j) ∧ j < 2^64 ∧ LoopRegs a s
  | _ => True

structure Ready (a : Invocation) (ph : Phase) (m : Bytes) (s : RAMMachine) : Prop where
  control : Control a m s
  pc : s.regs.get? .PC = some (position (buffers a) (ph))
  locals : Locals a s ph

theorem release (e : Loaded load a) {ph next : Phase} {site : Site}
    (c : Ready a ph m s) (h : Heap m a.extent)
    (arg : Argument a.input.layout a.input.fields m ph site i off next)
    (valid : off = 0 ∨ ∃ b, allocatedBlock h off = some b) :
    ∃ t, Runs a (callLog (buffers a) a.input.layout i site ++
        heapLog (heapArgs (buffers a) site) off (shape h)) s t ∧ Ready a next (after h off) t := by
  cases arg with
  | tls read =>
    obtain ⟨u,call,invoked,x,y,z⟩ := issue_tls e c.control c.pc read
    obtain ⟨t,run,ctl,pc,x',y',z'⟩ := execute_release e invoked h valid
    refine ⟨t,call.append run,ctl,pc,?_⟩
    trivial
  | history =>
    obtain ⟨u,call,invoked,x,y,z⟩ := issue_history e c.control c.pc c.locals.2.1 c.locals.2.2
    obtain ⟨t,run,ctl,pc,x',y',z'⟩ := execute_release e invoked h valid
    refine ⟨t,call.append run,ctl,pc,?_⟩
    exact ⟨by change t.regs.get? .x20 = some _; rw [z',z]; exact c.locals.1.1,c.locals.1.2⟩
  | ring =>
    obtain ⟨u,call,invoked,x,y,z⟩ := issue_ring e c.control c.pc c.locals.1 c.locals.2
    obtain ⟨t,run,ctl,pc,x',y',z'⟩ := execute_release e invoked h valid
    refine ⟨t,call.append run,ctl,pc,?_⟩
    change t.regs.get? .x20 = some _
    rw [z',z]; exact c.locals.1
  | token read =>
    obtain ⟨u,call,invoked,x,y,z⟩ := issue_token e c.control c.pc read
    obtain ⟨t,run,ctl,pc,x',y',z'⟩ := execute_release e invoked h valid
    refine ⟨t,call.append run,ctl,pc,?_⟩
    change t.regs.get? .x20 = some _
    rw [z',z]; exact c.locals
  | tx ok read =>
    obtain ⟨u,call,invoked,x,y,z⟩ := issue_tx e c.control c.pc ok c.locals.1 read
    obtain ⟨t,run,ctl,pc,x',y',z'⟩ := execute_release e invoked h valid
    refine ⟨t,call.append run,ctl,pc,?_⟩
    constructor
    · change t.regs.get? .x18 = some _
      rw [x',x]; exact c.locals.1
    · constructor
      · change t.regs.get? .x19 = some _
        rw [y',y]; exact c.locals.2.1
      · change t.regs.get? .x20 = some _
        rw [z',z]; exact c.locals.2.2
  | rx ok read =>
    obtain ⟨u,call,invoked,x,y,z⟩ := issue_rx e c.control c.pc ok c.locals.1 read
    obtain ⟨t,run,ctl,pc,x',y',z'⟩ := execute_release e invoked h valid
    refine ⟨t,call.append run,ctl,pc,?_⟩
    constructor
    · change t.regs.get? .x18 = some _
      rw [x',x]; exact c.locals.1
    · constructor
      · change t.regs.get? .x19 = some _
        rw [y',y]; exact c.locals.2.1
      · change t.regs.get? .x20 = some _
        rw [z',z]; exact c.locals.2.2

end Quic.ConnFree.RISCV64
