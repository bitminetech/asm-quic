import Proofs.QuicOnAckRISCV64GoneBack
import Proofs.QuicOnAckGoneKey

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {v : Address}
open Quic.StreamFree.Registered (readsImage)

variable {t : RAMMachine}

def GoneShown (b : Buffers) (off : Nat) (m : Bytes) (log : RecordGone.RISCV64.History) :=
  ∃ c : RecordGone.RISCV64.Invocation, ∃ l : Load .linuxRV, ∃ z : RecordGone.RISCV64.Deployment l c, ∃ t,
    RecordGone.RISCV64.buffers c = goneBuffers .linuxRV b ∧
    GoneInput .linuxRV b off m (mappedBytesView c.physical c.initial) ∧ RecordGone.RISCV64.Completed c z log t

theorem AtGone.shown (h : AtGone a m slots v s) (e : Loaded l a)
    {c : RecordGone.RISCV64.Invocation} (ctx : GoneContext a s c)
    {z : RecordGone.RISCV64.Deployment (a.calls (Call.retire.index .linuxRV)) c} {log}
    (done : RecordGone.RISCV64.Completed c z log t) :
    GoneShown a.b v.toNat m log := by
  refine ⟨c,_,z,t,ctx.storage,?_,done⟩
  rw [ctx.initial,ctx.physical]
  exact ⟨h.bank.relative e.geometry,(h.bank.request e.geometry).1⟩

theorem GoneShown.equal {b : Buffers} {off : Nat} {u : Bytes} {left right}
    (h : GoneShown b off m left) (j : GoneShown b off u right)
    (agree : GoneAgrees .linuxRV b off m u) : left = right := by
  obtain ⟨c,_,_,_,cx,key,one⟩ := h
  obtain ⟨d,_,_,_,dx,key',two⟩ := j
  apply one.sameTrace two
  unfold RecordGone.RISCV64.matching
  rw [cx,dx]
  exact agree _ _ key key'

end Quic.OnAck.RISCV64
