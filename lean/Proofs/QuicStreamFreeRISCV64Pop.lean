import Proofs.QuicStreamFreeRISCV64Detach
import Expected.QuicStreamFreeRISCV64
import Proofs.QuicHeapFreeRISCV64
import Proofs.RISCV64Resident
import Proofs.QuicStreamFreeRISCV64Fetch

noncomputable section
namespace Quic.StreamFree.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFree.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s : RAMMachine}

open Quic.HeapFree (allocatedBlock after)
variable {rx : Bool} {m : Bytes} {off : Nat} {rest : List Nat}

theorem pop_loop (e : Loaded load a) (c : Control a m s) (pc : s.regs.get? .PC = some (position (buffers a) (.loop rx)))
    (head : readLE m (headPos a.input.layout rx) 8 = off)
    (link : readLE m off 8 = StreamDrop.first rest)
    (bounds : 0 < off ∧ off + 8 ≤ a.extent ∧ off % 8 = 0)
    (h : Heap ((detach a.input.layout rx rest).apply m) a.extent)
    {b : Block} (pick : allocatedBlock h off = some b) :
    ∃ t, Runs a (trace (publicKey a.input) (.pop rx off (shape h))) s t ∧
      Control a (after h off) t ∧ t.regs.get? .PC = some (position (buffers a) (.loop rx)) := by
  have small : off < 2^64 := by
    have bound : (buffers a).state.toNat + a.extent ≤ 2^64 := e.geometry.stateValid
    omega
  have nz : BitVec.ofNat 64 off ≠ 0 := by
    intro eq
    have zero := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at zero
    change off = 0 at zero
    omega
  cases rx
  · obtain ⟨u,run,mid,arg,addr⟩ := send_test e c pc (congrArg (BitVec.ofNat 64) head)
    rw [if_neg nz] at addr
    obtain ⟨v,setup,parked⟩ := send_detach e mid addr arg bounds.2.1 bounds.2.2 link
    obtain ⟨w,release,ready,ret⟩ := execute_release e parked h pick
    obtain ⟨t,back,ctl,dest⟩ := repeat_loop e ready (rx := false) ret
    exact ⟨t,((run.append setup).append release).append back,ctl,dest⟩
  · obtain ⟨u,run,mid,arg,addr⟩ := receive_test e c pc (congrArg (BitVec.ofNat 64) head)
    rw [if_neg nz] at addr
    obtain ⟨v,setup,parked⟩ := receive_detach e mid addr arg bounds.2.1 bounds.2.2 link
    obtain ⟨w,release,ready,ret⟩ := execute_release e parked h pick
    obtain ⟨t,back,ctl,dest⟩ := repeat_loop e ready (rx := true) ret
    exact ⟨t,((run.append setup).append release).append back,ctl,dest⟩

end Quic.StreamFree.RISCV64
