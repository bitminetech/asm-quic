import Proofs.QuicStreamFreeARM64Detach
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.HeapAlloc (Heap Block)

open Quic.HeapFree (allocatedBlock after)
variable {rx : Bool} {m : Bytes} {off : Nat} {rest : List Nat}

theorem pop_loop (e : Loaded load a) (c : Control a m s) (pc : s.pc = position (buffers a) (.loop rx))
    (head : readLE m (headPos a.input.layout rx) 8 = off)
    (link : readLE m off 8 = StreamDrop.first rest)
    (bounds : 0 < off ∧ off + 8 ≤ a.extent ∧ off % 8 = 0)
    (h : Heap ((detach a.input.layout rx rest).apply m) a.extent)
    {b : Block} (pick : allocatedBlock h off = some b) :
    ∃ t, Runs a (trace (publicKey a.input) (.pop rx off (shape h))) s t ∧
      Control a (after h off) t ∧ t.pc = position (buffers a) (.loop rx) := by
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

end Quic.StreamFree.ARM64
