import Proofs.QuicAppKeysRISCV64Jump
noncomputable section
namespace Quic.AppKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.AppKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}


def nextLog (base : Address) := [quiet base 86]

theorem nextPath (e : Entry p base s perm) (h : Resident p base s t) (pos : At p base s t 86) :
    ∃ u, Path base t (nextLog base) u ∧ u.mem = t.mem ∧ ReadyNext p base s u := by
  have call := pos.invoke (alignedCalls e).2.2 e site86
    (by simp only [nextPC,offset,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl)
  let u := invoked base (nextPC base) 90 t
  have frame : Frame s u (writes p s) :=
    frame_put (frame_put (frame_put (stageFrame pos _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl
  have resident : Resident p base s u := by
    refine h.move rfl ?_ ?_ ?_ ?_ frame
    · refine invokedWord ?_ (by decide)
      exact h.sp
    · refine invokedWord ?_ (by decide)
      exact h.owner
    · refine invokedWord ?_ (by decide)
      exact h.block
    · unfold u invoked  stage
      repeat apply Native.initialized_put
      exact h.init
  refine ⟨u,call,rfl,⟨resident,
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),by decide,by decide⟩,
    read_put _ _ _,?_⟩
  have owner : Quic.NextRxKeys.RISCV64.conn u = conn s := resident.connEq
  simp only [Quic.NextRxKeys.RISCV64.pointers,owner,Quic.NextRxKeys.RISCV64.tmp,
    Quic.NextRxKeys.RISCV64.stack,resident.spEq]
  rfl

end Quic.AppKeys.RISCV64
