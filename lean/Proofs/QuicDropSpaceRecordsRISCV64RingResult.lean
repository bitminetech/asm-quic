import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64RingPath

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

open Quic.RingTidy.RISCV64 (Call FullScratch full_with_trace)
def resultData (g : Guest) := tidy (doneData g) g.a.q g.a.r

theorem Last.effects (f : Last g m) (h : Grants g)
    (mem : t.mem = (patchWord (patchWord m (tidyCall g m).headPhysical (tidyCall g m).finalHead)
        (tidyCall g m).countPhysical (tidyCall g m).finalCount).mem)
    (regs : ∀ q, ¬ FullScratch q → t.regs.get? q = m.regs.get? q) :
    Current g (resultData g) t := by
  have bound : g.a.q.connection+2520 ≤ g.extent := h.valid.room
  have start : g.a.q.connection = 1480+2520*g.layout.connectionIndex := h.valid.layout.connectionOffset
  obtain ⟨smallHead,smallCount⟩ := h.valid.nextBounds f.occupied (actualLive g m)
  have fs := (f.update h (i := g.a.q.connection+2208) (by omega) (by omega) smallHead).update
    h (i := g.a.q.connection+2216) (by omega) (by omega) smallCount
  unfold resultData
  rw [Registered.tidyFrom _ (f.surviving h) f.occupied]
  apply fs.transfer
  · obtain ⟨cap,head,n⟩ := f.dimensions h
    have hd : (tidyCall g m).headPhysical = g.phys (outAt g (g.a.q.connection+2208)) :=
      congrArg g.phys (Registered.add _ _ 2208)
    have ct : (tidyCall g m).countPhysical = g.phys (outAt g (g.a.q.connection+2216)) :=
      congrArg g.phys (Registered.add _ _ 2216)
    rw [mem,hd,ct,Call.finalHead,Call.finalCount,cap,head,n]
    rfl
  · intro r k
    unfold writeState
    rw [wordRegs,wordRegs]
    apply regs
    rintro ((rfl|rfl|rfl|rfl|rfl)|rfl|rfl)
    all_goals rcases k with no|inside
    all_goals first | exact no (by decide) | revert inside;decide

theorem Last.returned (f : Last g m) (h : Platform g) :
    ∃ t, Chain g m (tidyTrace g.key) t ∧ Current g (resultData g) t ∧ At g t 214 := by
  let c := tidyCall g m
  have ready := f.fullEntry h
  obtain ⟨_,u,t,_,_,pc,_,regs,mem,pre,scan,post⟩ := full_with_trace c ready
  have path := ringRoute h.toGrants c rfl pre scan post
  have route := Chain.tidy (g := g) c rfl rfl ready pre scan post path
  have obs := f.trace h.toGrants
  change project (Quic.RingTidy.RISCV64.prefixEvents c ++ c.scanEvents ++
    Quic.RingTidy.RISCV64.suffixEvents c) = _ at obs
  rw [obs] at route
  exact ⟨t,route,f.effects h.toGrants mem regs,pc⟩

end Quic.DropSpaceRecords.RISCV64
