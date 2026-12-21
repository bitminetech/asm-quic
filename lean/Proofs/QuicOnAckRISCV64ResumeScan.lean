import Proofs.QuicOnAckRISCV64ThroughGone

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {n : Address}

def resumeScanLog (b : Buffers) : List Event :=
  [⟨address b.entry 454,fetchWidth (address b.entry 454) 454,[]⟩]

theorem resumeScanScope (e : Loaded l a) : Scoped .linuxRV a.b (resumeScanLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 454)
    (by change 454 + _ ≤ 752;have := (fw 454).2;omega) (fw 454).1 noAccess) ?_
  exact .empty


theorem resumeScan (e : Loaded l a) (h : Indexed l a q k m u z n s 454) :
    ∃ t, Path engine .linuxRV a.b (resumeScanLog a.b) s t ∧ Indexed l a q k m u z n t 274 := by
  have act := h.sweep.active
  have p0 := act.atSite
  obtain ⟨mv,pc⟩ := one_jal e p0 (dest := 274) (by decide +kernel)
    (inst454 s (e.controls _ p0.frame).2.1) (-180) rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  let t := jumpStep l.actualEntry 454 s (address l.actualEntry 274)
  have run := mv.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 454,
    fetchWidth (address l.actualEntry 454) 454,[]⟩] s t at run
  rw [← e.located.entry] at run
  refine ⟨t,run,⟨⟨pc,?_,?_,?_,?_,?_,?_,?_⟩,h.sweep.bank,?_,?_⟩,?_⟩
  all_goals apply jump_keeps _ (by decide) (by decide)
  · exact act.sp
  · exact act.arena
  · exact act.ranges
  · exact act.space
  · exact act.count
  · exact act.delay
  · exact act.connection
  · exact h.sweep.batch
  · exact h.sweep.selected
  · exact h.index

end Quic.OnAck.RISCV64
