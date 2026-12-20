import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64PutArgs

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

def idDoneLog (b : Buffers) : List Event :=
  [⟨address b.entry 120,fetchWidth (address b.entry 120) 120,[]⟩]

theorem idDoneScope (e : Loaded l a) : Scoped .linuxRV a.b (idDoneLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 120)
    (by change 120 + _ ≤ 424;have := (fw 120).2;omega) (fw 120).1 noAccess) ?_
  exact .empty

theorem idDone (e : Loaded l a) {fit : representable a.b.q} (res : PutResult l a fit .streamID s) :
    ∃ t, Path engine .linuxRV a.b (idDoneLog a.b) s t ∧
      Active l a t 124 ∧ Staged a fit .streamOffset t := by
  have h : Active l a s 120 := res.active
  have branch := one_branch e h.pc (lhs := 10) (rhs := 0) (target := 124) (by decide +kernel)
    (inst120 s (e.controls _ h.pc.frame).2.1) .eq 4 0 0 (.inr (validReg _ (by decide))) (.inl rfl)
    res.zero rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have taken : Quic.HeapFree.RISCV64.Condition.eq.holds 0 0 = true := by decide
  simp only [taken,if_true] at branch
  rw [idDoneLog,e.located.entry]
  exact ⟨_,branch.1.path,h.jumpNext branch.2,res.slots,fun _ => res.current⟩

def offsetDoneLog (b : Buffers) : List Event :=
  [⟨address b.entry 134,fetchWidth (address b.entry 134) 134,[]⟩]

theorem offsetDoneScope (e : Loaded l a) : Scoped .linuxRV a.b (offsetDoneLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 134)
    (by change 134 + _ ≤ 424;have := (fw 134).2;omega) (fw 134).1 noAccess) ?_
  exact .empty

theorem offsetDone (e : Loaded l a) {fit : representable a.b.q} (res : PutResult l a fit .streamOffset s) :
    ∃ t, Path engine .linuxRV a.b (offsetDoneLog a.b) s t ∧
      Active l a t 138 ∧ Encoded .linuxRV a.b fit .streamID (bytes a t) ∧
      Encoded .linuxRV a.b fit .streamOffset (bytes a t) := by
  have h : Active l a s 134 := res.active
  have branch := one_branch e h.pc (lhs := 10) (rhs := 0) (target := 138) (by decide +kernel)
    (inst134 s (e.controls _ h.pc.frame).2.1) .eq 4 0 0 (.inr (validReg _ (by decide))) (.inl rfl)
    res.zero rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have taken : Quic.HeapFree.RISCV64.Condition.eq.holds 0 0 = true := by decide
  simp only [taken,if_true] at branch
  rw [offsetDoneLog,e.located.entry]
  exact ⟨_,branch.1.path,h.jumpNext branch.2,res.prior rfl,res.current⟩

end Quic.StreamFrame.RISCV64
