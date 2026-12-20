import Proofs.QuicStreamOutResponse
import Proofs.QuicStreamOutStage
import Proofs.QuicStreamOutRISCV64Prefix
import Proofs.QuicStreamOutRISCV64Move

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {m : Bytes} {job : Transfer} {sel : Selector}


open Quic.HeapFree.RISCV64 (Condition)
variable {tag : Address} {ans : StreamFrame.Result}

variable {n : Nat}

def moveTailLog (b : Buffers) : List Event :=
  [⟨address b.entry 704,fetchWidth (address b.entry 704) 704,[]⟩]

theorem moveTailScope (e : Loaded l a) : Scoped .linuxRV a.b (moveTailLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 704)
    (by change 704 + _ ≤ 1040;have := (fw 704).2;omega) (fw 704).1 noAccess) ?_
  exact .empty


theorem moveTail (e : Loaded l a) (src : DataAt l a s 704 (moveHead q n))
    (value : HasNat s 6 ((q.losses.slot 0).first+n))
    (last : HasNat s 7 (q.losses.slot 0).stop) :
    ∃ t, Path engine .linuxRV a.b (moveTailLog a.b) s t ∧
      DataAt l a t (if n < (lossJob q).count then 654 else 708) (moveHead q n) := by
  have h := src.1
  obtain ⟨x,hx,sent⟩ := value
  obtain ⟨y,hy,stop⟩ := last
  have branch := one_bltu e h.atSite (lhs := 6) (rhs := 7) (target := 654) (by decide +kernel)
    (inst704 s (e.controls _ h.atSite.frame).2.2) 8142 x y
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) hx hy rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  rw [moveTailLog,e.located.entry]
  by_cases short : n < (lossJob q).count
  · simp only [sent,stop,decide_eq_true_eq,moveShort,if_pos short] at branch ⊢
    exact ⟨_,branch.1.path,src.step (h.jumpNext branch.2) rfl⟩
  · simp only [sent,stop,decide_eq_true_eq,moveShort,if_neg short] at branch ⊢
    exact ⟨_,branch.1.path,src.step (h.skipNext branch.2) rfl⟩

end Quic.StreamOut.RISCV64
