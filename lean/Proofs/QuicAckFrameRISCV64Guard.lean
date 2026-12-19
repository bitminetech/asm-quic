import Proofs.QuicAckFrameRISCV64Header

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}

variable {prev : Interval} {rs : List Interval}
def guardLog (b : Buffers) : List Event :=
  [⟨b.entry + 432,fetchWidth (address b.entry 432) 432,[]⟩]

def nextRange (n : Nat) := if n = 0 then 610 else 436

theorem guardStep (e : Loaded l a) (p173 : At (a := a) l s 432) (q : Accum a x i n bs s)
    (bound : n ≤ 11) :
    ∃ t, Runs a (guardLog a.b) s t ∧ At (a := a) l t (nextRange n) ∧ Accum a x i n bs t := by
  have val : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have eq : BitVec.ofNat 64 n = (0 : Address) ↔ n = 0 := by
    rw [← BitVec.toNat_inj,val];rfl

  have cut := one_branch e p173 (lhs := 21) (rhs := 0) (target := 610) (by decide) .eq 178 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) q.cursor.left rfl rfl
    (pc_relative _ _ (by decide +kernel)) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,eq] at cut
  rw [guardLog,e.located.entry,nextRange]
  split
  next zero =>
    simp only [if_pos zero] at cut
    obtain ⟨r,p⟩ := cut
    exact ⟨_,r,p,q.steady (Steady.refl _).jump (jumpMem a s _ _ _) q.next.jump⟩
  next nz =>
    simp only [if_neg nz] at cut
    obtain ⟨r,p⟩ := cut
    exact ⟨_,r,p,q.steady (Steady.refl _).skip (skipMem a s _ _) q.next.skip⟩

theorem guardScope (e : Loaded l a) :
    Scoped .linuxRV a.b (guardLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 648 := by rfl

  have fw (i : Nat) : 0 < fetchWidth (address a.b.entry i) i ∧ fetchWidth (address a.b.entry i) i ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  unfold guardLog
  refine Scoped.cons (g.observed (d := 432) (w := (fetchWidth (address a.b.entry 432) 432)) (by rw [len];have := (fw 432).2; omega) (fw 432).1 noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.RISCV64
