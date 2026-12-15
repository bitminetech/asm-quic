import Proofs.QuicV2RISCV64Route

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Quic.SetLossTimer.RFC9002 (Prefix)
open Quic.Vget.RISCV64 (Fetched expectedTrace Context available selectedWidth observeAt)
abbrev Until (g : Guest) := Prefix (advance g) (stop g)
def InLeaf (b : Address) (es : List TraceEvent) := ∀ e ∈ es, (e.1-b).toNat < 60

theorem expectedSites (c : Context) : InLeaf c.base (expectedTrace c) := by
  have short (i : Nat) : (relativeAddress c.base i - c.base).toNat = i % 2^64 := by
    unfold relativeAddress
    rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat]
  unfold expectedTrace
  generalize available c = n
  generalize selectedWidth c = w
  by_cases z : n = 0 <;> by_cases f : w ≤ n.toNat <;>
    simp only [InLeaf,Quic.Vget.path,z,f,eq_self,↓reduceIte,List.forall_mem_append,List.forall_mem_flatMap,
      List.forall_mem_cons,List.forall_mem_nil,List.forall_mem_map,short] <;> simp


theorem offset {i : Nat} (hi : i < 186) : (spot g i-g.base).toNat = i := by
  unfold spot relativeAddress
  rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem notStop (h : Grants g) {i : Nat} (pc : At g m i) (hi : i < 186) : ¬ stop g m := by
  intro eq
  have a : spot g i = g.resume := Option.some.inj (pc.symm.trans eq)
  have away := h.away.1
  rw [← a,offset hi] at away
  omega

end Quic.V2.RISCV64
