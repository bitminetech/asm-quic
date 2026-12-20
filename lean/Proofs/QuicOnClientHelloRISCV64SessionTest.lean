import Proofs.QuicOnClientHelloRISCV64SessionSites

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def zeroLog (b : Buffers) : List Event :=
  [⟨address b.entry 154,fetchWidth (address b.entry 154) 154,[]⟩]

theorem zeroScope (e : Loaded l a) : Scoped .linuxRV a.b (zeroLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 154)
    (by change 154 + _ ≤ 1482;have := (fw 154).2;omega) (fw 154).1 noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem checkZero (e : Loaded l a) (c : Children RAMMachine) {n : Nat} {xs : Wire}
    (h : SessionLengthAt l a s xs 154) (value : HasWord s 11 (BitVec.ofNat 64 n))
    (bound : n < 256) :
    ∃ t, Route engine .linuxRV a.b c ((zeroLog a.b).map Observation.step) s t ∧
      SessionLengthAt l a t xs (if n = 0 then 158 else 1442) := by
  have eq : BitVec.ofNat 64 n = (0 : Address) ↔ n = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.exit.pc
  have cmp := one_branch e p0 (lhs := 11) (rhs := 0) (target := 1442)
    (by decide +kernel) (inst154 s (e.controls _ p0.frame).2.2) .ne 1288 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) value rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 154) 154 s] =
      zeroLog a.b := by rw [← e.located.entry];rfl
  have path := cmp.1.path
  change Path engine .linuxRV a.b [_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (zeroScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases same : n = 0
  · simp only [if_pos same,if_neg (show ¬ n ≠ 0 from fun bad => bad same)] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,h.exit.sp.skip,h.exit.bank⟩,h.outside,h.tail,
      h.conn.skip,h.limit.skip,h.work.skip,h.tls.skip,h.base.skip,h.key.skip,h.group.skip,h.flags.skip,h.next.skip⟩
  · simp only [if_neg same,if_pos same] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,h.exit.sp.jump,h.exit.bank⟩,h.outside,h.tail,
      h.conn.jump,h.limit.jump,h.work.jump,h.tls.jump,h.base.jump,h.key.jump,h.group.jump,h.flags.jump,h.next.jump⟩

end Quic.OnClientHello.RISCV64
