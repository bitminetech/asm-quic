import Proofs.QuicOnClientHelloRISCV64PrefixByte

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

open Quic.TPRead (Wire)
open Quic.OnEE (word_read)

variable {cur mask : Address} {xs : Wire}

def oneMethodLog (b : Buffers) : List Event :=
  [⟨address b.entry 342,fetchWidth (address b.entry 342) 342,[]⟩,
   ⟨address b.entry 344,fetchWidth (address b.entry 344) 344,[]⟩]

theorem oneMethodScope (e : Loaded l a) : Scoped .linuxRV a.b (oneMethodLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 342)
    (by change 342 + _ ≤ 1482;have := (fw 342).2;omega) (fw 342).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 344)
    (by change 344 + _ ≤ 1482;have := (fw 344).2;omega) (fw 344).1 noAccess) ?_
  exact .empty

theorem checkOneMethod (e : Loaded l a) (c : Children RAMMachine) {n : Nat}
    (h : PrefixAt l a s cur mask xs 342) (value : HasWord s 11 (BitVec.ofNat 64 n))
    (bound : n < 256) :
    ∃ t, Route engine .linuxRV a.b c ((oneMethodLog a.b).map Observation.step) s t ∧
      PrefixAt l a t cur mask xs (if n = 1 then 348 else 1418) := by
  have eq : BitVec.ofNat 64 n = (1 : Address) ↔ n = 1 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.exit.pc
  obtain ⟨r0,p1⟩ := one_reg e p0 (n := 5) (by decide +kernel)
    (inst342 s (e.controls _ p0.frame).2.1) (validReg _ (by decide)) 1
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 342 s 5 1
  change At (a := a) l u 344 at p1
  have ref : HasWord u 5 1 := word_set (validReg _ (by decide)) _
  have cmp := one_branch e p1 (lhs := 11) (rhs := 5) (target := 1418)
    (by decide +kernel) (inst344 u (e.controls _ p1.frame).2.2) .ne 1074 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (value.regKeep (by decide)) ref rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 342) 342 s,observe (address l.actualEntry 344) 344 u] =
      oneMethodLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (oneMethodScope e)
  have w2 : HasWord u 2 (a.b.fp .linuxRV) := h.exit.sp.regKeep (by decide)
  have w9 : HasWord u 9 a.b.connection := h.conn.regKeep (by decide)
  have w20 : HasWord u 20 a.b.stop := h.limit.regKeep (by decide)
  have w26 : HasWord u 26 a.b.work := h.work.regKeep (by decide)
  have w18 : HasWord u 18 a.b.tls := h.tls.regKeep (by decide)
  have w25 : HasWord u 25 a.b.stateBase := h.base.regKeep (by decide)
  have w22 : HasWord u 22 0 := h.key.regKeep (by decide)
  have w24 : HasWord u 24 0 := h.group.regKeep (by decide)
  have w21 : HasWord u 21 mask := h.flags.regKeep (by decide)
  have w10 : HasWord u 10 cur := h.next.regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases same : n = 1
  · simp only [if_pos same,if_neg (show ¬ n ≠ 1 from fun bad => bad same)] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.skip,h.exit.bank⟩,h.outside,h.tail,w9.skip,w20.skip,w26.skip,w18.skip,w25.skip,w22.skip,w24.skip,w21.skip,w10.skip⟩
  · simp only [if_neg same,if_pos same] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.jump,h.exit.bank⟩,h.outside,h.tail,w9.jump,w20.jump,w26.jump,w18.jump,w25.jump,w22.jump,w24.jump,w21.jump,w10.jump⟩

def nullMethodLog (b : Buffers) : List Event :=
  [⟨address b.entry 388,fetchWidth (address b.entry 388) 388,[]⟩]

theorem nullMethodScope (e : Loaded l a) : Scoped .linuxRV a.b (nullMethodLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 388)
    (by change 388 + _ ≤ 1482;have := (fw 388).2;omega) (fw 388).1 noAccess) ?_
  exact .empty

theorem checkNullMethod (e : Loaded l a) (c : Children RAMMachine) {n : Nat}
    (h : PrefixAt l a s cur mask xs 388) (value : HasWord s 11 (BitVec.ofNat 64 n))
    (bound : n < 256) :
    ∃ t, Route engine .linuxRV a.b c ((nullMethodLog a.b).map Observation.step) s t ∧
      PrefixAt l a t cur mask xs (if n = 0 then 392 else 1418) := by
  have eq : BitVec.ofNat 64 n = (0 : Address) ↔ n = 0 := by
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  have p0 := h.exit.pc
  have cmp := one_branch e p0 (lhs := 11) (rhs := 0) (target := 1418)
    (by decide +kernel) (inst388 s (e.controls _ p0.frame).2.2) .ne 1030 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) value rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 388) 388 s] =
      nullMethodLog a.b := by rw [← e.located.entry];rfl
  have path := cmp.1.path
  change Path engine .linuxRV a.b [_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (nullMethodScope e)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases same : n = 0
  · simp only [if_pos same,if_neg (show ¬ n ≠ 0 from fun bad => bad same)] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,h.exit.sp.skip,h.exit.bank⟩,h.outside,h.tail,
      h.conn.skip,h.limit.skip,h.work.skip,h.tls.skip,h.base.skip,h.key.skip,h.group.skip,h.flags.skip,h.next.skip⟩
  · simp only [if_neg same,if_pos same] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,h.exit.sp.jump,h.exit.bank⟩,h.outside,h.tail,
      h.conn.jump,h.limit.jump,h.work.jump,h.tls.jump,h.base.jump,h.key.jump,h.group.jump,h.flags.jump,h.next.jump⟩

end Quic.OnClientHello.RISCV64
