import Proofs.QuicTPReadRISCV64TxLoad

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


def txBranchLog (b : Buffers) : List Event :=
  [⟨address b.entry 1036,fetchWidth (address b.entry 1036) 1036,[]⟩]

theorem txBranchScope (e : Loaded l a) : Scoped .linuxRV a.b (txBranchLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1036)
    (by change 1036 + _ ≤ 1088;have := (fw 1036).2;omega) (fw 1036).1 noAccess) ?_
  exact .empty

def txMoveLog (b : Buffers) : List Event :=
  [⟨address b.entry 1040,fetchWidth (address b.entry 1040) 1040,[]⟩]

theorem txMoveScope (e : Loaded l a) : Scoped .linuxRV a.b (txMoveLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 1040)
    (by change 1040 + _ ≤ 1088;have := (fw 1040).2;omega) (fw 1040).1 noAccess) ?_
  exact .empty


def chooseLimitLog (b : Buffers) (full : Bool) := txBranchLog b ++ if full then [] else txMoveLog b

theorem chooseLimit (e : Loaded l a) (c : Children RAMMachine) (h : CommitAt l a s 1036)
    {x y : Nat} (sx : x < 2^64) (sy : y < 2^64)
    (peer : HasWord s 5 (BitVec.ofNat 64 x)) (old : HasWord s 6 (BitVec.ofNat 64 y)) :
    ∃ t, Route engine .linuxRV a.b c
      ((chooseLimitLog a.b (decide (x ≤ y))).map Observation.step) s t ∧
      CommitAt l a t 1042 ∧ bytes a t = bytes a s ∧ HasWord t 6 (BitVec.ofNat 64 (max y x)) := by
  have branch := one_branch e h.pc (lhs := 6) (rhs := 5) (target := 1042)
    (by decide +kernel) (outputOpDecode33 s (e.controls _ h.pc.frame).2.2) .ge 6 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) old peer rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 1036) 1036 s] = txBranchLog a.b := by
    rw [← e.located.entry];rfl
  have path := branch.1.path
  rw [log] at path
  have run := Route.block (c := c) path (txBranchScope e)
  have cond : Quic.HeapFree.RISCV64.Condition.holds .ge (BitVec.ofNat 64 y) (BitVec.ofNat 64 x) =
      decide (x ≤ y) := by
    simp only [Quic.HeapFree.RISCV64.Condition.holds,BitVec.toNat_ofNat,Nat.mod_eq_of_lt sx,Nat.mod_eq_of_lt sy]
  rw [cond] at branch run
  by_cases le : x ≤ y
  · simp only [decide_eq_true_eq,if_pos le] at branch run
    simp only [chooseLimitLog,decide_eq_true_eq,if_pos le,List.append_nil,Nat.max_eq_left le]
    exact ⟨_,run,⟨branch.2,h.sp.jump,h.conn.jump,h.outside,h.bank⟩,rfl,old.jump⟩
  · simp only [decide_eq_true_eq,if_neg le] at branch run
    let u := skipStep l.actualEntry 1036 s
    have pc : At (a := a) l u 1040 := branch.2
    have lhs : HasWord u 5 (BitVec.ofNat 64 x) := peer.skip
    obtain ⟨r1,p2⟩ := one_add e pc (lhs := 0) (rhs := 5) (dst := 6) (by decide +kernel)
      (outputOpDecode34 u (e.controls _ pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
      (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl lhs rfl
    rw [show (0 : Address)+BitVec.ofNat 64 x = BitVec.ofNat 64 x by simp] at r1 p2
    let t := regStep l.actualEntry 1040 u 6 (BitVec.ofNat 64 x)
    have move : Path engine .linuxRV a.b (txMoveLog a.b) u t := by
      rw [txMoveLog,e.located.entry]
      exact r1.path
    have sp : HasWord u 2 (a.b.fp .linuxRV) := h.sp.skip
    have conn : HasWord u 9 a.b.connection := h.conn.skip
    simp only [chooseLimitLog,decide_eq_true_eq,if_neg le,List.map_append,Nat.max_eq_right (by omega : y ≤ x)]
    exact ⟨t,run.append (.block move (txMoveScope e)),⟨p2,sp.regKeep (by decide),conn.regKeep (by decide),
      h.outside,h.bank⟩,rfl,word_set (validReg _ (by decide)) _⟩

end Quic.TPRead.RISCV64
