import Proofs.QuicTPReadRISCV64TokenSites
import Proofs.QuicTPReadToken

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

theorem MarkedAt.tokenError (h : MarkedAt l a s 1054 cur wire q 2)
    (fresh : 2 ∉ q.seen) : AtError l a s :=
  ⟨cur,wire,tokenState q (tokenValue .linuxRV a.b (bytes a s)),
    h.pc,h.sp,h.conn,h.cursor,h.stop,h.seen,
    h.mem.tokenSnapshot fresh⟩

def tokenSizeLog (b : Buffers) : List Event :=
  [⟨address b.entry 624,fetchWidth (address b.entry 624) 624,[]⟩,
   ⟨address b.entry 626,fetchWidth (address b.entry 626) 626,[]⟩]

theorem tokenSizeScope (e : Loaded l a) : Scoped .linuxRV a.b (tokenSizeLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 624)
    (by change 624 + _ ≤ 1088;have := (fw 624).2;omega) (fw 624).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 626)
    (by change 626 + _ ≤ 1088;have := (fw 626).2;omega) (fw 626).1 noAccess) ?_
  exact .empty

theorem tokenSizeCheck (e : Loaded l a) (c : Children RAMMachine)
    (h : MarkedAt l a s 624 cur wire q 2) (args : Payload a s cur id n) :
    ∃ t, Route engine .linuxRV a.b c ((tokenSizeLog a.b).map Observation.step) s t ∧
      MarkedAt l a t (if n.val ≠ 16 then 1054 else 630) cur wire q 2 ∧
      HasWord t 24 (cur + BitVec.ofNat 64 n.val) := by
  obtain ⟨r0,p1⟩ := one_reg e h.pc (n := 5) (by decide +kernel)
    (tokenOpDecode0 s (e.controls _ h.pc.frame).2.1) (validReg _ (by decide)) 16
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let u := regStep l.actualEntry 624 s 5 16
  change At (a := a) l u 626 at p1
  have factor : HasWord u 5 16 := word_set (validReg _ (by decide)) _
  have data : HasWord u 23 (BitVec.ofNat 64 n.val) := args.len.regKeep (by decide)
  have finish : HasWord u 24 (cur + BitVec.ofNat 64 n.val) := args.finish.regKeep (by decide)
  have stage : MarkedAt l a u 626 cur wire q 2 :=
    ⟨p1,h.sp.regKeep (by decide),h.conn.regKeep (by decide),
      h.cursor.regKeep (by decide),h.stop.regKeep (by decide),
      h.seen.regKeep (by decide),h.mem⟩
  have branch := one_branch e stage.pc (lhs := 23) (rhs := 5) (target := 1054)
    (by decide +kernel) (tokenOpDecode1 u (e.controls _ stage.pc.frame).2.2) .ne 428 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) data factor rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 624) 624 s,
      observe (address l.actualEntry 626) 626 u] = tokenSizeLog a.b := by
    rw [← e.located.entry];rfl
  have path := r0.path.append branch.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (tokenSizeScope e)
  have flag : Quic.HeapFree.RISCV64.Condition.holds .ne (BitVec.ofNat 64 n.val) 16 = decide (n.val ≠ 16) := by
    simp only [Quic.HeapFree.RISCV64.Condition.holds,tokenLength]
  rw [flag] at branch run
  by_cases reject : n.val ≠ 16
  · simp only [decide_eq_true_eq,if_pos reject] at branch run ⊢
    exact ⟨_,run,stage.jump branch.2,finish.jump⟩
  · simp only [decide_eq_true_eq,if_neg reject] at branch run ⊢
    exact ⟨_,run,stage.skip branch.2,finish.skip⟩

end Quic.TPRead.RISCV64
