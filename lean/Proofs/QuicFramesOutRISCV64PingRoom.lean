import Proofs.QuicFramesOutRISCV64PingFlags
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


open Quic.StreamFree.Registered (written)
variable {t : RAMMachine}

theorem pingMaskBit (e : Loaded l a) (h : At (a := a) l s 888) :
    Runs a [observe (address l.actualEntry 888) 888 s] s
        (regStep l.actualEntry 888 s 31 8192) ∧
      At (a := a) l (regStep l.actualEntry 888 s 31 8192) 890 := by
  apply one_reg e h (by decide +kernel) (inst888 s (e.controls _ h.frame).2.1)
    (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (.C_LUI (2,r 31))) =
      .UTYPE (2,r 31,.LUI) := rfl
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 31 (validReg _ (by decide)) _]
  rfl

def pingPendingLog (b : Buffers) : List Event :=
  [⟨address b.entry 884,fetchWidth (address b.entry 884) 884,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 888,fetchWidth (address b.entry 888) 888,[]⟩,
   ⟨address b.entry 890,fetchWidth (address b.entry 890) 890,[]⟩,
   ⟨address b.entry 894,fetchWidth (address b.entry 894) 894,[]⟩]

theorem pingPendingScope (e : Loaded l a) : Scoped .linuxRV a.b (pingPendingLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 884)
    (by change 884 + _ ≤ 1012;have := (fw 884).2;omega) (fw 884).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads .linuxRV a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 888)
    (by change 888 + _ ≤ 1012;have := (fw 888).2;omega) (fw 888).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 890)
    (by change 890 + _ ≤ 1012;have := (fw 890).2;omega) (fw 890).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 894)
    (by change 894 + _ ≤ 1012;have := (fw 894).2;omega) (fw 894).1 noAccess) ?_
  exact .empty

theorem pingPending (e : Loaded l a) (h : Active l a s 884 n) {flags : Address}
    (data : guardWord a.b s a = flags) :
    ∃ t, Path engine .linuxRV a.b (pingPendingLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 8192 = 0 then 970 else 898) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,(flagRange e.geometry).2,.inl (flagRange e.geometry).1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst884 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at data
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 884 s 5 (flags)
  change At (a := a) l u1 888 at p1
  have a1 : Active l a u1 888 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨rMask,pMask⟩ := pingMaskBit e p1
  let m := regStep l.actualEntry 888 u1 31 8192
  have am : Active l a m 890 n := a1.regNext pMask (by decide)
  have mask : HasWord m 31 8192 := word_set (validReg _ (by decide)) _
  have keep : HasWord m 5 flags := val1.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_and e pMask (lhs := 5) (rhs := 31) (dst := 5) (by decide +kernel)
    (inst890 m (e.controls _ pMask.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ keep mask rfl
  let u2 := regStep l.actualEntry 890 m 5 (flags &&& 8192)
  change At (a := a) l u2 894 at p2
  have a2 : Active l a u2 894 n := am.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 8192) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 970) (by decide +kernel)
    (inst894 u2 (e.controls _ p2.frame).2.2) .eq 76 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 884,fetchWidth (address l.actualEntry 884) 884,[(.read,a.b.connection+72,8)]⟩,
       ⟨address l.actualEntry 888,fetchWidth (address l.actualEntry 888) 888,[]⟩,
       ⟨address l.actualEntry 890,fetchWidth (address l.actualEntry 890) 890,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 884,fetchWidth (address l.actualEntry 884) 884,
      [(.read,reg s .x9+72,8)]⟩] s u1 at first
    have base : reg s .x9 = a.b.connection := by
      have start : s.regs.get? .x9 = some a.b.connection := h.connection
      simp [reg,start]
    rw [base] at first
    exact first.append (rMask.path.append r1.path)
  have test : Condition.eq.holds (flags &&& 8192) 0 =
      decide (flags &&& 8192 = 0) := by rfl
  simp only [test] at branch
  rw [pingPendingLog,e.located.entry]
  by_cases take : flags &&& 8192 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

def pingRoomLog (b : Buffers) : List Event :=
  [⟨address b.entry 898,fetchWidth (address b.entry 898) 898,[]⟩]

theorem pingRoomScope (e : Loaded l a) : Scoped .linuxRV a.b (pingRoomLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 898)
    (by change 898 + _ ≤ 1012;have := (fw 898).2;omega) (fw 898).1 noAccess) ?_
  exact .empty

theorem pingRoom (e : Loaded l a) (h : Active l a s 898 n) (fit : a.b.start + n ≤ 1184) :
    ∃ t, Path engine .linuxRV a.b (pingRoomLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if 1184 ≤ a.b.start+n then 970 else 902) n := by
  have eq : a.b.limit.toNat ≤ (a.b.atByte n).toNat ↔ 1184 ≤ a.b.start+n := by
    rw [e.geometry.limitNat,e.geometry.atByteNat fit];omega
  have branch := one_bgeu e h.atSite (lhs := 19) (rhs := 20) (target := 970) (by decide +kernel)
    (inst898 s (e.controls _ h.atSite.frame).2.2) 72 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h.cursor h.limit rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  rw [pingRoomLog,e.located.entry]
  simp only [decide_eq_true_eq,eq] at branch
  by_cases empty : 1184 ≤ a.b.start+n
  · simp only [if_pos empty] at branch ⊢
    exact ⟨_,branch.1.path,rfl,h.jumpNext branch.2⟩
  · simp only [if_neg empty] at branch ⊢
    exact ⟨_,branch.1.path,rfl,h.skipNext branch.2⟩

end Quic.FramesOut.RISCV64
