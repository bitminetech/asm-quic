import Proofs.QuicAppFramesRISCV64RoomDone
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.HeapFree.RISCV64 (Condition)
variable {n : Nat}

theorem upperBit (e : Loaded l a) (h : At (a := a) l s 154) :
    Runs a [observe (address l.actualEntry 154) 154 s] s
        (regStep l.actualEntry 154 s 31 16384) ∧
      At (a := a) l (regStep l.actualEntry 154 s 31 16384) 156 := by
  apply one_reg e h (by decide +kernel) (inst154 s (e.controls _ h.frame).2.1)
    (validReg _ (by decide)) _ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold executeLeaf
  have enc : Quic.HeapFree.RISCV64.expand (expand (.C_LUI (4,r 31))) =
      .UTYPE (4,r 31,.LUI) := rfl
  rw [enc]
  simp only [execute_UTYPE,run_bind,run_pure]
  erw [xregWrite _ 31 (validReg _ (by decide)) _]
  rfl

def flagResponseLog (b : Buffers) : List Event :=
  [⟨address b.entry 150,fetchWidth (address b.entry 150) 150,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 154,fetchWidth (address b.entry 154) 154,[]⟩,
   ⟨address b.entry 156,fetchWidth (address b.entry 156) 156,[]⟩,
   ⟨address b.entry 160,fetchWidth (address b.entry 160) 160,[]⟩]

theorem flagResponseScope (e : Loaded l a) : Scoped .linuxRV a.b (flagResponseLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 150)
    (by change 150 + _ ≤ 774;have := (fw 150).2;omega) (fw 150).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads .linuxRV a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 154)
    (by change 154 + _ ≤ 774;have := (fw 154).2;omega) (fw 154).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 156)
    (by change 156 + _ ≤ 774;have := (fw 156).2;omega) (fw 156).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 160)
    (by change 160 + _ ≤ 774;have := (fw 160).2;omega) (fw 160).1 noAccess) ?_
  exact .empty

theorem flagResponse (e : Loaded l a) (h : Active l a s 150 n) {flags : Address}
    (data : guardWord a.b s a = flags) :
    ∃ t, Path engine .linuxRV a.b (flagResponseLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 16384 = 0 then 260 else 164) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,(flagRange e.geometry).2,.inl (flagRange e.geometry).1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst150 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at data
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 150 s 5 (flags)
  change At (a := a) l u1 154 at p1
  have a1 : Active l a u1 154 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨rMask,pMask⟩ := upperBit e p1
  let m := regStep l.actualEntry 154 u1 31 16384
  have am : Active l a m 156 n := a1.regNext pMask (by decide)
  have mask : HasWord m 31 16384 := word_set (validReg _ (by decide)) _
  have keep : HasWord m 5 flags := val1.regKeep (by decide)
  obtain ⟨r1,p2⟩ := one_and e pMask (lhs := 5) (rhs := 31) (dst := 5) (by decide +kernel)
    (inst156 m (e.controls _ pMask.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ keep mask rfl
  let u2 := regStep l.actualEntry 156 m 5 (flags &&& 16384)
  change At (a := a) l u2 160 at p2
  have a2 : Active l a u2 160 n := am.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 16384) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 260) (by decide +kernel)
    (inst160 u2 (e.controls _ p2.frame).2.2) .eq 100 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 150,fetchWidth (address l.actualEntry 150) 150,[(.read,a.b.connection+72,8)]⟩,
       ⟨address l.actualEntry 154,fetchWidth (address l.actualEntry 154) 154,[]⟩,
       ⟨address l.actualEntry 156,fetchWidth (address l.actualEntry 156) 156,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 150,fetchWidth (address l.actualEntry 150) 150,
      [(.read,reg s .x9+72,8)]⟩] s u1 at first
    have base : reg s .x9 = a.b.connection := by
      have start : s.regs.get? .x9 = some a.b.connection := h.connection
      simp [reg,start]
    rw [base] at first
    exact first.append (rMask.path.append r1.path)
  have test : Condition.eq.holds (flags &&& 16384) 0 =
      decide (flags &&& 16384 = 0) := by rfl
  simp only [test] at branch
  rw [flagResponseLog,e.located.entry]
  by_cases take : flags &&& 16384 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

end Quic.AppFrames.RISCV64
