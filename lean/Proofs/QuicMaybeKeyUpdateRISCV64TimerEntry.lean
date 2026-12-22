import Proofs.QuicMaybeKeyUpdateRISCV64Changed
import Proofs.QuicMaybeKeyUpdateRISCV64TimerRun

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (writable Outside Framed Covers)
open Quic.NextRxKeys.RISCV64 (wordRead)
variable {i j k n off : Nat} {v x y : RAMMachine} {z w : Address}

structure Called (p : Placement) (base : Address) (s u v : RAMMachine) : Prop where
  pc : v.regs.get? .PC = some (timerPC base)
  sp : HasWord v 2 (stack s)
  addr : HasWord v 10 (conn s)
  clock : HasWord v 11 (statePtr s+208)
  ra : v.regs.get? .x1 = some (offset base 116)
  mem : v.mem = u.mem
  frame : AccessFrame s v (writes p s)

def timerLog (base : Address) := [quiet base 106,quiet base 108,quiet base 112]

theorem startTimer (e : Entry p base s perm) (h : Changed p base s t u) :
    ∃ v, Path base u (timerLog base) v ∧ Called p base s u v := by
  obtain ⟨first,a⟩ := h.pos.addReg e (zero _) h.owner (.inl rfl) (.inr (valid _ (by decide)))
    10 (valid _ (by decide)) site106
  rw [show (0:Address)+conn s = conn s from BitVec.zero_add _] at a first
  have owner := written a (by decide)
  obtain ⟨mid,b⟩ := a.addi e (carried a h.state (by decide)) (.inr (valid _ (by decide)))
    11 (valid _ (by decide)) 208 site108
  have call := b.invoke (target:=timerPC base) (by have := e.timerAlign;omega) e site112
    (by simp only [timerPC,offset,BitVec.add_assoc];rfl)
  refine ⟨_,first.trans (mid.trans call),⟨read_put _ _ _,
    invokedWord (carried b (carried a h.sp (by decide)) (by decide)) (by decide),
    invokedWord (carried b owner (by decide)) (by decide),
    invokedWord (written b (by decide)) (by decide),
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),rfl,?_⟩⟩
  exact accessPut (accessPut (accessPut (stageFrame b _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl

def timerStack (s : RAMMachine) := stack s-48

theorem timerLoc (e : Entry p base s perm) :
    (timerStack s).toNat = (stackPointer s).toNat-160 := by
  have := e.lower
  rw [timerStack,stack,BitVec.sub_sub,BitVec.toNat_sub];simp;omega

theorem timerFit (e : Entry p base s perm) :
    (timerStack s).toNat+48 ≤ 2^64 := by
  rw [timerLoc e]
  have := e.lower
  have := (stackPointer s).isLt
  omega

theorem timerCover (e : Entry p base s perm) :
    Covers (bottom s) 2096 (timerStack s) 48 := by
  have := e.lower
  have bot : (bottom s).toNat = (stackPointer s).toNat-2096 := by
    rw [bottom,BitVec.toNat_sub];simp;omega
  unfold Covers within
  rw [bot,timerLoc e]
  intros;omega

theorem Called.entry (c : Called p base s u v) (e : Entry p base s perm) (gr : Grants p base s perm) :
    Quic.PhaseStart.RISCV64.Entry (placement p) (timer base s v) := by
  have g := gr.phase v c.frame
  have layout := e.layout
  refine ⟨c.pc,c.addr,c.clock,c.sp,c.ra,stackAlign e,?_,aligned e (off:=116) (by decide),e.timerAlign,g.codeExtent,
    g.ptoLow,⟨layout.connAlign,layout.connection.bound⟩,⟨?_,layout.clockSpan.bound⟩,
    g.contiguous,g.separateWords,g.keptSeparate,?_,?_,?_,g.ptoConn,g.ptoStack,g.platform⟩
  · change 48 ≤ (stack s).toNat
    rw [stackNat e];have := e.lower;omega
  · change (statePtr s+208).toNat % 8 = 0
    rw [layout.locClock];have := layout.stateAlign;omega
  · intro i hi j hj eq
    have w := inside layout.connection.bound hi
    rw [show atByte (conn s) i = atByte (timerStack s) j from eq] at w
    exact layout.connection.apart _ w (timerCover e _ (inside (timerFit e) hj))
  · intro i hi j hj eq
    have w := inside layout.connection.bound hi
    rw [show atByte (conn s) i = atByte (statePtr s+208) j from eq] at w
    exact layout.separate _ w (layout.clockInside (inside layout.clockSpan.bound hj))
  · intro i hi j hj eq
    have w := inside layout.clockSpan.bound hi
    rw [show atByte (statePtr s+208) i = atByte (timerStack s) j from eq] at w
    exact layout.clockSpan.apart _ w (timerCover e _ (inside (timerFit e) hj))

end Quic.MaybeKeyUpdate.RISCV64
