import Proofs.QuicReseedRISCV64Inputs


noncomputable section
namespace Quic.Reseed.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Reseed.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


structure Entered (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (shaPC base)
  ret : t.regs.get? .x1 = some (offset base 102)
  arg : t.regs.get? .x10 = some (block s)
  dst : t.regs.get? .x11 = some (key s)
  sp : t.regs.get? .x2 = some (stack s)
  init : Native.Initialized t
  frame : Frame s t (outer p s)
  slots : Slots p s t
  packed : Packed (rd p s) (rd p t) (key s) (entropy s) (block s)

theorem packed (h : Placed p s t 11) :
    Packed (rd p s) (rd p t) (key s) (entropy s) (block s) := by
  intro i hi
  have eq : offset (block s) (8 * i) = slot s (14 + i) := by
    change offset (offset (stack s) 112) (8 * i) = _
    rw [plus,slot,show 112+8 * i = 8 * (14 + i) by omega]
  rw [eq]
  exact h i hi

def pre (base : Address) (s : RAMMachine) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base (stack s))) ++
    (inputLog base s ++ [quiet base 92,quiet base 94,quiet base 98])

theorem enter (e : Entry p base s perm) :
    ∃ u, Path base s (pre base s) u ∧ Entered p base s u := by
  obtain ⟨v,path,f⟩ := pushAll e (Nat.le_refl 13)
  obtain ⟨t,q,h⟩ := inputs e f
  obtain ⟨move,pos⟩ := h.pos.addi e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 112 site92
  obtain ⟨move',pos'⟩ := pos.addi e (carried pos h.bp (by decide)) (.inr (valid 25 (by decide)))
    11 (valid 11 (by decide)) 224 site94
  have call := pos'.call e
  refine ⟨_,path.trans (q.trans (move.trans (move'.trans call))),read_put _ _ _,?_,?_,?_,?_,?_,?_,h.slots,packed h.placed⟩
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · simp only [called,stage,read_put_other _ .PC .x10 _ (by decide),
      read_put_other _ .x1 .x10 _ (by decide),read_put_other _ .nextPC .x10 _ (by decide)]
    exact carried pos' (written pos (by decide)) (by decide)
  · simp only [called,stage,read_put_other _ .PC .x11 _ (by decide),
      read_put_other _ .x1 .x11 _ (by decide),read_put_other _ .nextPC .x11 _ (by decide)]
    exact written pos' (by decide)
  · simp only [called,stage,read_put_other _ .PC .x2 _ (by decide),
      read_put_other _ .x1 .x2 _ (by decide),read_put_other _ .nextPC .x2 _ (by decide)]
    exact carried pos' (carried pos h.sp (by decide)) (by decide)
  · repeat apply Native.initialized_put
    exact h.init
  · unfold called set stage
    repeat (refine frame_put ?_ _ _ ?_; all_goals try rfl)
    exact h.frame

#print axioms enter
end Quic.Reseed.RISCV64
