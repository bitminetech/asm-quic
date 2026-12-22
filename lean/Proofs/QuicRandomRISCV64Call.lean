import Proofs.QuicRandomRISCV64Inputs


noncomputable section
namespace Quic.Random.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Random.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z : RAMMachine} {off n i : Nat} {next v : Address}

theorem counterWrite (s : RAMMachine) : writeAt s (counter s) 8 := .inr (.inl ⟨rfl,rfl⟩)

theorem counterSlots (e : Entry p base s perm) (hi : i < 28) :
    rd p (store p t next (counter s) 8 v) (slot s i) = rd p t (slot s i) := by
  apply mapped_agrees
  intro j hj
  apply outside e (counterWrite _)
  intro k hk eq
  apply (e.counterSep k hk).1
  rw [← eq]
  exact slotOwn p s hi hj

structure Ready (p : Placement) (base : Address) (s z t : RAMMachine) : Prop where
  pos : At p base s t 88
  sp : HasWord t 2 (stack s)
  bp : HasWord t 25 (node s)
  cur : HasWord t 18 (reg z .x18)
  rem : HasWord t 19 (reg z .x19)
  init : Native.Initialized t
  slots : Slots p s t
  placed : Placed p s z t 8
  count : rd p t (counter s) = rd p z (counter s) + 1
  dstSame : ∀ i < size s, (view p t).byteAt (offset (dst s) i) = (view p z).byteAt (offset (dst s) i)

theorem advance (e : Entry p base s perm) (h : Stage p base s z t 82 8)
    (cnt : HasWord t 5 (rd p z (counter s))) :
    ∃ u, Path base t [quiet base 82,access base 84 true (counter s)] u ∧ Ready p base s z u := by
  obtain ⟨q,a84⟩ := h.pos.addi e cnt (.inr (valid 5 (by decide))) 5 (valid 5 (by decide)) 1 site82
  have g := h.temp a84
  have addr : node s + sign_extend (m:=64) (256 : BitVec 12) = counter s := by
    rw [counter,key,BitVec.add_assoc];rfl
  obtain ⟨r,a88⟩ := a84.store8 e g.bp (written a84 (by decide)) (.inr (valid 25 (by decide)))
    (.inr (valid 5 (by decide))) _ site84 addr (counterWrite s) (sourceAlign e (i:=4) (by decide))
  have seen : ∀ m, HasWord m 25 (node s) →
      observe (offset base 84) 84 m = access base 84 true (counter s) := by
    intro m bp
    simp only [observe,access,reg25 bp,counter,key,BitVec.add_assoc];rfl
  rw [seen _ g.bp] at r
  refine ⟨_,q.trans r,a88,g.sp.stored,g.bp.stored,g.cur.stored,g.rem.stored,initializedStore g.init,
    ?_,?_,storedWord e (counterWrite _) _,?_⟩
  · intro i hi
    exact (counterSlots e (i:=i) (by omega)).trans (g.slots _ hi)
  · intro i hi
    exact (counterSlots e (i:=14 + i) (by omega)).trans (g.placed _ hi)
  · intro i hi
    refine Eq.trans (outside e (counterWrite s) _ ?_) ?_
    · intro j hj eq
      apply (e.dstSep i hi).2.2
      rw [eq]
      exact ⟨j,hj,rfl⟩
    · exact congrArg (fun x : Option (BitVec 8) => x.getD 0) (g.mem _ (e.dstSep _ hi).1)

structure Entered (p : Placement) (base : Address) (s z t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (shaPC base)
  ret : t.regs.get? .x1 = some (offset base 96)
  arg : t.regs.get? .x10 = some (buf s)
  dest : t.regs.get? .x11 = some (digestPtr s)
  sp : t.regs.get? .x2 = some (stack s)
  init : Native.Initialized t
  frame : Frame s t (writes p s)
  slots : Slots p s t
  packed : Packed (rd p z) (rd p t) (key s) (buf s)
  bp : HasWord t 25 (node s)
  cur : HasWord t 18 (reg z .x18)
  rem : HasWord t 19 (reg z .x19)
  count : rd p t (counter s) = rd p z (counter s) + 1
  dstSame : ∀ i < size s, (view p t).byteAt (offset (dst s) i) = (view p z).byteAt (offset (dst s) i)

theorem packed (h : Placed p s z t 8) :
    Packed (rd p z) (rd p t) (key s) (buf s) := by
  intro i hi
  have eq : offset (buf s) (8 * i) = slot s (14 + i) := by
    change offset (offset (stack s) 112) (8 * i) = _
    rw [plus,slot,show 112+8 * i = 8 * (14 + i) by omega]
  rw [eq]
  exact h i hi

def callLog (base : Address) (s : RAMMachine) :=
  [quiet base 32] ++ (inputLog base s ++ ([quiet base 82,access base 84 true (counter s)] ++
    [quiet base 88,quiet base 90,quiet base 92]))

theorem enter (e : Entry p base s perm) (hd : Head p base s off n z) (positive : 0 < n) :
    ∃ u, Path base z (callLog base s) u ∧ Entered p base s z u := by
  obtain ⟨v,path,f⟩ := start e hd positive
  obtain ⟨w,q,g,cnt⟩ := inputs e f
  obtain ⟨t,a,h⟩ := advance e g cnt
  obtain ⟨move,pos⟩ := h.pos.addi e h.sp (.inr (valid 2 (by decide))) 10 (valid 10 (by decide)) 112 site88
  obtain ⟨move',pos'⟩ := pos.addi e (carried pos h.sp (by decide)) (.inr (valid 2 (by decide)))
    11 (valid 11 (by decide)) 176 site90
  have call := pos'.call e
  refine ⟨_,path.trans (q.trans (a.trans (move.trans (move'.trans call)))),read_put _ _ _,?_,?_,?_,?_,?_,?_,h.slots,packed h.placed,?_,?_,?_,h.count,h.dstSame⟩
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
    exact h.pos.frame
  · change (called _ _).regs.get? .x25 = some _
    simp only [called,stage,read_put_other _ .PC .x25 _ (by decide),
      read_put_other _ .x1 .x25 _ (by decide),read_put_other _ .nextPC .x25 _ (by decide)]
    exact carried pos' (carried pos h.bp (by decide)) (by decide)
  · change (called _ _).regs.get? .x18 = some _
    simp only [called,stage,read_put_other _ .PC .x18 _ (by decide),
      read_put_other _ .x1 .x18 _ (by decide),read_put_other _ .nextPC .x18 _ (by decide)]
    exact carried pos' (carried pos h.cur (by decide)) (by decide)
  · change (called _ _).regs.get? .x19 = some _
    simp only [called,stage,read_put_other _ .PC .x19 _ (by decide),
      read_put_other _ .x1 .x19 _ (by decide),read_put_other _ .nextPC .x19 _ (by decide)]
    exact carried pos' (carried pos h.rem (by decide)) (by decide)

#print axioms enter
end Quic.Random.RISCV64
