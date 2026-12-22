import Proofs.QuicMessageHashRISCV64Index

noncomputable section
namespace Quic.MessageHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MessageHash.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

variable {i : Nat} {next v : Address}

structure Pushed (p : Placement) (base : Address) (s t : RAMMachine) (i : Nat) : Prop where
  pos : At p base s t (2+2 * i)
  sp : HasWord t 2 (stack s)
  regs : ∀ j < 13, HasWord t (number j) (snapshot s j)
  init : Native.Initialized t
  frame : Frame s t (outer p s)
  slots : Slots p s t i

theorem initializedStore (h : Native.Initialized t) :
    Native.Initialized (store p t next a 8 v) := by
  apply Native.initialized_put
  intro r hr hn hs
  rw [patch_regs]
  exact Native.initialized_put h .nextPC next r hr hn hs

theorem slotFrame (e : Entry p base s perm) (hi : i < 16)
    (h : Frame s t (outer p s))
    (full : Frame s (store p t next (slot s i) 8 v) (writes p s)) :
    Frame s (store p t next (slot s i) 8 v) (outer p s) := by
  refine ⟨full.1,?_⟩
  intro idx sep
  refine Eq.trans ?_ (h.2 idx sep)
  apply patch_outside (stage t next) (p.physical (slot s i)) 8 v
  intro j hj eq
  have own := slotOwn p s hi hj
  rw [e.contiguous _ 8 (slotGrant _ hi) _ hj] at own
  exact sep (eq.symm ▸ own)

theorem zero (t : RAMMachine) : HasWord t 0 0 := rfl

theorem allocate (e : Entry p base s perm) :
    ∃ t, Path base s [quiet base 0] t ∧ Pushed p base s t 0 := by
  have sp : HasWord s 2 (stackPointer s) := e.sp
  obtain ⟨path,h⟩ := (atEntry e).addi e sp (.inr (valid 2 (by decide))) 2 (valid 2 (by decide)) (-128) site0
  have eq : stackPointer s + sign_extend (m:=64) (-128 : BitVec 12) = stack s := by
    rw [stack,BitVec.sub_eq_add_neg];rfl
  rw [eq] at path h
  refine ⟨_,path,h,wrote _ _ _ _ (by decide),?_,?_,⟨h.frame.1,fun _ _ => rfl⟩,?_⟩
  · intro j hj
    exact ((hasSaved hj).mpr (initializedSaved e.initialized hj)).keep (numSP hj)
  · apply Native.initialized_put
    apply Native.initialized_put
    exact Native.initialized_put e.initialized _ _
  · intro j hj;omega

theorem Pushed.step (h : Pushed p base s t i) (e : Entry p base s perm) (hi : i < 13) :
    ∃ u, Path base t [spillEvent base (stack s) i] u ∧ Pushed p base s u (i+1) := by
  obtain ⟨path,pos⟩ := h.pos.store8 e h.sp (h.regs i hi) (.inr (valid 2 (by decide)))
    (.inr (numValid hi)) _ (spillSite hi) (slotOffset s hi)
    (slotGrant s (by omega)) (slotAligned e (by omega))
  rw [spillObs base h.sp hi] at path
  have pc : 2+2 * i+2 = 2+2 * (i+1) := by omega
  rw [pc] at path pos
  refine ⟨_,path,pos,h.sp.stored,fun j hj => (h.regs j hj).stored,
    initializedStore h.init,slotFrame e (by omega) h.frame pos.frame,?_⟩
  exact Slots.push e h.slots hi

theorem pushAll (e : Entry p base s perm) (hi : i ≤ 13) :
    ∃ t, Path base s ([quiet base 0] ++ (List.range i).map (spillEvent base (stack s))) t ∧
      Pushed p base s t i := by
  induction i with
  | zero => exact allocate e
  | succ i ih =>
    obtain ⟨t,path,h⟩ := ih (by omega)
    obtain ⟨u,more,g⟩ := h.step e (by omega)
    rw [List.range_succ,List.map_append,← List.append_assoc]
    exact ⟨u,path.trans more,g⟩

structure Entered (p : Placement) (base : Address) (s t : RAMMachine) : Prop where
  pc : t.regs.get? .PC = some (hashPC base)
  ra : t.regs.get? .x1 = some (offset base 34)
  arg : t.regs.get? .x10 = some (tls s)
  bp : t.regs.get? .x18 = some (tls s)
  sp : t.regs.get? .x2 = some (stack s)
  init : Native.Initialized t
  frame : Frame s t (outer p s)
  slots : Slots p s t 13

def prefixLog (base sp : Address) :=
  ([quiet base 0] ++ (List.range 13).map (spillEvent base sp)) ++ [quiet base 28,quiet base 30]

theorem enter (e : Entry p base s perm) :
    ∃ t, Path base s (prefixLog base (stack s)) t ∧ Entered p base s t := by
  obtain ⟨t,path,h⟩ := pushAll e (Nat.le_refl 13)
  have bp : HasWord t 18 (tls s) := h.regs 3 (by decide)
  obtain ⟨mov,pos⟩ := h.pos.addReg e (zero t) bp (.inl rfl) (.inr (valid 18 (by decide)))
    10 (valid 10 (by decide)) site28
  rw [show (0 : Address) + tls s = tls s from BitVec.zero_add _] at mov pos
  have call := pos.call e
  refine ⟨_,path.trans (mov.trans call),read_put _ _ _,?_,?_,?_,?_,?_,?_,h.slots⟩
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · simp only [called,stage,set,read_put_other _ .PC .x10 _ (by decide),
      read_put_other _ .x1 .x10 _ (by decide),read_put_other _ .nextPC .x10 _ (by decide)]
    exact read_put _ _ _
  · simp only [called,stage,read_put_other _ .PC .x18 _ (by decide),
      read_put_other _ .x1 .x18 _ (by decide),read_put_other _ .nextPC .x18 _ (by decide)]
    exact bp.keep (j:=10) (next:=offset base 30) (v:=tls s) (by decide)
  · simp only [called,stage,read_put_other _ .PC .x2 _ (by decide),
      read_put_other _ .x1 .x2 _ (by decide),read_put_other _ .nextPC .x2 _ (by decide)]
    exact h.sp.keep (j:=10) (next:=offset base 30) (v:=tls s) (by decide)
  · repeat apply Native.initialized_put
    exact h.init
  · unfold called set stage
    repeat (refine frame_put ?_ _ _ ?_; all_goals try rfl)
    exact h.frame

end Quic.MessageHash.RISCV64
