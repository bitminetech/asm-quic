import Proofs.QuicExpandLabelRISCV64Index

noncomputable section
namespace Quic.ExpandLabel.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.ExpandLabel.Registered
open Quic.HkdfExtract (within atByte Stack)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

variable {i : Nat} {next v : Address}

structure Pushed (p : Placement) (base : Address) (s t : RAMMachine) (i : Nat) : Prop where
  pos : At p base s t (4+2 * i)
  sp : HasWord t 2 (stack s)
  regs : ∀ j < 13, HasWord t (number j) (snapshot s j)
  init : Native.Initialized t
  frame : Frame s t (outer p s)
  slots : Slots p s t i
  secret : HasWord t 10 (pointers s).secret
  label : HasWord t 11 (pointers s).label
  labelLen : HasWord t 12 (pointers s).labelLen
  context : HasWord t 13 (pointers s).context
  contextLen : HasWord t 14 (pointers s).contextLen
  length : HasWord t 15 (pointers s).length
  dst : HasWord t 16 (pointers s).dst

theorem initializedStore (h : Native.Initialized t) :
    Native.Initialized (store p t next a 8 v) := by
  apply Native.initialized_put
  intro r hr hn hs
  rw [patch_regs]
  exact Native.initialized_put h .nextPC next r hr hn hs

theorem slotFrame (e : Entry p base s perm) (hi : i < 74)
    (h : Frame s t (outer p s))
    (full : Frame s (store p t next (slot s i) 8 v) (writes p s)) :
    Frame s (store p t next (slot s i) 8 v) (outer p s) := by
  refine ⟨full.1,?_⟩
  intro idx sep
  refine Eq.trans ?_ (h.2 idx sep)
  apply patch_outside (stage t next) (p.physical (slot s i)) 8 v
  intro j hj eq
  have own := slotOwn p s hi hj
  rw [e.contiguous _ 8 (slotGrant e hi) _ hj] at own
  exact sep (eq.symm ▸ own)

theorem zero (t : RAMMachine) : HasWord t 0 0 := rfl

theorem allocate (e : Entry p base s perm) :
    ∃ t, Path base s [quiet base 0] t ∧ Pushed p base s t 0 := by
  have sp : HasWord s 2 (stackPointer s) := e.sp
  obtain ⟨path,h⟩ := (atEntry e).addi e sp (.inr (valid 2 (by decide))) 2 (valid 2 (by decide)) (-592) site0
  have eq : stackPointer s + sign_extend (m:=64) (-592 : BitVec 12) = stack s := by
    rw [stack,BitVec.sub_eq_add_neg];rfl
  rw [eq] at path h
  refine ⟨_,path,h,wrote _ _ _ _ (by decide),?_,?_,⟨h.frame.1,fun _ _ => rfl⟩,?_,
    (show HasWord s 10 (pointers s).secret from e.secret).keep (by decide),
    (show HasWord s 11 (pointers s).label from e.label).keep (by decide),
    (show HasWord s 12 (pointers s).labelLen from e.labelLen).keep (by decide),
    (show HasWord s 13 (pointers s).context from e.context).keep (by decide),
    (show HasWord s 14 (pointers s).contextLen from e.contextLen).keep (by decide),
    (show HasWord s 15 (pointers s).length from e.length).keep (by decide),
    (show HasWord s 16 (pointers s).dst from e.dst).keep (by decide)⟩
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
    (slotGrant e (by omega)) (slotAligned e (by omega))
  rw [spillObs base h.sp hi] at path
  have pc : 4+2 * i+2 = 4+2 * (i+1) := by omega
  rw [pc] at path pos
  refine ⟨_,path,pos,h.sp.stored,fun j hj => (h.regs j hj).stored,
    initializedStore h.init,slotFrame e (by omega) h.frame pos.frame,?_,h.secret.stored,h.label.stored,h.labelLen.stored,h.context.stored,h.contextLen.stored,h.length.stored,h.dst.stored⟩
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

end Quic.ExpandLabel.RISCV64
