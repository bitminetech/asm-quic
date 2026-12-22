import Proofs.QuicDeriveSecretRISCV64Index

noncomputable section
namespace Quic.DeriveSecret.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.DeriveSecret.Registered
open Quic.MessageHash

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
  secret : HasWord t 10 (pointers s).secret
  label : HasWord t 11 (pointers s).label
  length : HasWord t 12 (pointers s).length
  dst : HasWord t 13 (pointers s).dst

theorem initializedStore (h : Native.Initialized t) :
    Native.Initialized (store p t next a 8 v) := by
  apply Native.initialized_put
  intro r hr hn hs
  rw [patch_regs]
  exact Native.initialized_put h .nextPC next r hr hn hs

theorem slotFrame (e : Entry p base s perm) (hi : i < 13)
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
  obtain ⟨path,h⟩ := (atEntry e).addi e sp (.inr (valid 2 (by decide))) 2 (valid 2 (by decide)) (-112) site0
  have eq : stackPointer s + sign_extend (m:=64) (-112 : BitVec 12) = stack s := by
    rw [stack,BitVec.sub_eq_add_neg];rfl
  rw [eq] at path h
  refine ⟨_,path,h,wrote _ _ _ _ (by decide),?_,?_,⟨h.frame.1,fun _ _ => rfl⟩,?_,?_,?_,?_,?_⟩
  · intro j hj
    exact ((hasSaved hj).mpr (initializedSaved e.initialized hj)).keep (numSP hj)
  · apply Native.initialized_put
    apply Native.initialized_put
    exact Native.initialized_put e.initialized _ _
  · intro j hj;omega
  · have val : HasWord s 10 (pointers s).secret := by
      obtain ⟨x,ok⟩ := e.initialized .x10 (by decide) (by decide) (by decide)
      change s.regs.get? .x10 = some ((s.regs.get? .x10).getD 0)
      simp [ok]
    exact val.keep (by decide)
  · have val : HasWord s 11 (pointers s).label := by
      obtain ⟨x,ok⟩ := e.initialized .x11 (by decide) (by decide) (by decide)
      change s.regs.get? .x11 = some ((s.regs.get? .x11).getD 0)
      simp [ok]
    exact val.keep (by decide)
  · have val : HasWord s 12 (pointers s).length := by
      obtain ⟨x,ok⟩ := e.initialized .x12 (by decide) (by decide) (by decide)
      change s.regs.get? .x12 = some ((s.regs.get? .x12).getD 0)
      simp [ok]
    exact val.keep (by decide)
  · have val : HasWord s 13 (pointers s).dst := by
      obtain ⟨x,ok⟩ := e.initialized .x13 (by decide) (by decide) (by decide)
      change s.regs.get? .x13 = some ((s.regs.get? .x13).getD 0)
      simp [ok]
    exact val.keep (by decide)

theorem Pushed.step (h : Pushed p base s t i) (e : Entry p base s perm) (hi : i < 13) :
    ∃ u, Path base t [spillEvent base (stack s) i] u ∧ Pushed p base s u (i+1) := by
  obtain ⟨path,pos⟩ := h.pos.store8 e h.sp (h.regs i hi) (.inr (valid 2 (by decide)))
    (.inr (numValid hi)) _ (spillSite hi) (slotOffset s hi)
    (slotGrant s (by omega)) (slotAligned e (by omega))
  rw [spillObs base h.sp hi] at path
  have pc : 2+2 * i+2 = 2+2 * (i+1) := by omega
  rw [pc] at path pos
  refine ⟨_,path,pos,h.sp.stored,fun j hj => (h.regs j hj).stored,
    initializedStore h.init,slotFrame e (by omega) h.frame pos.frame,?_,h.secret.stored,h.label.stored,h.length.stored,h.dst.stored⟩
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

end Quic.DeriveSecret.RISCV64
