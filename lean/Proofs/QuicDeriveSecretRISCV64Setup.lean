import Proofs.QuicDeriveSecretRISCV64Resume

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

def expanded (base : Address) (t : RAMMachine) :=
  put (put (put (stage t (offset base 66)) .nextPC (expandPC base)) .x1 (offset base 66)) .PC (expandPC base)

theorem At.expandCall (h : At p base s t 62) (e : Entry p base s perm) :
    Path base t [observe (offset base 62) 62 t] (expanded base t) := by
  have f := stageFrame h (offset base 66)
  have eq : offset base 62 + (-15294 : BitVec 21).signExtend 64 = expandPC base := rfl
  have al : Sail.BitVec.access (expandPC base) 0 = 0#1 :=
    halfword_aligned_of_toNat _ (by have := e.expandAlign;omega)
  have effect := jump_link (-15294) _ _ (stagePC h (offset base 66)) (read_put _ _ _)
    al (e.controls _ f).1
  exact h.one e site62 (expandPC base) effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem expandedWord {k : Nat} {v : Address} (h : HasWord t k v) (diff : xreg k ≠ .x1) :
    HasWord (expanded base t) k v := by
  simpa only [HasWord,expanded,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ diff,read_put_other _ _ _ _ (noNext k)] using h

structure Ready (p : Placement) (base : Address) (s t u : RAMMachine) : Prop where
  pc : u.regs.get? .PC = some (expandPC base)
  ra : u.regs.get? .x1 = some (offset base 66)
  sp : u.regs.get? .x2 = some (stack s)
  secret : u.regs.get? .x10 = some (pointers s).secret
  label : u.regs.get? .x11 = some (pointers s).label
  length : u.regs.get? .x12 = some (pointers s).length
  ctx : u.regs.get? .x13 = some (tls s+616)
  cnt : u.regs.get? .x14 = some 32
  size : u.regs.get? .x15 = some 32
  dst : u.regs.get? .x16 = some (pointers s).dst
  mem : u.mem = t.mem
  init : Native.Initialized u
  frame : Frame s u (writes p s)

def setupLog (base : Address) := [quiet base 42,quiet base 44,quiet base 46,quiet base 48,
  quiet base 52,quiet base 56,quiet base 60,quiet base 62]

theorem setup (e : Entry p base s perm) (h : Resumed p base s t) (init : Native.Initialized t) :
    ∃ u, Path base t (setupLog base) u ∧ Ready p base s t u := by
  let t1 := set t (offset base 44) 10 ((pointers s).secret)
  have r0 : HasWord t 19 ((pointers s).secret) := by
    exact h.secret
  obtain ⟨p1,a1⟩ := h.pos.move e r0 (valid 19 (by decide)) 10 (valid 10 (by decide)) site42
  let t2 := set t1 (offset base 46) 11 ((pointers s).label)
  have r1 : HasWord t1 20 ((pointers s).label) := by
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact h.label
  obtain ⟨p2,a2⟩ := a1.move e r1 (valid 20 (by decide)) 11 (valid 11 (by decide)) site44
  let t3 := set t2 (offset base 48) 12 ((pointers s).length)
  have r2 : HasWord t2 21 ((pointers s).length) := by
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact h.length
  obtain ⟨p3,a3⟩ := a2.move e r2 (valid 21 (by decide)) 12 (valid 12 (by decide)) site46
  let t4 := set t3 (offset base 52) 13 (tls s+616)
  have r3 : HasWord t3 18 (tls s) := by
    iterate 3 refine HasWord.keep ?_ (by decide)
    exact h.bp
  obtain ⟨p4,a4⟩ := a3.addi e r3 (.inr (valid 18 (by decide))) 13 (valid 13 (by decide)) 616 site48
  rw [show (tls s : Address) + sign_extend (m:=64) (616 : BitVec 12) = (tls s+616 : Address) from rfl] at p4 a4
  let t5 := set t4 (offset base 56) 14 (32)
  obtain ⟨p5,a5⟩ := a4.addi e (zero t4) (.inl rfl) 14 (valid 14 (by decide)) 32 site52
  rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = (32 : Address) from rfl] at p5 a5
  let t6 := set t5 (offset base 60) 15 (32)
  obtain ⟨p6,a6⟩ := a5.addi e (zero t5) (.inl rfl) 15 (valid 15 (by decide)) 32 site56
  rw [show (0 : Address) + sign_extend (m:=64) (32 : BitVec 12) = (32 : Address) from rfl] at p6 a6
  let t7 := set t6 (offset base 62) 16 ((pointers s).dst)
  have r6 : HasWord t6 22 ((pointers s).dst) := by
    iterate 6 refine HasWord.keep ?_ (by decide)
    exact h.dst
  obtain ⟨p7,a7⟩ := a6.move e r6 (valid 22 (by decide)) 16 (valid 16 (by decide)) site60
  have call := a7.expandCall e
  refine ⟨expanded base t7,p1.trans (p2.trans (p3.trans (p4.trans (p5.trans (p6.trans (p7.trans call)))))),
    read_put _ _ _,(read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _),
    ?_,?_,?_,?_,?_,?_,?_,?_,rfl,?_,?_⟩
  · change HasWord (expanded base t7) 2 (stack s)
    refine expandedWord ?_ (by decide)
    iterate 7 refine HasWord.keep ?_ (by decide)
    exact h.sp
  · change HasWord (expanded base t7) 10 ((pointers s).secret)
    refine expandedWord ?_ (by decide)
    iterate 6 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base t7) 11 ((pointers s).label)
    refine expandedWord ?_ (by decide)
    iterate 5 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base t7) 12 ((pointers s).length)
    refine expandedWord ?_ (by decide)
    iterate 4 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base t7) 13 (tls s+616)
    refine expandedWord ?_ (by decide)
    iterate 3 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base t7) 14 (32)
    refine expandedWord ?_ (by decide)
    iterate 2 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base t7) 15 (32)
    refine expandedWord ?_ (by decide)
    iterate 1 refine HasWord.keep ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · change HasWord (expanded base t7) 16 ((pointers s).dst)
    refine expandedWord ?_ (by decide)
    exact wrote _ _ _ _ (by decide)
  · unfold expanded t7 t6 t5 t4 t3 t2 t1 set stage
    repeat apply Native.initialized_put
    exact init
  · exact frame_put (frame_put (frame_put (stageFrame a7 _) .nextPC _ rfl) .x1 _ rfl) .PC _ rfl

end Quic.DeriveSecret.RISCV64
