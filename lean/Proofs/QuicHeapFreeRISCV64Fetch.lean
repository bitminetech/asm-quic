import Expected.QuicHeapFreeRISCV64
import Proofs.RISCV64LinuxRAM

noncomputable section
namespace Quic.HeapFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Put24.Contract (Load)

theorem site_bound {off : Nat} (h : off ∈ sites) : off < 194 := by
  have checked : ∀ k ∈ sites, k < 194 := by decide +kernel
  exact checked off h

theorem site_even {off : Nat} (h : off ∈ sites) : off % 2 = 0 := by
  have checked : ∀ k ∈ sites, k % 2 = 0 := by decide +kernel
  exact checked off h

theorem fetch_at {load : Load .linuxRV} {a : Invocation} {s : RAMMachine} {off : Nat}
    (entry : LoadedEntry load a) (frame : ResidentFrame a.footprint a.initial s)
    (site : off ∈ sites) (pc : s.regs.get? .PC = some (load.actualEntry + BitVec.ofNat 64 off)) :
    (fetch ()).run s = .ok
      (if isRVC (halfword off) then .F_RVC (halfword off) else .F_Base (imageWord off)) s := by
  let address := load.actualEntry + BitVec.ofNat 64 off
  have even : address.toNat % 2 = 0 := by
    have aligned := entry.alignedPC
    have offAligned := site_even site
    simp only [address, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  obtain ⟨_, compressed, _⟩ := entry.live s frame
  have grant := entry.fetch s frame off site
  simpa only [imageWord] using fetch_from_mapping address (halfword off) (halfword (off+2))
    pc (halfword_aligned_of_toNat address even) compressed ⟨grant.word, grant.low, grant.upper⟩

theorem retire_at {load : Load .linuxRV} {a : Invocation} {s after : RAMMachine} {off : Nat}
    (entry : LoadedEntry load a) (frame : ResidentFrame a.footprint a.initial s)
    (site : off ∈ sites) (pc : s.regs.get? .PC = some (load.actualEntry + BitVec.ofNat 64 off))
    (ins : instruction) (next : Address)
    (decode :
      (if isRVC (halfword off) then encdec_compressed_backwards (halfword off)
        else encdec_backwards (imageWord off)).run s = .ok ins s)
    (effect : (executeLeaf ins).run
      (put s .nextPC (load.actualEntry + BitVec.ofNat 64 off + BitVec.ofNat 64 (instructionWidth off))) =
        .ok (.Retire_Success ()) after)
    (atNext : after.regs.get? .nextPC = some next) :
    retire.run s = .ok true (put after .PC next) := by
  have f := fetch_at entry frame site pc
  cases c : isRVC (halfword off)
  · simp only [c, Bool.false_eq_true, if_false] at f decode
    simp only [instructionWidth, c, Bool.false_eq_true, if_false] at effect
    exact retire_base executeLeaf _ _ _ next pc f decode effect atNext
  · simp only [c, if_true] at f decode
    simp only [instructionWidth, c, if_true] at effect
    exact retire_compressed executeLeaf _ _ _ next pc f decode effect atNext

theorem steps_append {base : Address} {s u t : RAMMachine} {xs ys : List Event}
    (first : Steps base xs s u) (rest : Steps base ys u t) :
    Steps base (xs ++ ys) s t := by
  induction first with
  | nil => exact rest
  | next site pc executed _ ih => exact .next site pc executed (ih rest)

/-- The partial Sail register map can acquire entries on a write. No
    successfully executed instruction removes a previously present entry. -/
def PresentAfter (s t : RAMMachine) : Prop :=
  ∀ r, (s.regs.get? r).isSome → (t.regs.get? r).isSome

theorem PresentAfter.trans {s u t : RAMMachine} (x : PresentAfter s u) (y : PresentAfter u t) :
    PresentAfter s t := fun r h => y r (x r h)

theorem present_put (s : RAMMachine) (r : Register) (v : RegisterType r) :
    PresentAfter s (put s r v) := by
  intro q h
  by_cases eq : q = r
  · subst q;rw [read_put];rfl
  rw [read_put_other _ _ _ _ eq];exact h

theorem patch_regs (s : RAMMachine) (p : Address) (w : Nat) (v : BitVec (8*w)) :
    (patch s p w v).regs = s.regs := by
  have eq (xs : List Nat) (m : RAMMachine) :
      (xs.foldl (fun q i => patchRAM q (p+BitVec.ofNat 64 i)
        ((v >>> (8 * i)).setWidth 8)) m).regs = m.regs := by
    induction xs generalizing m with
    | nil => rfl
    | cons j rest ih => exact ih (patchRAM m _ _)
  exact eq _ _


theorem present_patch (s : RAMMachine) (p : Address) (w : Nat) (v : BitVec (8*w)) :
    PresentAfter s (patch s p w v) := by
  intro q h
  rw [patch_regs];exact h

structure Tracked (base : Address) (es : List Event) (s t : RAMMachine) : Prop where
  steps : Steps base es s t
  present : PresentAfter s t

theorem tracked_append {base : Address} {s u t : RAMMachine} {xs ys : List Event}
    (first : Tracked base xs s u) (rest : Tracked base ys u t) :
    Tracked base (xs ++ ys) s t :=
  ⟨steps_append first.steps rest.steps,first.present.trans rest.present⟩

theorem site_injective {base : Address} {i j : Nat} (hi : i ∈ sites) (hj : j ∈ sites)
    (pc : base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 j) : i = j := by
  have a := congrArg (· - base) pc
  have iBound := site_bound hi
  have jBound := site_bound hj
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at a
  have b := congrArg BitVec.toNat a
  simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt (show j < 2^64 by omega)] using b

theorem first_return_unique {base : Address} {s u t : RAMMachine} {xs ys : List Event}
    (x : Steps base xs s u) (y : Steps base ys s t)
    (h : u.regs.get? .PC = t.regs.get? .PC)
    (outside : ∀ i ∈ sites, u.regs.get? .PC ≠ some (base + BitVec.ofNat 64 i)) :
    xs = ys ∧ u = t := by
  induction x generalizing ys t with
  | nil s =>
    cases y with
    | nil => exact ⟨rfl, rfl⟩
    | next site pc _ _ => exact False.elim (outside _ site pc)
  | @next s v u i xs site pc step rest ih =>
    cases y with
    | nil => exact False.elim (outside _ site (h.trans pc))
    | @next _ w _ j ys site' pc' step' tail =>
      have same := site_injective site site' (Option.some.inj (pc.symm.trans pc'))
      subst j
      have eq : v = w := by
        have same := step.symm.trans step'
        cases same
        rfl
      subst w
      obtain ⟨rfl, rfl⟩ := ih tail h outside
      exact ⟨rfl, rfl⟩

end Quic.HeapFree.RISCV64
