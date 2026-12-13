import Proofs.QuicRecvPNX86LinkCall

namespace Quic.RecvPN.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxRecDepth 12000

theorem spaceAgainstCode {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {p : Address} (space : Fits g.layout.spaceRegion p 8)
    {r : Region} (member : r ∈ codeRegions l) :
    ∀ i < 8, ∀ j < r.size, addr p i ≠ addr r.base j := by
  intro i hi j hj eq
  exact spaceImageApart loaded r member _ (spaceWordIn loaded space hi)
    (eq.symm ▸ (leafPC loaded member hj).1)

theorem spaceAgainstReturn {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {p : Address} (space : Fits g.layout.spaceRegion p 8) :
    ∀ i < 8, ∀ j < 8, addr (frame g.machine) i ≠ addr p j := by
  intro i hi j hj eq
  exact spaceStack loaded _ (spaceWordIn loaded space hj)
    (eq ▸ regionAt (frameValid loaded) (by change i < 96; omega))

theorem countFieldFits {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g) :
    Fits g.layout.spaceRegion (g.layout.space.base + 72) 8 :=
  spaceWordFits loaded (off := 72) (by first | rfl | exact of_decide_eq_true rfl)

theorem rangeFieldFits {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {i : Nat} (active : i < 12) {half : Word} (part : half = 0 ∨ half = 8) :
    Fits g.layout.spaceRegion (g.layout.space.base + 80 + BitVec.ofNat 64 (16*i) + half) 8 := by
  rcases part with rfl | rfl
  · rw [show g.layout.space.base + 80 + BitVec.ofNat 64 (16*i) + (0 : Word) = g.layout.space.base + 80 + BitVec.ofNat 64 (16*i) from BitVec.add_zero _]
    change Fits g.layout.spaceRegion (addr (addr g.layout.space.base 80) (16*i)) 8
    rw [address_add]
    exact spaceWordFits loaded (by change 80 + 16*i + 8 ≤ 496; omega)
  · change Fits g.layout.spaceRegion (addr (addr (addr g.layout.space.base 80) (16*i)) 8) 8
    rw [address_add, address_add]
    exact spaceWordFits loaded (by change 80 + 16*i + 8 + 8 ≤ 496; omega)

namespace Insert
open Quic.RangeInsert.X86_64

theorem entry {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (pc : s.rip = Linked.insertEntry l) (live : s.ms = none) (working : WorkingMem g s.mem)
    (stack : s.regs.rsp = frame g.machine) (space : s.regs.rdi = g.layout.space.base)
    (returnWord : returnAddress s = Linked.addr l.actualEntry 231) :
    CallEntry (Linked.insertEntry l) s := by
  let r := insertRegion l
  have geometry : r ∈ codeRegions l := by simp [r, x86CodeRegions]
  have image : Quic.RecvPN.X86_64.HasImage s.mem (Linked.insertEntry l) Linked.insertX86.bytes := by
    apply workingImage loaded working geometry
    have shape : Linked.insertCode os.profile = Linked.insertX86 := by cases os <;> rfl
    simpa only [shape] using loaded.insertText
  have canonicalAt {i : Nat} (within : i < Linked.insertX86.bytes.length) :
      canonical (Linked.addr (Linked.insertEntry l) i) = true := boundLeafCanonical loaded geometry within
  have field := countFieldFits loaded
  have codeApart {p : Address} (pSpace : Fits g.layout.spaceRegion p 8) : Apart (Linked.insertEntry l) p := by
    intro i hi j hj
    apply spaceAgainstCode loaded pSpace geometry i hi j
    change j < Linked.insertX86.bytes.length

    rw [← insertBytes]
    exact hj
  have stackApart {p : Address} (pSpace : Fits g.layout.spaceRegion p 8) : StackApart s p := by
    intro i hi j hj
    rw [stack]
    exact spaceAgainstReturn loaded pSpace i hi j hj
  refine ⟨(by simpa only [insertBytes] using image), live, pc, canonicalAt (i := 33) (by first | rfl | exact of_decide_eq_true rfl), canonicalAt (i := 39) (by first | rfl | exact of_decide_eq_true rfl), canonicalAt (i := 75) (by first | rfl | exact of_decide_eq_true rfl), canonicalAt (i := 97) (by first | rfl | exact of_decide_eq_true rfl), canonicalAt (i := 100) (by first | rfl | exact of_decide_eq_true rfl),
    returnWord.symm ▸ receiverCanonical loaded (off := 231) (by first | rfl | exact of_decide_eq_true rfl),
    space.symm ▸ codeApart field, space.symm ▸ stackApart field, ?_⟩
  intro i hi half part
  change Apart (Linked.insertEntry l) (rangeAddr s.regs.rdi i + half) ∧
    StackApart s (rangeAddr s.regs.rdi i + half)
  rw [space]
  exact ⟨codeApart (rangeFieldFits loaded hi part), stackApart (rangeFieldFits loaded hi part)⟩

end Insert

namespace Remove
open Quic.RangeRemove.X86_64

theorem entry {os : OS} {l : Load os.profile} {g : Guest} (loaded : Loaded os l g)
    {s : Cpu} (pc : s.rip = Linked.removeEntry l) (live : s.ms = none) (working : WorkingMem g s.mem)
    (stack : s.regs.rsp = frame g.machine) (space : s.regs.rdi = g.layout.space.base)
    (returnWord : returnAddress s = Linked.addr l.actualEntry 167) :
    CallEntry (Linked.removeEntry l) s := by
  let r := removeRegion l
  have geometry : r ∈ codeRegions l := by simp [r, x86CodeRegions]
  have image : Quic.RecvPN.X86_64.HasImage s.mem (Linked.removeEntry l) Linked.removeX86.bytes := by
    apply workingImage loaded working geometry
    have shape : Linked.removeCode os.profile = Linked.removeX86 := by cases os <;> rfl
    simpa only [shape] using loaded.removeText
  have canonicalAt {i : Nat} (within : i < Linked.removeX86.bytes.length) :
      canonical (Linked.addr (Linked.removeEntry l) i) = true := boundLeafCanonical loaded geometry within
  have field := countFieldFits loaded
  have codeApart {p : Address} (pSpace : Fits g.layout.spaceRegion p 8) : Apart (Linked.removeEntry l) p := by
    intro i hi j hj
    apply spaceAgainstCode loaded pSpace geometry i hi j
    change j < Linked.removeX86.bytes.length

    rw [← removeBytes]
    exact hj
  have stackApart {p : Address} (pSpace : Fits g.layout.spaceRegion p 8) : StackApart s p := by
    intro i hi j hj
    rw [stack]
    exact spaceAgainstReturn loaded pSpace i hi j hj
  refine ⟨(by simpa only [removeBytes] using image), live, pc, canonicalAt (i := 22) (by first | rfl | exact of_decide_eq_true rfl), canonicalAt (i := 61) (by first | rfl | exact of_decide_eq_true rfl), canonicalAt (i := 71) (by first | rfl | exact of_decide_eq_true rfl),
    returnWord.symm ▸ receiverCanonical loaded (off := 167) (by first | rfl | exact of_decide_eq_true rfl),
    space.symm ▸ codeApart field, space.symm ▸ stackApart field, ?_⟩
  intro i hi half part
  change Apart (Linked.removeEntry l) (rangeAddr s.regs.rdi i + half) ∧
    StackApart s (rangeAddr s.regs.rdi i + half)
  rw [space]
  exact ⟨codeApart (rangeFieldFits loaded hi part), stackApart (rangeFieldFits loaded hi part)⟩

end Remove

end Quic.RecvPN.X86_64
