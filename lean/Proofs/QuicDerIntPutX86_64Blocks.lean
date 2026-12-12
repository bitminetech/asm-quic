import Proofs.QuicDerIntPutX86_64Steps
import Proofs.QuicDerIntPutBaseline

set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntPut.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

abbrev Index := Fin encodings.length

def BlockReady (base : Address) : List Index → Cpu → Prop
  | [], _ => True
  | i :: rest, s =>
    s.rip = address base (offset i) ∧ s.ms = none ∧ HasImage base s.mem ∧
    canonical (s.mem.readSize .q s.regs.rsp) = true ∧
    BlockReady base rest (scalar base s i.val)

def blockEnd (base : Address) : List Index → Cpu → Cpu
  | [], s => s
  | i :: rest, s => blockEnd base rest (scalar base s i.val)

def blockTrace (base : Address) : List Index → Cpu → List Access
  | [], _ => []
  | i :: rest, s => observe (inst i) s :: blockTrace base rest (scalar base s i.val)

theorem executesJoin {base e f s t u} (a : Executes base e s t)
    (b : Executes base f t u) : Executes base (e ++ f) s u := by
  induction a with
  | stop => exact b
  | next live fetched tail ih => exact .next live fetched (ih b)

theorem blockVerified {base is s} (code : ∀ n ∈ offsets, canonical (address base n) = true)
    (ready : BlockReady base is s) :
    Executes base (blockTrace base is s) s (blockEnd base is s) := by
  induction is generalizing s with
  | nil => exact .stop s
  | cons i is ih =>
    obtain ⟨pc, live, img, ret, tail⟩ := ready
    refine .next live (fetchImage base s i img pc) ?_
    rw [scalar_step base s i pc live code ret]
    exact ih tail

theorem codeCanonical {os : OS} {l : Load os.profile} {g : Guest} (h : Loaded os l g) :
    ∀ n ∈ offsets, canonical (address l.actualEntry n) = true := by
  intro n hn
  apply h.canonicalAddresses.2.2.2.2 n
  exact (by decide : ∀ m ∈ offsets, m < image.length) n hn

theorem Frame.refl (s : Cpu) : Frame s s :=
  ⟨fun _ _ _ _ _ _ _ _ => rfl, rfl, rfl, rfl⟩

theorem Frame.trans {s t u : Cpu} (a : Frame s t) (b : Frame t u) : Frame s u := by
  refine ⟨fun r h1 h2 h3 h4 h5 h6 h7 =>
    (b.1 r h1 h2 h3 h4 h5 h6 h7).trans (a.1 r h1 h2 h3 h4 h5 h6 h7),
    b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, ?_⟩
  have x := a.2.2.2
  have y := b.2.2.2
  cases s <;> cases t <;> cases u
  simp_all

theorem scalarFrame (base : Address) (s : Cpu) (i : Index) :
    Frame s (scalar base s i.val) := by
  obtain ⟨i, hi⟩ := i
  change i < 30 at hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [scalar, Frame, atPC, write, arithmetic, cmp, branch, logical, Cpu.undefBit,
      store, returned, Flags.add, Flags.sub, Flags.logic, Flags.fromResult] <;>
    intro r <;> cases r <;> simp [Regs.get, Regs.set, write]

theorem blockFrame {base is s} : Frame s (blockEnd base is s) := by
  induction is generalizing s with
  | nil => exact Frame.refl s
  | cons i is ih => exact (scalarFrame _ _ _).trans ih

end Quic.DerIntPut.X86_64
