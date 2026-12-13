import Proofs.QuicDerIntGetX86_64Memory
import Proofs.QuicDerIntGetX86_64Prefix

set_option maxHeartbeats 7000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

def observation (s : Cpu) (i : Nat) : Access :=
  if h : i < encodings.length then observe (inst ⟨i, h⟩) s else event s.rip 0

def BlockReady (base : Address) : List Nat → Cpu → Prop
  | [], _ => True
  | i :: is, s =>
    ∃ hi : i < encodings.length, s.rip = address base (offset ⟨i, hi⟩) ∧
      HasImage base s.mem ∧ canonical (s.mem.readSize .q s.regs.rsp) = true ∧
      BlockReady base is (scalar base s i)

def blockTrace : Address → List Nat → Cpu → List Access
  | _, [], _ => []
  | base, i :: is, s => observation s i :: blockTrace base is (scalar base s i)

theorem Frame.refl (s : Cpu) : Frame s s := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem Frame.trans {s t u : Cpu} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  refine ⟨fun r hr => (tu.1 r hr).trans (st.1 r hr),
    tu.2.1.trans st.2.1, tu.2.2.1.trans st.2.2.1, ?_⟩
  have rewrite :
      { {u with regs := t.regs, rip := t.rip, flags := t.flags, mem := t.mem, oracle := t.oracle}
        with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } =
      {u with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle} := rfl
  rw [← rewrite, tu.2.2.2, st.2.2.2]

theorem scalarLive (base : Address) (s : Cpu) (i : Nat) :
    (scalar base s i).ms = s.ms := by
  unfold scalar
  split <;> simp [atPC, branch, write, arithmetic, cmp, logical, unary, store, returned, Cpu.undefBit]
  all_goals split <;> rfl

theorem scalarFrame (base : Address) (s : Cpu) (i : Nat) :
    Frame s (scalar base s i) := by
  unfold scalar
  split <;> simp [Frame, atPC, branch, write, arithmetic, cmp, logical, unary, store,
    returned, Cpu.undefBit, Flags.add, Flags.sub, Flags.inc, Flags.dec, Flags.logic,
    Flags.fromResult]
  all_goals first
    | exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
    | intro r hr; cases r <;> simp_all [Regs.get, Regs.set]
    | split <;> exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem blockExec {base is s} (ready : BlockReady base is s) (live : s.ms = none)
    (code : ∀ n ∈ offsets, canonical (address base n) = true) :
    Executes base (blockTrace base is s) s (along base is s) ∧
    Frame s (along base is s) ∧ (along base is s).ms = none := by
  induction is generalizing s with
  | nil => exact ⟨.stop _, Frame.refl _, live⟩
  | cons i is ih =>
    obtain ⟨hi, pc, img, ret, rest⟩ := ready
    have eq := scalar_step base s ⟨i, hi⟩ pc live code ret
    have frame := scalarFrame base s i
    obtain ⟨run, preserved, after⟩ := ih rest ((scalarLive base s i).trans live)
    rw [← eq] at run
    have all := Executes.next live (fetchImage base s ⟨i, hi⟩ img pc) run
    rw [eq] at all
    exact ⟨by simpa only [blockTrace, observation, dif_pos hi] using all, frame.trans preserved, after⟩

theorem Plan.frame {p is s t} (plan : Plan p is s t) : Frame s t := by
  induction is generalizing s with
  | nil =>
    have eq : s = t := plan
    subst t
    exact Frame.refl _
  | cons i is ih =>
    obtain ⟨_, _, _, _, _, _, tail⟩ := plan
    exact (scalarFrame p.entry s i).trans (ih tail)

theorem codeCanonical {os : OS} {l : Load os.profile} {g : Guest} (h : Loaded os l g) :
    ∀ n ∈ offsets, canonical (address l.actualEntry n) = true := by
  have bounds : ∀ x ∈ offsets, x < 215 := by decide +kernel
  exact fun n hn => h.canonicalAddresses.2.2.2.2.2 n (bounds n hn)

end Quic.DerIntGet.X86_64
