import Proofs.QuicDerSigGetX86_64Steps

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

namespace Quic.DerSigGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.DerIntGet (Access address region)
open Quic.DerIntGet.X86_64 (atPC reg write cmp logical arithmetic branch store returned)
open Quic.Put24.Contract (Load)

def along (base : Address) : List Nat → Cpu → Cpu
  | [], s => s
  | i :: is, s => along base is (scalar base s i)

def BlockReady (base : Address) : List Nat → Cpu → Prop
  | [], _ => True
  | i :: is, s =>
    ∃ hi : i < table.length, s.rip = address base (offset ⟨i, hi⟩) ∧
      HasImage base s.mem ∧ (i = 48 → canonical (s.mem.readSize .q s.regs.rsp) = true) ∧
      BlockReady base is (scalar base s i)

def blockTrace : Address → List Nat → Cpu → List Access
  | _, [], _ => []
  | base, i :: is, s =>
    (if hi : i < table.length then observe (inst ⟨i, hi⟩) s else ⟨s.rip, none, none⟩) ::
      blockTrace base is (scalar base s i)

theorem Frame.refl (s : Cpu) : Frame s s := ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem Frame.trans {s t u : Cpu} (st : Frame s t) (tu : Frame t u) : Frame s u := by
  refine ⟨fun r hr => (tu.1 r hr).trans (st.1 r hr),
    tu.2.1.trans st.2.1, tu.2.2.1.trans st.2.2.1, ?_⟩
  have normalized :
      { {u with regs := t.regs, rip := t.rip, flags := t.flags, mem := t.mem, oracle := t.oracle}
        with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle } =
      {u with regs := s.regs, rip := s.rip, flags := s.flags, mem := s.mem, oracle := s.oracle} := rfl
  rw [← normalized, tu.2.2.2, st.2.2.2]

theorem scalarLive (base : Address) (s : Cpu) (i : Nat) :
    (scalar base s i).ms = s.ms := by
  unfold scalar
  split <;> simp [atPC, branch, write, arithmetic, cmp, logical, store, returned, jumpCall, Cpu.undefBit]
  all_goals split <;> rfl

theorem scalarFrame (base : Address) (s : Cpu) (i : Nat) :
    Frame s (scalar base s i) := by
  unfold scalar
  split <;> simp [Frame, atPC, branch, write, arithmetic, cmp, logical, store,
    returned, jumpCall, Cpu.undefBit, Flags.add, Flags.sub, Flags.logic, Flags.fromResult]
  all_goals first
    | exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩
    | intro r hr; cases r <;> simp_all [Regs.get, Regs.set]
    | split <;> exact ⟨fun _ _ => rfl, rfl, rfl, rfl⟩

theorem blockExec {base integer is s} (ready : BlockReady base is s) (live : s.ms = none)
    (code : ∀ n ∈ offsetsX86_64, canonical (address base n) = true)
    (callee : canonical (base - 224) = true) :
    Executes base integer (blockTrace base is s) s (along base is s) ∧
    Frame s (along base is s) ∧ (along base is s).ms = none := by
  induction is generalizing s with
  | nil => exact ⟨.stop _, Frame.refl _, live⟩
  | cons i is ih =>
    obtain ⟨hi, pc, img, ret, rest⟩ := ready
    have first := executeScalar (integer := integer) img ⟨i, hi⟩ pc live code callee ret
    obtain ⟨run, preserved, after⟩ := ih rest ((scalarLive base s i).trans live)
    exact ⟨by simpa only [blockTrace, dif_pos hi] using append first run,
      (scalarFrame base s i).trans preserved, after⟩

theorem codeCanonical {os : OS} {l : Load os.profile} {g : Invocation} (h : Loaded os l g) :
    (∀ n ∈ offsetsX86_64, canonical (address l.actualEntry n) = true) ∧
    canonical (l.actualEntry - 224) = true := by
  let p := key (os := os) l g.cpu
  have range := h.geometry.valid (region p.entry imageX86_64.length) (by simp [p])
  have inner := h.geometry.valid (region p.integerEntry Quic.DerIntGet.X86_64.image.length) (by simp [p])
  constructor
  · intro n hm
    have lt := (by decide : ∀ n ∈ offsetsX86_64, n < imageX86_64.length) n hm
    exact (h.executable _ (Or.inl (Quic.DerIntGet.contains_of_index _ range lt))).2
  · have entry : integerActual l = l.actualEntry - 224 := by
      rw [actualIntegerDistance h.linked]
      cases os <;> rfl
    have contains := Quic.DerIntGet.contains_of_index _ inner
      (by decide : 0 < Quic.DerIntGet.X86_64.image.length)
    change (region (integerActual l) Quic.DerIntGet.X86_64.image.length).Contains
      (address (integerActual l) 0) at contains
    rw [Quic.DerIntGet.address_zero] at contains
    rw [← entry]
    exact (h.executable _ (Or.inr contains)).2

end Quic.DerSigGet.X86_64
