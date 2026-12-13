import Proofs.QuicDerIntGetX86_64Body

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntGet.X86_64
open X86
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

theorem Executes.unique {base a b s t u target}
    (ha : Executes base a s t) (hb : Executes base b s u)
    (ta : t.rip = target) (tb : u.rip = target)
    (na : ∀ e ∈ a, e.pc ≠ target) (nb : ∀ e ∈ b, e.pc ≠ target) :
    a = b ∧ t = u := by
  have tracePC (inst : Instr) (state : Cpu) : (observe inst state).pc = state.rip := by
    unfold observe
    split <;> rfl
  induction ha generalizing b u with
  | stop s =>
    cases hb with
    | stop => exact ⟨rfl, rfl⟩
    | @next es _ _ inst _ _ _ =>
      exact False.elim (nb _ (by simp) ((tracePC inst s).trans ta))
  | @next es s t inst live fetch tail ih =>
    cases hb with
    | stop =>
      exact False.elim (na _ (by simp) ((tracePC inst s).trans tb))
    | @next es' _ _ inst' live' fetch' tail' =>
      obtain rfl := Option.some.inj (fetch.symm.trans fetch')
      obtain ⟨rfl, rfl⟩ := ih tail' ta tb (fun e he => na e (by simp [he]))
        (fun e he => nb e (by simp [he]))
      exact ⟨rfl, rfl⟩


def finishTrace (p : Public) (i : Nat) : List Access :=
  [event p.entry offsets[i]!, readAt p.entry offsets[i+1]! p.stack 8]

theorem finish (p : Public) (s : Cpu) (i : Nat) (choice : i = 55 ∨ i = 58 ∨ i = 60)
    (pc : s.rip = instructionSite p.entry i)
    (stack : s.regs.rsp = p.stack) (target : s.mem.readSize .q s.regs.rsp = p.continuation)
    (img : HasImage p.entry s.mem) (live : s.ms = none)
    (code : ∀ n ∈ offsets, canonical (address p.entry n) = true)
    (canonicalTarget : canonical p.continuation = true) :
    ∃ t, Executes p.entry (finishTrace p i) s t ∧ Frame s t ∧ t.ms = none ∧
      t.rip = p.continuation ∧ t.mem = s.mem ∧ t.regs.rsp = p.stack + 8 ∧
      t.regs.rax = (if i = 60 then 1#64 else 0#64) := by
  have ret : canonical (s.mem.readSize .q s.regs.rsp) = true := target ▸ canonicalTarget
  have targetAtStack : s.mem.readSize .q p.stack = p.continuation := by rwa [← stack]
  have ready : BlockReady p.entry [i, i+1] s := by
    rcases choice with rfl | rfl | rfl <;>
      simp [BlockReady, scalar, pc, instructionSite, offset, offsets, encodings, img, ret,
        atPC, write, logical, Regs.set, Cpu.undefBit]
  obtain ⟨run, fr, finalLive⟩ := blockExec ready live code
  rcases choice with rfl | rfl | rfl
  all_goals
    refine ⟨_, ?_, fr, finalLive, ?_, ?_, ?_, ?_⟩
    · simpa [blockTrace, observation, finishTrace, instructionSite, pc, scalar, atPC, write, logical,
        Cpu.undefBit, Regs.get, Regs.set, inst, encodings, offsets, observe, event, readAt, stack] using run
    all_goals
      simp [along, scalar, returned, write, atPC, logical, Cpu.undefBit, Regs.get, Regs.set,
        target, targetAtStack, stack]

def rejectTrace (p : Public) : List Access :=
  [writeAt p.entry 199 p.next 8] ++ finishTrace p 58

theorem reject {os : OS} {l : Load os.profile} {g : Guest} {s : Cpu}
    (h : Loaded os l g) (p := key (os := os) l g.cpu)
    (same : p = key (os := os) l g.cpu := by rfl)
    (cap : 8 ≤ g.extents.next) (pc : s.rip = instructionSite p.entry 57)
    (next : s.regs.rdx = p.next) (stack : s.regs.rsp = p.stack)
    (mem : s.mem = g.cpu.mem) (live : s.ms = none) :
    ∃ t, Executes p.entry (rejectTrace p) s t ∧ Frame s t ∧ t.ms = none ∧
      t.rip = p.continuation ∧ t.mem = nextMem p g.cpu.mem 0 ∧ t.regs.rsp = p.stack + 8 ∧
      t.regs.rax = 0 := by
  subst p
  let p := key (os := os) l g.cpu
  change s.rip = instructionSite p.entry 57 at pc
  change s.regs.rdx = p.next at next
  change s.regs.rsp = p.stack at stack
  have img : HasImage p.entry s.mem := by rw [mem]; exact h.imageLoaded
  have ret : canonical (s.mem.readSize .q s.regs.rsp) = true := by
    rw [mem, stack, show p.stack = g.cpu.regs.rsp from rfl, h.returnWord]
    exact h.canonicalReturn
  have ready : BlockReady p.entry [57] s := ⟨by decide, pc, img, ret, trivial⟩
  obtain ⟨run, frame, after⟩ := blockExec ready live (codeCanonical h)
  let u := along p.entry [57] s
  change Executes p.entry (blockTrace p.entry [57] s) s u at run
  have obs : blockTrace p.entry [57] s = [writeAt p.entry 199 p.next 8] := by
    simp [blockTrace, observation, instructionSite, pc, inst, encodings, offsets, observe,
      Ea.addr, Ea.offset, Regs.get, event, writeAt, next]
  rw [obs] at run
  have stored : u.mem = nextMem p g.cpu.mem 0 := by
    simp [u, along, scalar, atPC, store, nextMem, mem, next]
  have stillStack : u.regs.rsp = p.stack := stack
  have outputFrame : ByteFrame (OutputRange p g.extents) g.cpu.mem (nextMem p g.cpu.mem 0) :=
    (nextMemFrame h cap 0).mono (fun _ ch => Or.inl (contains_mono cap ch))
  have target : u.mem.readSize .q u.regs.rsp = p.continuation := by
    rw [stored, stillStack, show p.stack = g.cpu.regs.rsp from rfl]
    exact outputFrame.stack h
  have finalImg : HasImage p.entry u.mem := by
    rw [stored]
    exact outputFrame.image h
  obtain ⟨t, fin, fr, alive, endPC, cells, stk, status⟩ :=
    finish p u 58 (.inr (.inl rfl)) rfl stillStack target finalImg after (codeCanonical h) h.canonicalReturn
  exact ⟨t, join run fin, frame.trans fr, alive, endPC, cells.trans stored, stk, status⟩

end Quic.DerIntGet.X86_64
