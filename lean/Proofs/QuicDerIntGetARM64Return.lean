import Proofs.QuicDerIntGetARM64Body

set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

namespace Quic.DerIntGet.ARM64
open Arm64
open Quic.Baseline (Address)
open Quic.Put24.Contract (Load)

theorem Executes.unique {base a b s t u target}
    (ha : Executes base a s t) (hb : Executes base b s u)
    (ta : t.pc = target) (tb : u.pc = target)
    (na : ∀ e ∈ a, e.pc ≠ target) (nb : ∀ e ∈ b, e.pc ≠ target) :
    a = b ∧ t = u := by
  have tracePC (inst : Instr) (state : State) : (observe inst state).pc = state.pc := by
    cases inst <;> rfl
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
  [event p.entry (4*i), event p.entry (4*(i+1))]

theorem finish (p : Public) (s : State) (i : Nat) (choice : i = 57 ∨ i = 62)
    (pc : s.pc = site p.entry i) (link : r64 s .lr = p.continuation)
    (img : HasImage p.entry s.mem) (live : s.status = .Running) :
    ∃ t, Executes p.entry (finishTrace p i) s t ∧ Frame s t ∧
      t.status = .Running ∧ t.pc = p.continuation ∧ t.mem = s.mem ∧
      r64 t .x0 = (if i = 57 then 0#64 else 1#64) := by
  change s.regs.regs 30#5 = _ at link
  rcases choice with rfl | rfl
  · have ready : BlockReady p.entry [57,58] s := by
      simp [BlockReady, allowed, scalar, pc, img, State.setPC, State.writeReg64]
    obtain ⟨run, f, finalLive⟩ := blockExec ready live
    exact ⟨_, run, f, finalLive, by
      simpa [along, scalar, State.setPC, State.writeReg64, State.readReg64, r64,
        RegFile.read, RegFile.write] using link, rfl, rfl⟩
  · have ready : BlockReady p.entry [62,63] s := by
      simp [BlockReady, allowed, scalar, pc, img, State.setPC, State.writeReg64]
    obtain ⟨run, f, finalLive⟩ := blockExec ready live
    exact ⟨_, run, f, finalLive, by
      simpa [along, scalar, State.setPC, State.writeReg64, State.readReg64, r64,
        RegFile.read, RegFile.write] using link, rfl, rfl⟩

def rejectTrace (p : Public) : List Access :=
  [writeAt p.entry 236 p.next 8, event p.entry 240, event p.entry 244]

theorem reject {os : OS} {l : Load os.profile} {g : Guest} {s : State}
    (h : Loaded os l g) (p := key (os := os) l g.state)
    (same : p = key (os := os) l g.state := by rfl)
    (cap : 8 ≤ g.extents.next) (pc : s.pc = site p.entry 59)
    (next : r64 s .x2 = p.next) (link : r64 s .lr = p.continuation)
    (mem : s.mem = g.state.mem) (live : s.status = .Running) :
    ∃ t, Executes p.entry (rejectTrace p) s t ∧ Frame s t ∧
      t.status = .Running ∧ t.pc = p.continuation ∧ t.mem = nextMem p g.state.mem 0 ∧
      r64 t .x0 = 0 := by
  subst p
  let p := key (os := os) l g.state
  change s.regs.regs 2#5 = p.next at next
  change s.regs.regs 30#5 = p.continuation at link
  change s.pc = site p.entry 59 at pc
  have img : HasImage p.entry s.mem := by rw [mem]; exact h.imageLoaded
  have wr : s.mem.canWrite p.next 8 = true := by rw [mem]; exact h.nextWritable cap
  have img' : HasImage p.entry (s.mem.write64 p.next 0#64) := by
    rw [mem]
    exact ((nextMemFrame h cap 0).mono
      (fun _ ch => Or.inl (contains_mono cap ch) : ∀ a, nextRange p a → OutputRange p g.extents a)).image h
  have a0 (a : Address) : address a 0 = a := address_zero a
  have ready : BlockReady p.entry [59,60,61] s := by
    simp [BlockReady, allowed, scalar, pc, img, img', wr, use, a0, next, r64,
      State.setPC, State.setMem, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  obtain ⟨run, f, finalLive⟩ := blockExec ready live
  have traceEq : blockTrace p.entry [59,60,61] s = rejectTrace p := by
    simp [blockTrace, rejectTrace, observation, scalar, use, a0, next, r64, State.setPC,
      State.setMem, State.writeReg64, State.readReg64, RegFile.read, RegFile.write]
  rw [traceEq] at run
  exact ⟨_, run, f, finalLive, by simpa [along, scalar, State.setPC, State.setMem,
    State.writeReg64, State.readReg64, r64, RegFile.read, RegFile.write] using link,
    by simpa [along, scalar, State.setPC, State.setMem, State.writeReg64, State.readReg64,
      r64, RegFile.read, RegFile.write, use, a0, next, nextMem, mem, p], rfl⟩

end Quic.DerIntGet.ARM64
