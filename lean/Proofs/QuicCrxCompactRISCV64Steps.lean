import Proofs.QuicCrxCompactRISCV64Fetch
import Proofs.QuicCrxCompactSlotView

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load Event)

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

abbrev At (base : Word) (m : RAMMachine) (i : Nat) : Prop :=
  m.regs.get? .PC = some (offset base i)

abbrev Framed (s : Guest) (m : RAMMachine) : Prop :=
  ProtectedFrame s.footprint s.machine m

abbrev Holds (m : RAMMachine) (rg : Register) (v : RegisterType rg) : Prop :=
  m.regs.get? rg = some v

def plain (b : Word) (i : Nat) : Observation :=
  ⟨⟨.fetch, offset b i, 4⟩, [], []⟩

def readAt (b : Word) (i : Nat) (p : Word) (n : Nat) : Observation :=
  ⟨⟨.fetch, offset b i, 4⟩, [⟨.read, p, n⟩], []⟩

def writeAt (b : Word) (i : Nat) (p : Word) (n : Nat) : Observation :=
  ⟨⟨.fetch, offset b i, 4⟩, [⟨.write, p, n⟩], []⟩

def staged (b : Word) (m : RAMMachine) (i : Nat) : RAMMachine :=
  put m .nextPC (offset b (i+4))

def retired (q : RAMMachine) (pc : Word) : RAMMachine := put q .PC pc

def withMachine (s : Guest) (m : RAMMachine) : Guest := {s with machine := m}

abbrev Executes (l : Load .linuxRV) (s : Guest) (trace : List Observation) (m q : RAMMachine) :=
  Chain (step (resume l)) (withMachine s m) trace (withMachine s q)

theorem bodyAway {l : Load .linuxRV} {s : Guest} (entry : Entered machine l s) (i : Nat) (hi : i ∈ offsets) :
    offset l.actualEntry i ≠ resume l := by
  let k := key l s
  let code := codeLoan (linkedImage .linuxRV) k
  have geo : Geometry .linuxRV (linkedImage .linuxRV) k := entry.2.1
  have valid := geo.readValid code (by simp [code, reads])
  have lim := (offsetBound i hi).1
  have present : code.Contains (offset l.actualEntry i) :=
    fitContains (offsetFits code valid i 1 (by change i+1 ≤ 316; omega) (by decide) .fetch)
  intro equal
  apply geo.resumeSeparate
  change code.Contains (resume l)
  rw [← equal]
  exact present

theorem stepOne {l : Load .linuxRV} {s : Guest} (entry : Entered machine l s)
    {m q : RAMMachine} (fr : Framed s m) (i : Nat) (site : i ∈ offsets)
    (pc : At l.actualEntry m i)
    (ins : instruction) (dec : decodedAt i = ins)
    (next : Word) (event : Observation)
    (obs : (observe ins).run m = .ok event m)
    (effect : (execute ins).run (staged l.actualEntry m i) = .ok (.Retire_Success ()) q)
    (atNext : q.regs.get? .nextPC = some next) :
    Executes l s [event] m (retired q next) := by
  have decoded := decodeFetched entry.1 fr i site pc
  rw [dec] at decoded
  have ret : (retireDecoded execute 4 ins).run m = .ok true (retired q next) := by
    apply retire_decoded execute 4 ins _ next pc _ atNext
    rw [← show offset l.actualEntry (i+4) = offset l.actualEntry i + 4#64 by rw [← offsetAdd]; rfl]
    exact effect
  have run : fetchedStep.run m = .ok (some event) (retired q next) := by
    simp only [fetchedStep, run_bind, decoded, obs, ret, if_true, run_pure]
  refine .next (t := withMachine s (retired q next)) ⟨?_, run, rfl⟩ (.nil _)
  change m.regs.get? .PC ≠ some (resume l)
  rw [pc]
  exact fun h => bodyAway entry i site (Option.some.inj h)

theorem readStaged {b : Word} {m : RAMMachine} {i} {rg : Register} {v : RegisterType rg}
    (h : Holds m rg v) (away : rg ≠ .nextPC) : Holds (staged b m i) rg v :=
  (read_put_other _ _ _ _ away).trans h

theorem afterStaging {s : Guest} {b : Word} {m : RAMMachine} {i : Nat}
    (h : Framed s m) : Framed s (staged b m i) :=
  frame_trans h (frame_put _ _ .nextPC _ (by simp [ScratchRegister]))

theorem stagedPC {m : RAMMachine} {b : Word} {i : Nat} (pc : At b m i) :
    At b (staged b m i) i := readStaged pc (by decide)

structure Updated (s : Guest) (base : Word) (m t : RAMMachine) (i : Nat)
    (rg : Register) (v : RegisterType rg) : Prop where
  frame : Framed s t
  pc : At base t i
  value : Holds t rg v
  mem : t.mem = m.mem
  kept : ∀ k, k ≠ .nextPC → k ≠ .PC → k ≠ rg → t.regs.get? k = m.regs.get? k

theorem Updated.keep {s : Guest} {base : Word} {m t : RAMMachine} {i : Nat}
    {rg k : Register} {v : RegisterType rg} {w : RegisterType k}
    (u : Updated s base m t i rg v) (h : Holds m k w)
    (hn : k ≠ .nextPC) (hp : k ≠ .PC) (hr : k ≠ rg) : Holds t k w :=
  (u.kept k hn hp hr).trans h

theorem afterUpdate {s : Guest} {b : Word} {m : RAMMachine} {i : Nat}
    (h : Framed s m) (rg : Register) (v : RegisterType rg) (hp : rg ≠ .PC)
    (sc : ScratchRegister rg) :
    Updated s b m (retired (put (staged b m i) rg v) (offset b (i+4))) (i+4) rg v := by
  have mid := frame_trans (afterStaging (b := b) (i := i) h) (frame_put _ _ rg v sc)
  refine ⟨frame_trans mid (frame_put _ _ .PC _ (by simp [ScratchRegister])), read_put _ _ _, ?_, rfl, ?_⟩
  · exact (read_put_other _ _ _ _ hp).trans (read_put _ _ _)
  · intro k hn hp hr
    exact (read_put_other _ _ _ _ hp).trans
      ((read_put_other _ _ _ _ hr).trans (read_put_other _ _ _ _ hn))

def plainInstruction : instruction → Bool
  | .LOAD _ | .STORE _ => false
  | _ => true

theorem observePlain {m : RAMMachine} {base : Word} {i : Nat}
    (pc : At base m i) (ins : instruction) (plainIns : plainInstruction ins = true) :
    (observe ins).run m = .ok (plain base i) m := by
  have atPC : (get_arch_pc ()).run m = .ok (offset base i) m := run_read _ _ _ pc
  cases ins <;> simp_all [plainInstruction, observe, run_bind, run_map, run_pure, plain]

theorem aluStep {l : Load .linuxRV} {s : Guest} (entry : Entered machine l s)
    {m : RAMMachine} (fr : Framed s m) {i : Nat}
    (pc : At l.actualEntry m i) (site : i ∈ offsets)
    (ins : instruction) (dec : decodedAt i = ins) (plainIns : plainInstruction ins = true)
    (rg : Register) (v : RegisterType rg) (hn : Register.nextPC ≠ rg) (hp : rg ≠ .PC)
    (sc : ScratchRegister rg)
    (effect : (execute ins).run (staged l.actualEntry m i) =
      .ok (.Retire_Success ()) (put (staged l.actualEntry m i) rg v)) :
    ∃ t, Executes l s [plain l.actualEntry i] m t ∧ Updated s l.actualEntry m t (i+4) rg v := by
  exact ⟨_, stepOne entry fr i site pc ins dec _ _ (observePlain pc ins plainIns) effect
    ((read_put_other _ _ _ _ hn).trans (read_put _ _ _)), afterUpdate fr rg v hp sc⟩

end Quic.CrxCompact.RISCV64
