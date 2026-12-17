import Proofs.QuicShellClockRISCV64Possible
import Proofs.QuicShellClockRegion

noncomputable section
namespace Quic.ShellTime.RISCV64.ClockProof
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in offset_nat)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}



variable {ans : Answer} {off : Nat}

def transient (c : Layout) (p : Key) (x : Address) :=
  (clockArea c).Contains x ∨ ∃ v, (p.buffer .clock).Contains v ∧ c.physical v = x

theorem transientChange (e : Loaded c l p s) {x : Address} (hit : transient c p x) :
    c.changed p x ∧ ¬ c.protectedRAM x.toNat := by
  rcases hit with hit | ⟨v,mem,rfl⟩
  · have inside := offset_nat e.stackValid (d := 112) (w := 16)
      (by change 112 + 16 ≤ 128;decide) (by decide)
    change (plus c.stack 112).toNat = c.stack.toNat + 112 at inside
    change (plus c.stack 112).toNat ≤ x.toNat ∧ x.toNat < (plus c.stack 112).toNat + 16 at hit
    have room : c.frame.Contains x := by
      change c.stack.toNat ≤ x.toNat ∧ x.toNat < c.stack.toNat + 128
      omega
    exact ⟨.inl room,e.stackSafe _ room⟩
  · exact ⟨.inr ⟨v,mem,rfl⟩,e.outputsSafe v mem⟩

theorem transientAway (e : Loaded c l p s) {i j : Nat} (hi : i < 13) (hj : j < 8) :
    ¬ transient c p (phys c i + BitVec.ofNat 64 j) := by
  intro hit
  rcases hit with hit | ⟨v,mem,eq⟩
  · have h := offset_nat e.stackValid (d := 112) (w := 16)
      (by change 112 + 16 ≤ 128;decide) (by decide)
    have bound := hit.1
    change (plus c.stack 112).toNat = c.stack.toNat + 112 at h
    change (plus c.stack 112).toNat ≤ (c.stack + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j).toNat at bound
    rw [BitVec.add_assoc,← BitVec.ofNat_add] at bound
    have early := offset_nat e.stackValid (d := 8 * i+j) (w := 1)
      (by change 8 * i+j+1 ≤ 128;omega) (by decide)
    change (c.stack + BitVec.ofNat 64 (8 * i+j)).toNat = c.stack.toNat + (8 * i+j) at early
    omega
  · exact e.disjoint v mem (eq.symm ▸ stackByte e i hi j hj)

theorem replyState (e : Loaded c l p s) (f : At c p s t 13 off) (r : Reply c p t ans u)
    (buffer : (args t).number ≠ 113 → ∀ x, (dest t).Contains x → (p.buffer .clock).Contains x) :
    At c p s u 13 (off+4) ∧
    (∃ v, u.regs.get? .x10 = some v ∧ Clock.returned .linux v ans) ∧
    (∀ q, q ≠ .PC → q ≠ .nextPC → q ≠ .x10 → u.regs.get? q = t.regs.get? q) := by
  have safe (x) (h : writes c p t ans x) : transient c p x := by
    unfold writes at h
    split at h
    · exact .inl h
    · rename_i ne
      obtain ⟨v,hv,eq⟩ := h
      exact .inr ⟨v,buffer ne v (Clock.touchedInside r.written hv),eq⟩
  obtain ⟨v,pc,hpc,value,eq⟩ := r.cpu
  have same := Option.some.inj (hpc.symm.trans f.pc)
  subst pc
  have regs : u.regs = (put (put (put t .x10 v) .nextPC (plus p.entry (off+4)))
      .PC (plus p.entry (off+4))).regs := by
    have key : plus p.entry off + 4 = plus p.entry (off+4) := advancePC _ _ _
    have step := congrArg (fun k : RAMMachine => k.regs) eq
    rw [← key];exact step
  have keep : ∀ q, q ≠ .PC → q ≠ .nextPC → q ≠ .x10 →
      u.regs.get? q = t.regs.get? q := by
    intro q h1 h2 h3
    rw [regs,read_put_other _ _ _ _ h1,read_put_other _ _ _ _ h2,read_put_other _ _ _ _ h3]
  refine ⟨⟨⟨⟨?_,?_,f.stable.resident.trans r.resident⟩,?_,?_⟩,?_,
    (keep .x2 (by decide) (by decide) (by decide)).trans f.sp⟩,⟨v,?_,value⟩,keep⟩
  · intro q h
    have k := f.stable.controls q h
    simp only [mutableRegs,List.mem_cons,not_or] at h
    exact (keep q h.1 h.2.1 h.2.2.2.2.2.2.2.1).trans k
  · intro i protectedByte
    by_cases little : i < 2^64
    · let x := BitVec.ofNat 64 i
      have xi : x.toNat = i := Nat.mod_eq_of_lt little
      have same := r.outside x (fun hx => (transientChange e (safe x hx)).2
        (by rw [xi];exact protectedByte))
      rw [xi] at same
      exact same.trans (f.stable.protectedBytes i protectedByte)
    · exact r.high i (by omega) |>.trans (f.stable.protectedBytes i protectedByte)
  · intro i hi j hj
    exact (r.outside _ (fun hx => transientAway e hi hj (safe _ hx))).trans (f.saved i hi j hj)
  · intro x no
    exact (r.outside _ (fun hx => no (transientChange e (safe _ hx)).1)).trans (f.frame x no)
  · rw [regs];exact read_put _ _ _
  · rw [regs,read_put_other _ .PC .x10 _ (by decide),read_put_other _ .nextPC .x10 _ (by decide)]
    exact read_put _ _ _

end Quic.ShellTime.RISCV64.ClockProof
