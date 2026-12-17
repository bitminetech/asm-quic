import Proofs.QuicShellCloseRISCV64Scalar

noncomputable section
namespace Quic.ShellClose.RISCV64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs)

set_option maxRecDepth 18000
set_option maxHeartbeats 2500000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}

def spill (s : RAMMachine) : Nat → Address
  | 0 => (s.regs.get? .x1).getD 0
  | 1 => (s.regs.get? .x8).getD 0
  | 2 => (s.regs.get? .x9).getD 0
  | 3 => (s.regs.get? .x18).getD 0
  | 4 => (s.regs.get? .x19).getD 0
  | 5 => (s.regs.get? .x20).getD 0
  | 6 => (s.regs.get? .x21).getD 0
  | 7 => (s.regs.get? .x22).getD 0
  | 8 => (s.regs.get? .x23).getD 0
  | 9 => (s.regs.get? .x24).getD 0
  | 10 => (s.regs.get? .x25).getD 0
  | 11 => (s.regs.get? .x26).getD 0
  | 12 => (s.regs.get? .x27).getD 0
  | _ => 0

def phys (c : Layout) (k : Nat) := c.stack + BitVec.ofNat 64 (8 * k)


structure Saved (c : Layout) (s t : RAMMachine) (n k : Nat) : Prop where
  stable : Stable c s t
  saved : ∀ i < k, Holds t (phys c i) (spill s i)
  frame : ∀ x, ¬ c.changed n x → t.mem[x.toNat]? = s.mem[x.toNat]?

structure At (c : Layout) (p : Key) (s t : RAMMachine) (n k off : Nat) : Prop
    extends Saved c s t n k where
  pc : t.regs.get? .PC = some (plus p.entry off)
  sp : t.regs.get? .x2 = some (p.frame .linuxRV)

theorem Saved.regs (h : Saved c s t n k) (stable : Stable c s u) (mem : u.mem = t.mem) :
    Saved c s u n k := by
  refine ⟨stable,?_,?_⟩
  · intro i hi j hj; rw [mem]; exact h.saved i hi j hj
  · intro x away; rw [mem]; exact h.frame x away

theorem Saved.putReg (h : Saved c s t n k) (reg : Register) (value : RegisterType reg)
    (ok : reg ∈ mutableRegs) : Saved c s (put t reg value) n k :=
  h.regs (h.stable.putReg reg value ok) rfl

theorem Saved.restore (h : Saved c s t n k) (reg : Register) {value : RegisterType reg}
    (ini : s.regs.get? reg = some value) : Saved c s (put t reg value) n k := by
  refine h.regs ⟨?_,h.stable.protectedBytes,h.stable.resident⟩ rfl
  intro q away
  by_cases same : q = reg
  · subst q; exact (read_put _ _ _).trans ini.symm
  · exact (read_put_other _ _ _ _ same).trans (h.stable.controls q away)

def stage (p : Key) (t : RAMMachine) (off width : Nat) :=
  put t .nextPC (plus p.entry (off+width))

theorem Saved.nextPC (h : Saved c s t n k) (p : Key) (off width : Nat) :
    Saved c s (stage p t off width) n k := h.putReg .nextPC _ (by decide)

theorem stackByte (e : Loaded c l p s) (k : Nat) (hk : k < 13) (j : Nat) (hj : j < 8) :
    c.frame.Contains (phys c k + BitVec.ofNat 64 j) :=
  offset_in e.stackValid (inside_offset e.stackValid (d := 8 * k) (w := 8)
    (by change 8 * k+8 ≤ 112;omega) (by decide)) hj

theorem Saved.push (e : Loaded c l p s) (h : Saved c s t n k) (bound : k < 13) :
    Saved c s (patchWord t (phys c k) (spill s k)) n (k+1) := by
  refine ⟨h.stable.write _ _ (fun j hj => e.stackSafe _ (stackByte e k bound j hj)),?_,?_⟩
  · intro i hi
    by_cases same : i = k
    · subst i; exact patchWord_byte _ _ _
    intro d hd
    rw [patchWord_outside _ _ _ _ ?_]
    · exact h.saved i (by omega) d hd
    intro j hj eq
    have eq' := BitVec.eq_of_toNat_eq eq
    unfold phys at eq'
    rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq'
    have neq := congrArg (fun v : Address => (v-c.stack).toNat) eq'
    simp only [BitVec.add_comm c.stack,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at neq
    omega
  · intro x away
    rw [patchWord_outside _ _ _ _ ?_]
    · exact h.frame x away
    intro j hj eq
    exact away (.inl ((BitVec.eq_of_toNat_eq eq).symm ▸ stackByte e k bound j hj))

theorem Saved.output (e : Loaded c l p s) (h : Saved c s t n 13) (bound : n ≤ 4)
    (d : Nat) (dest : d = 8 ∨ ∃ i < n, d = 24 + 40 * i) (x : Word) :
    Saved c s (patchWord t (c.physical d) x) n 13 := by
  have align : AlignedWord d := by
    unfold AlignedWord
    rcases dest with rfl | ⟨i,hi,rfl⟩ <;> omega
  have hit := inCell e align
  refine ⟨h.stable.write _ _ ?_,?_,?_⟩
  · intro j hj
    apply e.outputsSafe
    rcases dest with rfl | ⟨i,hi,rfl⟩
    · exact .inl (hit j hj)
    · exact .inr ⟨i,by omega,hit j hj⟩
  · intro k hk j hj
    rw [patchWord_outside _ _ _ _ ?_]
    · exact h.saved k hk j hj
    intro i hi eq
    have bad := e.context d align
    apply bad.2 _ (hit i hi)
    rw [plus,← BitVec.eq_of_toNat_eq eq]
    exact stackByte e k hk j hj
  · intro y away
    rw [patchWord_outside _ _ _ _ ?_]
    · exact h.frame y away
    intro j hj eq
    have atY : (c.cell d).Contains y := (BitVec.eq_of_toNat_eq eq).symm ▸ hit j hj
    rcases dest with rfl | ⟨i,hi,rfl⟩
    · exact away (.inr (.inl atY))
    · exact away (.inr (.inr ⟨i,hi,atY⟩))

theorem stackAlign (g : Geometry .linuxRV p) : (p.frame .linuxRV).toNat % 8 = 0 := by
  rw [g.frame_nat]
  have a : p.sp.toNat % 16 = 0 := g.align
  change (p.sp.toNat-112)%8 = 0
  omega

end Quic.ShellClose.RISCV64
