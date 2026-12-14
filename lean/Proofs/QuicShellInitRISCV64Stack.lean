import Proofs.QuicShellInitRISCV64Steps
import Proofs.QuicShellInitRISCV64Decode
import Proofs.RISCV64WordRAM
import Proofs.QuicShellAddressRISCV64Effects

noncomputable section
namespace Quic.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellSockaddr (Address TraceEvent Within Apart)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000




def spill (c : Context) : Nat → Address
  | 0 => (c.entry.regs.get? .x1).getD 0
  | 1 => (c.entry.regs.get? .x8).getD 0
  | 2 => (c.entry.regs.get? .x9).getD 0
  | 3 => (c.entry.regs.get? .x18).getD 0
  | 4 => (c.entry.regs.get? .x19).getD 0
  | 5 => (c.entry.regs.get? .x20).getD 0
  | 6 => (c.entry.regs.get? .x21).getD 0
  | 7 => (c.entry.regs.get? .x22).getD 0
  | 8 => (c.entry.regs.get? .x23).getD 0
  | 9 => (c.entry.regs.get? .x24).getD 0
  | 10 => (c.entry.regs.get? .x25).getD 0
  | 11 => (c.entry.regs.get? .x26).getD 0
  | 12 => (c.entry.regs.get? .x27).getD 0
  | _ => 0

def phys (c : Context) (k : Nat) := c.physicalStack + BitVec.ofNat 64 (8 * k)

structure StateOK (c : Context) (n : Nat) (s : RAMMachine) (k : Nat) (done : Bool) : Prop where
  stable : Stable c s
  saved : ∀ i, i < k → Holds s (phys c i) (spill c i)
  frame : ∀ p, ¬ Within c.physicalStack 112 p → (required ≤ n → ¬ Within c.physicalCount 8 p) →
    s.mem[p.toNat]? = c.entry.mem[p.toNat]?
  count : done = true → required ≤ n → Holds s c.physicalCount 0

variable {c : Context} {n k : Nat} {s t : RAMMachine} {done : Bool}

theorem StateOK.regs (h : StateOK c n s k done) (f : Stable c t) (mem : t.mem = s.mem) :
    StateOK c n t k done := by
  refine ⟨f,?_,?_,?_⟩
  · intro i hi j hj; rw [mem]; exact h.saved i hi j hj
  · intro p away ok; rw [mem]; exact h.frame p away ok
  · intro yes ok j hj; rw [mem]; exact h.count yes ok j hj

theorem StateOK.putReg (h : StateOK c n s k done) (reg : Register) (value : RegisterType reg)
    (ok : reg ∈ mutableRegs) : StateOK c n (put s reg value) k done :=
  h.regs (h.stable.putReg _ _ ok) rfl

theorem StateOK.nextPC (h : StateOK c n s k done) (off width : Nat) :
    StateOK c n (stage c s off width) k done := h.putReg .nextPC _ (by decide)

theorem stackSlot (c : Context) (k : Nat) (hk : k < 13) (p : Address)
    (hit : Within (phys c k) 8 p) : Within c.physicalStack 112 p := by
  obtain ⟨i,hi,rfl⟩ := hit
  refine ⟨8 * k + i, by omega, ?_⟩
  rw [phys, BitVec.ofNat_add, BitVec.add_assoc]

private theorem disjointPatch {a b v x : Address} (h : Holds s a v)
    (disj : Apart a 8 b 8) : Holds (patchWord s b x) a v := by
  intro i hi
  rw [patchWord_outside _ _ _ _ (by
    intro j hj eq
    exact disj _ ⟨i,hi,rfl⟩ ⟨j,hj,BitVec.eq_of_toNat_eq eq⟩)]
  exact h i hi

theorem StateOK.push (e : Entry c n) (f : StateOK c n s k false) (bound : k < 13) :
    StateOK c n (patchWord s (phys c k) (spill c k)) (k+1) false := by
  refine ⟨f.stable.patch _ _ (fun p hit => e.stackSafe _ (stackSlot c k bound p hit)),
    ?_,?_,fun impossible => by contradiction⟩
  · intro i hi
    by_cases same : i = k
    · subst i; exact patchWord_byte _ _ _
    apply disjointPatch (f.saved i (by omega))
    rintro p ⟨j,hj,rfl⟩ ⟨l,hl,eq⟩
    unfold phys at eq
    rw [BitVec.add_assoc,BitVec.add_assoc,← BitVec.ofNat_add,← BitVec.ofNat_add] at eq
    have neq := congrArg (fun p : Address => (p - c.physicalStack).toNat) eq
    simp only [BitVec.add_comm c.physicalStack, BitVec.add_sub_cancel, BitVec.toNat_ofNat] at neq
    omega
  · intro p away ok
    rw [patchWord_outside _ _ _ _ (fun j hj eq =>
      away (stackSlot c k bound p ⟨j,hj,BitVec.eq_of_toNat_eq eq⟩))]
    exact f.frame p away ok

theorem StateOK.clear (e : Entry c n) (f : StateOK c n s 13 false) (ok : required ≤ n) :
    StateOK c n (patchWord s c.physicalCount 0) 13 true := by
  refine ⟨f.stable.patch _ _ (e.countSafe ok),?_,?_,fun _ _ => patchWord_byte _ _ _⟩
  · intro i hi
    apply disjointPatch (f.saved i hi)
    exact fun p stack count => e.separated ok p count (stackSlot c i hi p stack)
  · intro p away out
    rw [patchWord_outside _ _ _ _ (fun j hj eq => out ok ⟨j,hj,BitVec.eq_of_toNat_eq eq⟩)]
    exact f.frame p away out

structure Ready (c : Context) (n : Nat) (s : RAMMachine) (k off : Nat) (done : Bool)
    : Prop extends StateOK c n s k done where
  pc : s.regs.get? .PC = some (atSite c.base off)
  sp : s.regs.get? .x2 = some (stackBase c)


def saveEvent (c : Context) (i : Nat) : TraceEvent :=
  (atSite c.base (2 + 2 * i),none,some (stackBase c + BitVec.ofNat 64 (8 * i),8))

def saveStep (c : Context) (s : RAMMachine) (i : Nat) :=
  let pc := atSite c.base (2 + 2 * i+2)
  put (patchWord (put s .nextPC pc) (phys c i) (spill c i)) .PC pc

theorem saveTrace (e : Entry c n) (f : Ready c n s k (2 + 2 * k) false) (bound : k < 13)
    (site : 2 + 2 * k ∈ offsets) (reg : regidx) (imm : BitVec 12) (inst : instruction)
    (dec : DecodedAt c s (2 + 2 * k) 2 inst)
    (exec : executeSite inst = execute_STORE imm reg (r 2) 8)
    (offset : sign_extend (m := 64) imm = BitVec.ofNat 64 (8 * k))
    (source : (rX_bits reg).run (stage c s (2 + 2 * k) 2) =
      .ok (spill c k) (stage c s (2 + 2 * k) 2)) :
    Fetched c.base s [saveEvent c k] (saveStep c s k) ∧
    Ready c n (saveStep c s k) (k+1) (2 + 2 * k+2) false ∧
    (saveStep c s k).regs.get? .x10 = s.regs.get? .x10 := by
  let off := 2 + 2 * k
  let u := stage c s off 2
  let v := patchWord u (phys c k) (spill c k)
  have fu := f.toStateOK.nextPC off 2
  have fv : StateOK c n v (k+1) false := StateOK.push e fu bound
  have hsp : u.regs.get? .x2 = some (stackBase c) :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp
  have grant := e.save u fu.stable (8 * k) (by omega) (by omega)
  have effect : (executeSite inst).run u = .ok (.Retire_Success ()) v := by
    rw [exec]
    exact run_store_word reg imm grant (alignedOffset _ _ e.geometry.stack.1 (by omega))
      _ (read2 _ _ hsp) (by rw [offset]) source
  have npc : v.regs.get? .nextPC = some (atSite c.base (off+2)) := by
    unfold v; rw [wordRegs]; exact read_put _ _ _
  have event : observeAt c.base s = some (saveEvent c k) := by
    simp only [observeAt,f.pc,Bind.bind,Option.bind,offsetAt c.base (2 + 2 * k) (by omega)]
    rw [if_pos (by omega),f.sp,show 4*(2 + 2 * k-2) = 8 * k by omega]
    rfl
  refine ⟨.next event (retireAt e f.stable f.pc site dec effect npc) (.done _),
    ⟨fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩,?_⟩
  · exact (read_put_other v .PC .x2 _ (by decide)).trans (by unfold v; rw [wordRegs]; exact hsp)
  · simp (disch := decide) only [saveStep,read_put_other,wordRegs]


end Quic.ShellInit.RISCV64
