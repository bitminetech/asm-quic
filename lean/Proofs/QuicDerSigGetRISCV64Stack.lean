import Proofs.QuicDerSigGetRISCV64Blocks

set_option maxRecDepth 1000000
set_option maxHeartbeats 6000000

noncomputable section
namespace Quic.DerSigGet.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.DerIntGet (Access address address_zero address_add region)
open Quic.DerIntGet.RISCV64 (r reg Assignment GPR Resolved advance rvOperand operandIndex branchTest)

def stackSlot (p : Public) (i : Nat) : Address := address (frameAddress p) (8 * i)

def savedWord (p : Public) (g : Invocation) (s : RAMMachine) (i : Nat) : Address :=
  liveWord g s (stackSlot p i)

theorem stackSlotValid {l g} (h : Loaded l g) (i : Nat) (fit : i < 10) :
    (region (stackSlot (key l g) i) 8).Valid := by
  let f := frameAddress (key l g)
  have stack := stackValid h.geometry
  have linear := Quic.DerIntGet.add_toNat f stack (show 8 * i < 80 by omega)
  change f.toNat + 80 ≤ 2^64 at stack
  change (address f (8 * i)).toNat + 8 ≤ 2^64
  omega

theorem stackSlotByte {l g} (h : Loaded l g) {i : Nat} {a : Address}
    (fit : i < 10) (hit : (region (stackSlot (key l g) i) 8).Contains a) :
    (key l g).stackWritable.Contains a :=
  containedAt (stackValid h.geometry) (show 8 * i+8 ≤ 80 by omega) (by decide) hit

theorem stackWordsSeparate {l g} (h : Loaded l g) {i k j : Nat}
    (ih : i < 10) (kh : k < 10) (apart : k ≠ i) (hj : j < 8) :
    ¬ (region (stackSlot (key l g) i) 8).Contains (address (stackSlot (key l g) k) j) := by
  let f := frameAddress (key l g)
  have stack := stackValid h.geometry
  have lo := Quic.DerIntGet.add_toNat f stack (show 8 * i < 80 by omega)
  have hi := Quic.DerIntGet.add_toNat f stack (show 8 * k + j < 80 by omega)
  intro hit
  change (address f (8 * i)).toNat ≤ (address (address f (8 * k)) j).toNat ∧
    (address (address f (8 * k)) j).toNat < (address f (8 * i)).toNat + 8 at hit
  rw [address_add, lo, hi] at hit
  omega

theorem Stage.add' {l g s i f link} (a : Stage l g s i f link) (h : Loaded l g)
    (dst : GPR) (src : Option GPR) (imm : BitVec 12) (value : Address)
    (site : i ∈ offsetsRISCV64)
    (enc : expandedAt i = some (4, .ITYPE (imm, r (operandIndex src), r dst.bits, .ADDI)))
    (eq : rvOperand f src + sign_extend (m := 64) imm = value) :
    ∃ t, Executes [event l.actualEntry i] s t ∧ Stage l g t (i+4) (f.set dst value) link ∧ t.mem = s.mem := by
  obtain ⟨run, stage, mem⟩ := a.add h dst src imm site enc
  rw [eq] at run stage mem
  exact ⟨_, run, stage, mem⟩

theorem Stage.branch' {l g s i f link dest imm test} (a : Stage l g s i f link) (h : Loaded l g)
    (lhs rhs : Option GPR) (target : Nat)
    (enc : BranchAt i dest imm (operandIndex rhs) (operandIndex lhs) test)
    (eq : (if branchTest test (rvOperand f lhs) (rvOperand f rhs) then dest else i+4) = target) :
    ∃ t, Executes [event l.actualEntry i] s t ∧ Stage l g t target f link ∧ t.mem = s.mem := by
  obtain ⟨run, stage, mem⟩ := a.branch h lhs rhs enc
  rw [eq] at run stage mem
  exact ⟨_, run, stage, mem⟩

theorem Stage.loadBounds {l g s i f link} (a : Stage l g s i f link) (h : Loaded l g)
    (idx : Nat) (valid : idx < 3)
    (site : i ∈ offsetsRISCV64)
    (enc : expandedAt i = some (4, .LOAD (BitVec.ofNat 12 (8 * idx), r 11, r 5, false, 8)))
    (base : f .x11 = (key l g).bounds) :
    let p := key l g
    let ptr := address p.bounds (8 * idx)
    ∃ t, Executes [readAt l.actualEntry i ptr 8] s t ∧
      Stage l g t (i+4) (f.set .x5 (word g ptr)) link ∧ t.mem = s.mem := by
  let p := key l g
  let ptr := address p.bounds (8 * idx)
  have addr : f .x11 + sign_extend (m := 64) (BitVec.ofNat 12 (8 * idx)) = ptr := by
    rw [base]
    have options : idx = 0 ∨ idx = 1 ∨ idx = 2 := by omega
    rcases options with rfl | rfl | rfl <;> rfl
  have aligned : ptr.toNat % 8 = 0 := alignedAt (h.geometry.aligned _ (by simp [p])) (by omega)
  have reads := a.load h .x5 .x11 _ ptr site enc addr (fun u frame => h.boundsRead u frame idx valid) aligned
  have wordValue : liveWord g s ptr = word g ptr := by
    apply wordCongr
    intro j hj
    apply liveOfFrame a.frame.frame.2
    rw [show ptr = address p.bounds (8 * idx) from rfl, address_add]
    exact h.boundsProtected _ (by omega)
  rw [wordValue] at reads
  exact ⟨_, reads.1, reads.2.1, reads.2.2⟩

theorem Stage.storeStack {l g s i f link} (a : Stage l g s i f link) (h : Loaded l g)
    (src : BitVec 5) (j : Nat) (fit : j < 10) (v : Address)
    (site : i ∈ offsetsRISCV64)
    (enc : expandedAt i = some (4, .STORE (BitVec.ofNat 12 (8 * j), r src, r 2, 8)))
    (sp : f .x2 = frameAddress (key l g))
    (val : ∀ next, (rX_bits (r src)).run (put s .nextPC next) = .ok v (put s .nextPC next)) :
    let p := key l g
    ∃ t, Executes [writeAt l.actualEntry i (stackSlot p j) 8] s t ∧ Stage l g t (i+4) f link ∧
      ByteFrame g p.stackWritable.Contains s t ∧ savedWord p g t j = v ∧
      (∀ k < 10, k ≠ j → savedWord p g t k = savedWord p g s k) := by
  let p := key l g
  let ptr := stackSlot p j
  have addr : f .x2 + sign_extend (m := 64) (BitVec.ofNat 12 (8 * j)) = ptr := by
    rw [sp]
    have options : j ∈ List.range 10 := List.mem_range.mpr fit
    simp only [List.range_succ, List.range_zero, List.mem_append, List.mem_singleton, List.not_mem_nil,
      false_or] at options
    rcases options with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> rfl
  have valid := stackSlotValid h j fit
  obtain ⟨run, step, scope, stored⟩ := a.store h src .x2 _ ptr v site enc addr val
    (fun _ fr => h.stackWrite _ fr j fit) (stackWordAligned h j)
    (fun k hk => h.physicalWord _ (Or.inr ⟨j, fit, rfl⟩) k hk) valid
    (fun k hk => Or.inr (Or.inr (stackSlotByte h fit (Quic.DerIntGet.contains_of_index _ valid hk))))
  refine ⟨_, run, step, scope.mono (fun _ => stackSlotByte h fit), stored, ?_⟩
  intro k hk apart
  apply wordCongr
  intro x hx
  exact scope _ (stackWordsSeparate h fit hk apart hx)

theorem Stage.loadStack {l g s i f link} (a : Stage l g s i f link) (h : Loaded l g)
    (dst : GPR) (j : Nat) (fit : j < 10)
    (site : i ∈ offsetsRISCV64)
    (enc : expandedAt i = some (4, .LOAD (BitVec.ofNat 12 (8 * j), r 2, r dst.bits, false, 8)))
    (sp : f .x2 = frameAddress (key l g)) :
    let p := key l g
    ∃ t, Executes [readAt l.actualEntry i (stackSlot p j) 8] s t ∧
      Stage l g t (i+4) (f.set dst (savedWord p g s j)) link ∧ t.mem = s.mem := by
  let p := key l g
  let ptr := stackSlot p j
  have addr : f .x2 + sign_extend (m := 64) (BitVec.ofNat 12 (8 * j)) = ptr := by
    rw [sp]
    have options : j ∈ List.range 10 := List.mem_range.mpr fit
    simp only [List.range_succ, List.range_zero, List.mem_append, List.mem_singleton, List.not_mem_nil,
      false_or] at options
    rcases options with ((((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> rfl
  exact ⟨_, a.load h dst .x2 _ ptr site enc addr (fun _ fr => h.stackRead _ fr j fit)
    (stackWordAligned h j)⟩

theorem linkOperand {s : RAMMachine} {v : Address} (link : s.regs.get? .x1 = some v) :
    (rX_bits (r 1)).run s = .ok v s := by
  simp [rX_bits, rX, Sail.BitVec.toNatInt, regval_from_reg, run_read _ .x1 _ link]

end Quic.DerSigGet.RISCV64
