import Proofs.QuicCrxCompactX86ScanNext

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

structure ScanResult where
  trace : List Observation
  last : Word
  valid : Bool

def scanLoopTrace (base : Word) : List Observation :=
  [idle base 87 3, idle base 90 2]

def scanPlan (base : Word) (m : Bytes) : Nat → Word → Word → ScanResult
  | 0, _, previous => ⟨scanLoopTrace base, previous, true⟩
  | n+1, p, previous =>
      let next := offset p 16
      let first := word m next
      let last := word m (offset next 8)
      let apart := decide (previous.toNat < first.toNat)
      let ordered := decide (first.toNat < last.toNat)
      let trace := scanLoopTrace base ++ scanNextTrace base next apart ordered
      if apart && ordered then
        let rest := scanPlan base m n next last
        ⟨trace ++ rest.trace, rest.last, rest.valid⟩
      else ⟨trace, if apart then last else previous, false⟩

theorem scanLoop {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (n : Nat) (bound : n ≤ 3)
    {u : State} (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (pc : u.cpu.rip = offset l.actualEntry 87) (count : u.cpu.regs.rcx = BitVec.ofNat 64 (n+1)) :
    let plan := scanPlan l.actualEntry u.cpu.mem.read n u.cpu.regs.r10 u.cpu.regs.rdx
    ∃ t, Chain ((machine os).step l) u plan.trace t ∧
      t.cpu.rip = offset l.actualEntry (if plan.valid then 122 else 324) ∧
      t.cpu.regs.rdx = plan.last ∧ t.cpu.regs.rax = u.cpu.regs.rax ∧
      t.cpu.regs.r8 = u.cpu.regs.r8 ∧ t.cpu.regs.r9 = u.cpu.regs.r9 ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  induction n generalizing u with
  | zero =>
    obtain ⟨t, run, tpc, regs, mem, running, abi⟩ :=
      decBranch entry live image ⟨20, by decide⟩ ⟨21, by decide⟩ .rcx 3 2
        (by unfold Scratch; decide) 30 rfl rfl pc rfl 122 (branchTarget l.actualEntry 90 2 30 122 rfl)
        (by decide)
    change t.cpu.rip = (if u.cpu.regs.rcx - 1 = 0#64 then offset l.actualEntry 122 else offset l.actualEntry 92) at tpc
    rw [count] at tpc
    have finish : t.cpu.rip = offset l.actualEntry 122 := tpc
    refine ⟨t, run, finish, ?_, ?_, ?_, ?_, mem, running, abi⟩ <;> rw [regs] <;> rfl
  | succ n ih =>
    let base := l.actualEntry
    let prev := u.cpu.regs.rdx
    let ptr := u.cpu.regs.r10
    let next := offset ptr 16
    let first := word u.cpu.mem.read next
    let last := word u.cpu.mem.read (offset next 8)
    let apart := decide (prev.toNat < first.toNat)
    let ordered := decide (first.toNat < last.toNat)
    let trace := scanLoopTrace base ++ scanNextTrace base next apart ordered
    let rest := scanPlan base u.cpu.mem.read n next last
    have planEq : scanPlan base u.cpu.mem.read (n+1) ptr prev =
        if apart && ordered then ⟨trace ++ rest.trace, rest.last, rest.valid⟩
          else ⟨trace, if apart then last else prev, false⟩ := rfl
    obtain ⟨a, arun, apc, aregs, amem, alive, aframe⟩ :=
      decBranch entry live image ⟨20, by decide⟩ ⟨21, by decide⟩ .rcx 3 2
        (by unfold Scratch; decide) 30 rfl rfl pc rfl 122 (branchTarget base 90 2 30 122 rfl) (by decide)
    have decrement : u.cpu.regs.rcx - 1 = BitVec.ofNat 64 (n+1) := by
      rw [count]
      change BitVec.ofNat 64 (n+1+1) - 1 = BitVec.ofNat 64 (n+1)
      rw [BitVec.ofNat_add]
      bv_omega
    have nozero : BitVec.ofNat 64 (n+1) ≠ 0#64 := by
      intro equal
      have val := congrArg BitVec.toNat equal
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at val
      change n + 1 = 0 at val
      omega
    have nextPC : a.cpu.rip = offset base 92 := by
      change a.cpu.rip = _
      change a.cpu.rip = (if u.cpu.regs.rcx - 1 = 0#64 then offset base 122 else offset base 92) at apc
      rw [apc, decrement, if_neg nozero]
    obtain ⟨b, brun, bpc, bregs, bmem, blive, bframe⟩ :=
      scanNext entry alive (frameImage image amem aframe) nextPC next first last
        (by rw [aregs]; rfl) (by rw [amem]) (by rw [amem])
    have previous : a.cpu.regs.rdx = prev := by rw [aregs]; rfl
    have brun' : Chain ((machine os).step l) a (scanNextTrace base next apart ordered) b := by
      simpa only [previous] using brun
    have bpc' : b.cpu.rip = offset base (if apart && ordered then 87 else 324) := by
      simpa only [previous] using bpc
    have bregs' : b.cpu.regs = {a.cpu.regs with r10 := next, r11 := first, rdx := if apart then last else prev} := by
      simpa only [previous] using bregs
    have bmem' := bmem.trans amem
    have bframe' := frameTrans aframe bframe
    have pre : Chain ((machine os).step l) u trace b := chainAppend arun brun'
    dsimp only
    change ∃ t, Chain ((machine os).step l) u (scanPlan base u.cpu.mem.read (n+1) ptr prev).trace t ∧ _
    rw [planEq]
    by_cases good : (apart && ordered) = true
    · have sep : apart = true := by cases h : apart <;> simp_all
      rw [if_pos good] at bpc'
      rw [if_pos sep] at bregs'
      have bCount : b.cpu.regs.rcx = BitVec.ofNat 64 (n+1) := by
        rw [bregs', aregs]
        exact decrement
      obtain ⟨t, run, tpc, tlast, torigin, tcount, ttaken, tmem, tlive, tframe⟩ :=
        ih (by omega) blive (frameImage image bmem' bframe') bpc' bCount
      have bp : b.cpu.regs.r10 = next := by rw [bregs']
      have bl : b.cpu.regs.rdx = last := by rw [bregs']
      rw [bmem', bp, bl] at run tpc tlast
      rw [if_pos good]
      refine ⟨t, chainAppend pre run, tpc, tlast, ?_, ?_, ?_, tmem.trans bmem', tlive, frameTrans bframe' tframe⟩
      · exact torigin.trans (by rw [bregs', aregs]; rfl)
      · exact tcount.trans (by rw [bregs', aregs]; rfl)
      · exact ttaken.trans (by rw [bregs', aregs]; rfl)
    · rw [if_neg good] at bpc' ⊢
      refine ⟨b, pre, bpc', ?_, ?_, ?_, ?_, bmem', blive, bframe'⟩ <;>
        rw [bregs', aregs] <;> rfl

end Quic.CrxCompact.X86_64
