import Proofs.QuicCrxCompactX86Stack
import Proofs.QuicCrxCompactX86ScanReference
import Proofs.QuicCrxCompactX86RangeHead

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

def scanTrace (base space taken : Word) (m : Bytes) (n : Nat) : List Observation :=
  scanStartTrace base ++
    if n = 0 then [] else
      let p := slotAt space 0
      let lo := word m p
      let hi := word m (offset p 8)
      rangeHeadTrace base p ++
      if lo.toNat < hi.toNat then
        firstGuardTrace base taken lo ++
        if taken = 0#64 ∨ (lo = 0#64 ∧ taken.toNat ≤ hi.toNat) then
          idle base 84 3 :: (scanPlan base m (n-1) p hi).trace
        else []
      else []

def scanEnd (base space taken : Word) (m : Bytes) (n : Nat) : Option Word :=
  if n = 0 then some 0 else
    let p := slotAt space 0
    let lo := word m p
    let hi := word m (offset p 8)
    let plan := scanPlan base m (n-1) p hi
    if lo.toNat < hi.toNat ∧ (taken = 0#64 ∨ (lo = 0#64 ∧ taken.toNat ≤ hi.toNat)) ∧
        plan.valid = true then some plan.last else none

private theorem imageAfter {base : Word} {s t : State} (image : Image base s)
    (mem : t.cpu.mem = s.cpu.mem) (abi : frame s t) : Image base t := by
  intro j
  have h := image j
  exact ⟨by rw [mem]; exact h.1, by rw [congrArg State.executable abi.2.2]; exact h.2⟩

theorem rangeValidation {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 31)
    (bound : u.cpu.regs.r8.toNat ≤ 4) :
    let n := u.cpu.regs.r8.toNat
    let result := scanEnd l.actualEntry u.cpu.regs.rdi u.cpu.regs.r9 u.cpu.mem.read n
    ∃ t, Chain ((machine os).step l) u
        (scanTrace l.actualEntry u.cpu.regs.rdi u.cpu.regs.r9 u.cpu.mem.read n) t ∧
      t.cpu.rip = offset l.actualEntry (if result.isSome then 122 else 324) ∧
      (∀ last, result = some last → t.cpu.regs.rdx = last) ∧
      t.cpu.regs.rax = u.cpu.regs.rax ∧ t.cpu.regs.r8 = u.cpu.regs.r8 ∧
      t.cpu.regs.r9 = u.cpu.regs.r9 ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let base := l.actualEntry
  let n := u.cpu.regs.r8.toNat
  let p := slotAt u.cpu.regs.rdi 0
  let lo := word u.cpu.mem.read p
  let hi := word u.cpu.mem.read (offset p 8)
  let take := u.cpu.regs.r9
  let plan := scanPlan base u.cpu.mem.read (n-1) p hi
  change ∃ t, Chain ((machine os).step l) u (scanTrace base u.cpu.regs.rdi take u.cpu.mem.read n) t ∧
    t.cpu.rip = offset base (if (scanEnd base u.cpu.regs.rdi take u.cpu.mem.read n).isSome then 122 else 324) ∧
    (∀ last, scanEnd base u.cpu.regs.rdi take u.cpu.mem.read n = some last → t.cpu.regs.rdx = last) ∧ _
  obtain ⟨a, arun, apc, ar, am, al, af⟩ := scanStart entry live image pc
  by_cases zero : n = 0
  · have zr : u.cpu.regs.r8 = 0 := BitVec.eq_of_toNat_eq zero
    refine ⟨a, ?_, ?_, ?_, ?_, ?_, ?_, am, al, af⟩
    · simpa [scanTrace, zero, n] using arun
    · simpa [scanEnd, zero, n, zr] using apc
    · intro last h
      simp [scanEnd, zero, n] at h
      simp [ar, ← h]
    all_goals simp [ar]
  have apc' : a.cpu.rip = offset base 38 := by
    have nz : u.cpu.regs.r8 ≠ 0 := fun h => zero (by simp [n, h])
    rw [if_neg nz] at apc
    exact apc
  obtain ⟨b, brun, bpc, br, bm, bl, bf⟩ :=
    rangeHead entry al (imageAfter image am af) apc'
  have brun' : Chain ((machine os).step l) a (rangeHeadTrace base p) b := by
    simpa [p, ar, slotAt, base] using brun
  have bpc' : b.cpu.rip = offset base (if lo.toNat < hi.toNat then 61 else 324) := by
    simpa [lo, hi, p, ar, am, slotAt, base] using bpc
  have rlo : b.cpu.regs.r11 = lo := by simp [br, ar, am, lo, p, slotAt]
  have rhi : b.cpu.regs.rdx = hi := by simp [br, ar, am, hi, p, slotAt]
  have rp : b.cpu.regs.r10 = p := by simp [br, ar, p, slotAt]
  have brun'' := chainAppend arun brun'
  have abiB := frameTrans af bf
  have memB := bm.trans am
  by_cases shape : lo.toNat < hi.toNat
  · obtain ⟨c, crun, cpc, cr, cm, cl, cf⟩ := firstGuard entry bl
      (imageAfter image memB abiB) (by simpa [shape, base] using bpc')
    have crun' : Chain ((machine os).step l) b (firstGuardTrace base take lo) c := by
      rw [rlo, show b.cpu.regs.r9 = take by simp [br, ar, take]] at crun
      exact crun
    have crun'' := chainAppend brun'' crun'
    have abiC := frameTrans abiB cf
    have memC := cm.trans memB
    have cpc' : c.cpu.rip = offset base (if take = 0#64 ∨ (lo = 0#64 ∧ take.toNat ≤ hi.toNat)
        then 84 else 324) := by
      simpa only [rlo, rhi, show b.cpu.regs.r9 = take by simp [br, ar, take]] using cpc
    by_cases allowed : take = 0#64 ∨ (lo = 0#64 ∧ take.toNat ≤ hi.toNat)
    · obtain ⟨d, drun, dpc, dr, dm, dl, df⟩ := movingQ entry cl
        (imageAfter image memC abiC) ⟨19, by decide⟩ .rcx .r8 3
        (by unfold Scratch; decide) rfl (by rw [if_pos allowed] at cpc'; exact cpc')
      have dc : d.cpu.regs.rcx = BitVec.ofNat 64 (n-1+1) := by
        simp only [dr, Regs.set, cr, br, ar, Regs.get]
        have hn : n-1+1 = n := by omega
        rw [hn]
        exact BitVec.eq_of_toNat_eq (by simp [n, Nat.mod_eq_of_lt u.cpu.regs.r8.isLt])
      have abiD := frameTrans abiC df
      have memD := dm.trans memC
      obtain ⟨e, erun, epc, elast, erax, er8, er9, em, el, ef⟩ :=
        scanLoop entry (n-1) (by change n ≤ 4 at bound; omega) dl
          (imageAfter image memD abiD) dpc dc
      have dh : d.cpu.regs.rdx = hi := by rw [dr]; simpa [Regs.set, cr] using rhi
      have dp : d.cpu.regs.r10 = p := by rw [dr]; simpa [Regs.set, cr] using rp
      rw [memD, dh, dp] at erun epc elast
      change Chain ((machine os).step l) d plan.trace e at erun
      refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_, em.trans memD, el, frameTrans abiD ef⟩
      · unfold scanTrace
        rw [if_neg zero]
        change Chain ((machine os).step l) u (scanStartTrace base ++ (rangeHeadTrace base p ++ _)) e
        rw [if_pos shape, if_pos allowed]
        change Chain ((machine os).step l) u (scanStartTrace base ++
          (rangeHeadTrace base p ++ (firstGuardTrace base take lo ++ ([idle base 84 3] ++ plan.trace)))) e
        simpa only [← List.append_assoc] using chainAppend (chainAppend crun'' drun) erun
      · unfold scanEnd
        rw [if_neg zero]
        change e.cpu.rip = offset base (if (if lo.toNat < hi.toNat ∧
          (take = 0#64 ∨ (lo = 0#64 ∧ take.toNat ≤ hi.toNat)) ∧ plan.valid = true
          then some plan.last else none).isSome then 122 else 324)
        rw [epc]
        cases hv : plan.valid <;>
          simp [hv, shape, allowed, base]
      · intro last h
        unfold scanEnd at h
        rw [if_neg zero] at h
        change (if lo.toNat < hi.toNat ∧ (take = 0#64 ∨ (lo = 0#64 ∧ take.toNat ≤ hi.toNat)) ∧
          plan.valid = true then some plan.last else none) = some last at h
        cases hv : plan.valid <;> simp [hv, shape, allowed] at h
        exact elast.trans h
      · simp [erax, dr, Regs.set, cr, br, ar]
      · simp [er8, dr, Regs.set, cr, br, ar]
      · simp [er9, dr, Regs.set, cr, br, ar]
    · refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_, memC, cl, abiC⟩
      · unfold scanTrace
        rw [if_neg zero]
        change Chain ((machine os).step l) u (scanStartTrace base ++ (rangeHeadTrace base p ++ _)) c
        rw [if_pos shape, if_neg allowed]
        simpa only [← List.append_assoc, List.append_nil] using crun''
      · unfold scanEnd
        rw [if_neg zero]
        change c.cpu.rip = offset base (if (if lo.toNat < hi.toNat ∧
          (take = 0#64 ∨ (lo = 0#64 ∧ take.toNat ≤ hi.toNat)) ∧ plan.valid = true
          then some plan.last else none).isSome then 122 else 324)
        simpa only [allowed, and_false, false_and, if_false, Option.isSome_none, Bool.false_eq_true] using cpc'
      · intro last h
        unfold scanEnd at h
        rw [if_neg zero] at h
        change (if lo.toNat < hi.toNat ∧ (take = 0#64 ∨ (lo = 0#64 ∧ take.toNat ≤ hi.toNat)) ∧
          plan.valid = true then some plan.last else none) = some last at h
        simp [allowed] at h
      all_goals simp [cr, br, ar]
  · refine ⟨b, ?_, ?_, ?_, ?_, ?_, ?_, memB, bl, abiB⟩
    · unfold scanTrace
      rw [if_neg zero]
      change Chain ((machine os).step l) u (scanStartTrace base ++ (rangeHeadTrace base p ++ _)) b
      rw [if_neg shape, List.append_nil]
      exact brun''
    · unfold scanEnd
      rw [if_neg zero]
      change b.cpu.rip = offset base (if (if lo.toNat < hi.toNat ∧ _ then some plan.last else none).isSome
        then 122 else 324)
      simpa only [shape, false_and, if_false, Option.isSome_none, Bool.false_eq_true] using bpc'
    · intro last h
      unfold scanEnd at h
      rw [if_neg zero] at h
      change (if lo.toNat < hi.toNat ∧ _ then some plan.last else none) = some last at h
      simp [shape] at h
    all_goals simp [br, ar]

end Quic.CrxCompact.X86_64
