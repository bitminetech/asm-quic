import Proofs.QuicCrxCompactX86ValidationReference

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

def inputCount (s : State) : Nat :=
  (word s.cpu.mem.read (offset s.cpu.regs.rdi countOffset)).toNat

def inputOrigin (s : State) : Word := word s.cpu.mem.read (offset s.cpu.regs.rdi baseOffset)

def inputTaken (s : State) : Word := word s.cpu.mem.read (offset s.cpu.regs.rdi takenOffset)

def inputState (s : State) : Quic.Reference.CrxCompact.State :=
  Quic.CrxCompact.decode s.cpu.mem.read s.cpu.regs.rdi s.cpu.regs.rsi

def validationTrace {p : Quic.Put24.Contract.Profile} (l : Load p) (s : State) : List Observation :=
  let k := key l s
  let m := s.cpu.mem.read
  let take := inputTaken s
  let n := inputCount s
  headTrace k ++ scanTrace k.entry k.space take m n ++
  match scanEnd k.entry k.space take m n with
  | none => []
  | some last => tailTrace k.entry (inputOrigin s) take last

structure Prepared (base : Word) (s t : State) : Prop where
  pc : t.cpu.rip = offset base (validationSite (inputState s))
  live : t.cpu.ms = none
  frame : frame s t
  mem : t.cpu.mem = s.cpu.mem
  count : t.cpu.regs.r8.toNat = inputCount s
  origin : t.cpu.regs.rax = inputOrigin s
  taken : t.cpu.regs.r9 = inputTaken s
  endOfRanges : validationSite (inputState s) = 175 →
    t.cpu.regs.rdx.toNat = Quic.Reference.CrxCompact.endOf (inputState s).ranges

theorem preparedRun {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (count : inputCount s ≤ 4) :
    ∃ t, Chain ((machine os).step l) s (validationTrace l s) t ∧ Prepared l.actualEntry s t := by
  let base := l.actualEntry
  let space := s.cpu.regs.rdi
  let n := inputCount s
  let origin := inputOrigin s
  let take := inputTaken s
  let scan := scanEnd base space take s.cpu.mem.read n
  have traceEq : validationTrace l s = headTrace (key l s) ++
      scanTrace base space take s.cpu.mem.read n ++
      (match (generalizing := false) scan with
        | none => []
        | some last => tailTrace base origin take last) := rfl
  have ref := validationReference base space s.cpu.regs.rsi s.cpu.mem.read n rfl count
  change (match (generalizing := false) scan with
    | none => validationSite (inputState s) = 324
    | some last => tailSite origin take last = validationSite (inputState s) ∧
        last.toNat = Quic.Reference.CrxCompact.endOf (inputState s).ranges) at ref
  obtain ⟨a, arun, apc, ar, afl, ac, ae⟩ := readHeader entry count
  have haLive : a.cpu.ms = none := (congrArg Cpu.ms ac).trans entry.1.live
  have haMem : a.cpu.mem = s.cpu.mem := by have h := congrArg Cpu.mem ac; exact h
  have haCount : a.cpu.regs.r8.toNat = n := by rw [ar]; rfl
  have haOrigin : a.cpu.regs.rax = origin := by rw [ar]; rfl
  have haTake : a.cpu.regs.r9 = take := by rw [ar]; rfl
  have haSpace : a.cpu.regs.rdi = space := by rw [ar]
  have haFrame : frame s a := by
    refine ⟨?_, ?_, ae⟩
    · unfold frame at *
      rw [ar]
      change {a.cpu with regs := s.cpu.regs, rip := s.cpu.rip, flags := s.cpu.flags, mem := s.cpu.mem, oracle := s.cpu.oracle} = s.cpu
      have ho : a.cpu.oracle = s.cpu.oracle := by have h := congrArg Cpu.oracle ac; exact h
      rw [← haMem, ← ho]
      exact ac
    · rw [afl]
      rfl
  have haImage : Image base a := by
    intro j
    have original := entry.1.image j
    exact ⟨by rw [haMem]; exact original.1, by rw [congrArg State.executable ae]; exact original.2⟩
  obtain ⟨b, brun, bpc, blast, borigin, bcount, btake, bmem, blive, bframe⟩ :=
    rangeValidation entry haLive haImage apc (haCount.symm ▸ count)
  rw [haCount, haSpace, haTake, haMem] at brun bpc blast
  change b.cpu.rip = offset base (if scan.isSome then 122 else 324) at bpc
  have bor : b.cpu.regs.rax = origin := borigin.trans haOrigin
  have bt : b.cpu.regs.r9 = take := btake.trans haTake
  have bcn : b.cpu.regs.r8.toNat = n := (congrArg BitVec.toNat bcount).trans haCount
  have bm : b.cpu.mem = s.cpu.mem := bmem.trans haMem
  have bf := frameTrans haFrame bframe
  cases h : scan with
  | none =>
    rw [h] at ref bpc
    refine ⟨b, ?_, ⟨?_, blive, bf, bm, bcn, bor, bt, ?_⟩⟩
    · rw [traceEq, h, List.append_nil]
      exact chainAppend arun brun
    · rw [ref]
      exact bpc
    · rw [ref]
      omega
  | some last =>
    rw [h] at ref bpc
    have bh : b.cpu.regs.rdx = last := blast last h
    have bi : Image base b := by
      intro j
      have original := entry.1.image j
      exact ⟨by rw [bm]; exact original.1, by rw [congrArg State.executable bf.2.2]; exact original.2⟩
    obtain ⟨c, crun, cpc, corigin, clast, ctake, ccnt, cmem, clive, cf⟩ :=
      validationTail entry blive bi bpc
    rw [bor, bt, bh] at crun cpc
    refine ⟨c, ?_, ⟨cpc.trans (congrArg (offset base) ref.1), clive, frameTrans bf cf,
      cmem.trans bm, (congrArg BitVec.toNat ccnt).trans bcn, corigin.trans bor,
      ctake.trans bt, fun _ => (congrArg BitVec.toNat (clast.trans bh)).trans ref.2⟩⟩
    rw [traceEq, h]
    exact chainAppend (chainAppend arun brun) crun

end Quic.CrxCompact.X86_64
