import Proofs.QuicStreamAdvanceX86Absorb
import Proofs.QuicHeapFreeX86Control

namespace Quic.StreamAdvance.X86_64

open X86 Quic.Baseline Quic.StreamAdvance.Registered
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (readLE)
open Quic.HeapFree.X86_64 (ambient preserved flag_zero)
open Quic.Put24.Contract (Load)

def headAddress (p : Buffers) (stream : Nat) : Address :=
  p.state + BitVec.ofNat 64 (StreamAdvance.headField stream)

def testHead (b : Address) (s : Cpu) : Cpu :=
  scalar b (scalar b (scalar b (scalar b s 99) 104) 108) 111

def testTrace (p : Buffers) (stream : Nat) : List Event :=
  [⟨addr p.entry 99, 5, [(.read, workingStack p + 8, 8)]⟩,
    ⟨addr p.entry 104, 4, [(.read, headAddress p stream, 8)]⟩,
    ⟨addr p.entry 108, 3, []⟩, ⟨addr p.entry 111, 2, []⟩]

set_option maxHeartbeats 1000000 in
theorem test_head {os : OS} {l : Load os.profile} {a : Invocation os}
    {s : Cpu} (entry : Loaded l a) (ctl : Control a s) (pc : s.rip = addr (buffers a).entry 99) :
    let p := buffers a
    let stream := offsetWord (bytes a.initial.mem) p
    let off := readLE (stateBytes (bytes s.mem) p) (StreamAdvance.headField stream) 8
    let t := testHead p.entry s
    Steps p.entry p.heapEntry (testTrace p stream) s t ∧
    t.rip = addr p.entry (if off = 0 then 170 else 113) ∧ Control a t ∧ t.mem = s.mem ∧
    t.regs.rcx = p.state + BitVec.ofNat 64 stream ∧ t.regs.rdx = BitVec.ofNat 64 off := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) p
  let off := readLE (stateBytes (bytes s.mem) p) (StreamAdvance.headField stream) 8
  let s19 := scalar p.entry s 99
  let s24 := scalar p.entry s19 104
  let s31 := scalar p.entry s24 108
  let s34 := scalar p.entry s31 111
  have loaded := ctl.image entry
  have code := canonical_code entry
  have streamReg : s19.regs.rcx = p.state + BitVec.ofNat 64 stream := by
    change s.mem.readSize .q (s.regs.rsp + 8) = _
    rw [ctl.sp]
    exact ctl.saved.stream
  have head : s19.regs.rcx + 72 = headAddress p stream := by
    rw [streamReg]
    change p.state + BitVec.ofNat 64 stream + BitVec.ofNat 64 72 = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rfl
  have offsetNat : s24.regs.rdx.toNat = off := by
    change (s.mem.readSize .q (s19.regs.rcx + 72)).toNat = _
    rw [head]
    exact read_arena s.mem entry.geometry.stateValid (streamHeadFits a)
  have offsetReg : s24.regs.rdx = BitVec.ofNat 64 off := by rw [← offsetNat]; simp
  have flags : s31.flags.zf = decide (off = 0) := by
    change (Quic.HeapFree.X86_64.logic s24 .q s24.regs.rdx).flags.zf = _
    rw [flag_zero]
    have zero : s24.regs.rdx = 0 ↔ off = 0 :=
      ⟨fun eq => by rw [← offsetNat, eq]; rfl, fun eq => by rw [offsetReg, eq]; rfl⟩
    by_cases yes : off = 0
    · simp [yes, zero.mpr yes]
    · have no : s24.regs.rdx ≠ 0 := fun h => yes (zero.mp h)
      simp [yes]
      exact no
  have reached : Steps p.entry p.heapEntry (testTrace p stream) s s34 := by
    have execution := scalarStep (callee := p.heapEntry) 99 (by decide) loaded pc ctl.live code
      (fun h => by contradiction) (fun h => by contradiction)
      (scalarStep (s := s19) 104 (by decide) loaded rfl ctl.live code
        (fun h => by contradiction) (fun h => by contradiction)
        (scalarStep (s := s24) 108 (by decide) loaded rfl ctl.live code
          (fun h => by contradiction) (fun h => by contradiction)
          (scalarStep (s := s31) 111 (by decide) loaded rfl ctl.live code
            (fun h => by contradiction) (fun h => by contradiction) (.stop s34))))
    simpa only [observe, testTrace, ctl.sp, head] using execution
  have testedPC : s34.rip = addr p.entry (if off = 0 then 170 else 113) := by
    change addr p.entry (if s31.flags.zf = true then 170 else 113) = _
    rw [flags]
    by_cases h : off = 0 <;> simp [h]
  have stable : ∀ j, preserved j → s31.regs.get j = s.regs.get j := by
    intro j h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  change Steps p.entry p.heapEntry (testTrace p stream) s s34 ∧
    s34.rip = addr p.entry (if off = 0 then 170 else 113) ∧ Control a s34 ∧ s34.mem = s.mem ∧
    s34.regs.rcx = p.state + BitVec.ofNat 64 stream ∧ s34.regs.rdx = BitVec.ofNat 64 off
  by_cases zero : off = 0
  · have chosen : s31.flags.zf = true := by simp [flags, zero]
    have eq : s34 = Quic.HeapFree.X86_64.atPC p.entry 170 s31 := by simp only [s34, scalar, chosen, if_true]
    refine ⟨reached, testedPC, ?_, ?_, ?_, ?_⟩
    · rw [eq]; exact ctl.keep rfl rfl stable rfl rfl
    · rw [eq]; rfl
    · rw [eq]; exact streamReg
    · rw [eq]; exact offsetReg
  · have chosen : s31.flags.zf = false := by simp [flags, zero]
    have eq : s34 = Quic.HeapFree.X86_64.atPC p.entry 113 s31 := by simp only [s34, scalar, chosen, Bool.false_eq_true, if_false]
    refine ⟨reached, testedPC, ?_, ?_, ?_, ?_⟩
    · rw [eq]; exact ctl.keep rfl rfl stable rfl rfl
    · rw [eq]; rfl
    · rw [eq]; exact streamReg
    · rw [eq]; exact offsetReg

end Quic.StreamAdvance.X86_64
