import Proofs.QuicStreamDropBitEight
import Proofs.QuicStreamDropX86Clear

namespace Quic.StreamDrop.X86_64

open X86 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}


def flagTrace (p : Buffers) (stream : Nat) : List Event :=
  [⟨addr p.entry 81,8,[(.read,p.state + BitVec.ofNat 64 (flagsField stream),8)]⟩,
   ⟨addr p.entry 89,2,[]⟩]

theorem checkDone (entry : Loaded l a) (ctl : Control a s)
    (pc : s.rip = addr (buffers a).entry 81)
    (pointer : s.regs.rcx = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a))) :
    let p := buffers a
    let stream := offsetWord (bytes a.initial.mem) (buffers a)
    let done := receiveDone (stateBytes (bytes s.mem) p) stream
    ∃ t, Steps p.entry p.heapEntry (flagTrace p stream) s t ∧
      t.rip = addr p.entry (if done then 91 else 113) ∧
      Control a t ∧ t.mem = s.mem ∧ t.regs.rcx = (buffers a).state + BitVec.ofNat 64 (offsetWord (bytes a.initial.mem) (buffers a)) := by
  let p := buffers a
  let stream := offsetWord (bytes a.initial.mem) (buffers a)
  let v := p.state + BitVec.ofNat 64 (flagsField stream)
  let flags := BitVec.ofNat 64 (readLE (stateBytes (bytes s.mem) p) (flagsField stream) 8)
  have g := entry.geometry
  have fit : flagsField stream + 8 ≤ p.extent := by
    have high : a.input.heap.start ≤ a.extent :=
      Nat.le_trans (Nat.le_add_right _ _) a.input.heap.containsHeap.2
    have bound : stream + 352 ≤ a.input.heap.start := a.input.stream.beforeHeap
    change stream + 48 + 8 ≤ a.extent
    omega
  have plus : s.regs.rcx + 48 = v := by
    rw [pointer]
    simp only [v,flagsField,BitVec.ofNat_add,BitVec.add_assoc,stream,p]
    rfl
  let z := scalar p.entry s 81
  let t := scalar p.entry z 89
  have read : s.mem.readSize .q v = flags := by
    have h := read_arena s.mem g.stateValid fit
    change (s.mem.readSize .q v).toNat = _ at h
    unfold flags
    rw [← h]
    simp
  have zero : z.flags.zf = decide (flags.getLsbD 8 = false) := by
    change (Quic.HeapFree.X86_64.logic s .q (s.mem.readSize .q (s.regs.rcx+48) &&& 256)).flags.zf = _
    rw [plus,read,Quic.HeapFree.X86_64.flag_zero]
    simp only [bitEight]
  have steps : Steps p.entry p.heapEntry (flagTrace p stream) s t := by
    have i := ctl.image entry
    have c := canonical_code entry
    have ran := scalarStep (callee := p.heapEntry) (s := s) 81 (by decide) i pc ctl.live c
      (by intro h; contradiction) (by intro h; contradiction)
      (scalarStep (s := z) 89 (by decide) i rfl ctl.live c
        (by intro h; contradiction) (by intro h; contradiction) (.stop t))
    have obs : observe p.entry 81 s = ⟨addr p.entry 81,8,[(.read,v,8)]⟩ := by
      change Event.mk (addr p.entry 81) 8 [(.read,s.regs.rcx+48,8)] = _
      rw [plus]
    rw [obs] at ran
    exact ran
  refine ⟨t,steps,?_,ctl.keep rfl rfl (fun _ _ => rfl) rfl rfl,rfl,pointer⟩
  change addr p.entry (if z.flags.zf then 113 else 91) = addr p.entry (if flags.getLsbD 8 then 91 else 113)
  rw [zero]
  cases flags.getLsbD 8 <;> rfl

end Quic.StreamDrop.X86_64
