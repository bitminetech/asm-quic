import Proofs.QuicStreamCloseX86_64Mark

namespace Quic.StreamClose.X86_64
open X86
open Quic.Baseline (Address Region)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs)
open Quic.HeapAlloc.Registered (inside)
open Quic.SetLossTimer.RFC9002 (Prefix First)
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000
variable {os : OS} {s t u : Cpu} {es : List Obs} {c : Call os}

open Quic.StreamDropRx.X86_64 (MemoryFrame)

set_option linter.unusedSimpArgs false
variable (c)

def conditional := if c.d.d.v.answer = 0 then [] else changesTrace c
def changed (t : Cpu) := if c.d.d.v.answer = 0 then t.mem else
  t.mem.writeSize .q c.d.flagAddr (mark (c.d.flags c.d.d.v.answer))

theorem byteWritten (m : Mem) (a v : Address) (i : Nat) (hi : i < 8) :
    (m.writeSize .q a v).read (atByte a i) = (v >>> (8*i)).setWidth 8 := by
  have small : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases small with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [atByte,Mem.writeSize,Mem.writeN,Mem.write,Mem.read,BitVec.add_assoc,← BitVec.shiftRight_add]

theorem output (e : s.mem = changed c t) : Exact c.d (fun a => some (s.mem.read a)) := by
  apply exactResult
  intro yes i hi
  rw [e,changed,if_neg yes]
  exact congrArg some (byteWritten _ _ _ i hi)

theorem frameDelta (e : s.mem = changed c t) : MemoryFrame c.d.updateAt t.mem s.mem := by
  rw [e,changed]
  split
  · exact MemoryFrame.refl _ _
  · next yes =>
    exact MemoryFrame.word _ _ _ (fun i hi => ⟨yes,member (r := c.d.changed) (flagsFit c.d yes).1.1 hi⟩)

theorem savedAgain (e : s.mem = changed c t) {i : Nat} (hi : i+8 ≤ 32) :
    s.mem.readSize .q (atByte c.d.base i) = t.mem.readSize .q (atByte c.d.base i) := by
  apply (frameDelta c e).read64
  rintro j hj ⟨yes,hit⟩
  apply c.loans.data.2 _ _ ((flagsFit c.d yes).1.sub hit)
  have mem := c.loans.localRead (i := i+j) (n := 1) (by omega)
  unfold atByte
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact ⟨mem.1,mem.2⟩

structure Returning (t s : Cpu) : Prop where
  path : Route c t (testTrace c ++ conditional c) s
  changedMem : s.mem = changed c t
  pc : s.rip = c.d.entry+38
  live : s.ms = none
  regs : s.regs = (pair c t).regs
  ambient : HeapFree.X86_64.ambient s = HeapFree.X86_64.ambient t

theorem Returning.kept (r : Returning c t s) (h : Back c t es) : Kept c s :=
  (Private.kept (after c h)).trans ((frameDelta c r.changedMem).weaken (fun _ => Or.inr))

theorem returning (h : Back c t es) : ∃ s, Returning c t s := by
  have running : t.ms = none := (show Lookup.X86_64.ABI (invoked c) t from h.run.abi).1
  by_cases z : c.d.d.v.answer = 0
  · refine ⟨tested c t,?_,by rw [changed,if_pos z];rfl,if_pos z,running,rfl,rfl⟩
    · rw [conditional,if_pos z,List.append_nil];exact testRun c h
  · obtain ⟨p,mem,regs,live,pc,ambient⟩ := writeRun c h z
    refine ⟨written c t,?_,by rw [changed,if_neg z];exact mem,pc,live,regs,ambient⟩
    rw [conditional,if_neg z];exact .append (testRun c h) p

end Quic.StreamClose.X86_64
