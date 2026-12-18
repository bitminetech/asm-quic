import Proofs.QuicDerTimeARM64Answer

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def writeLog (b : Buffers) : List Event :=
  [⟨b.entry + 544,4,[(.write,b.output,16)]⟩,
   ⟨b.entry + 548,4,[]⟩]

theorem writeResult {r : Result} (e : Loaded load a) (c : Answer a s r) :
    ∃ t, Runs a (writeLog a.b) s t ∧ Epilogue a (original a) t ∧
      t.pc = a.b.entry+552 ∧ reg t 0 = 0 ∧
      bytes t.mem = delivered a.b (bytes s.mem) r := by
  have h := c.active
  obtain ⟨first,second,addr⟩ := e.geometry.outputCells
  obtain ⟨view,spill⟩ := deliveredSaved e.geometry h.bank r (fun i hi => (save_cell e i hi).read)
  have p := h.atPC
  have rd := site136 e p (Framed.write e p.frame _ _ (.inl (by rw [h.out];exact first)))
    (Framed.write e p.frame _ _ (.inl (by rw [h.out];exact second)))
  let mid := {s with mem := s.mem.write64 a.b.output r.valid}
  let u := opa9000309 s
  obtain ⟨f1,m1⟩ := store_at e p.frame (t := mid) (w := r.valid) (.inl first) rfl
  obtain ⟨f2,m2⟩ := store_at e f1 (t := u) (w := r.seconds) (.inl second) (by
    unfold u opa9000309 mid
    rw [c.valid,c.seconds,h.out])
  have m : At a u 548 := by
    refine ⟨?_,p.live,f2⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  let t := opd2800000 u
  have finish := site137 e m
  have run := rd.append finish
  simp only [observe,h.out,List.cons_append,List.nil_append] at run
  have mem : bytes t.mem = delivered a.b (bytes s.mem) r := by
    change bytes u.mem = _
    rw [m2,m1];rfl
  rw [←mem] at view spill
  refine ⟨t,run,⟨f2,view,spill,p.live,h.vector,h.thread,h.fpsr,⟨h.reserved,?_⟩,h.stack⟩,?_,rfl,mem⟩
  · rfl
  · change u.pc + 4 = _
    rw [m.pc,BitVec.add_assoc];rfl

end Quic.DerTime.ARM64
