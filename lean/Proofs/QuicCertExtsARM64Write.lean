import Proofs.QuicCertExtsARM64Answer

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def writeLog (b : Buffers) : List Event :=
  [⟨b.entry + 740,4,[(.write,b.output,16)]⟩,
   ⟨b.entry + 744,4,[(.write,b.output+16,8)]⟩,
   ⟨b.entry + 748,4,[]⟩,
   ⟨b.entry + 752,4,[]⟩]

theorem writeResult {r : Result} (e : Loaded load a) (c : Answer a s r) :
    ∃ t, Runs a (writeLog a.b) s t ∧ Epilogue a (original a) t ∧
      t.pc = a.b.entry+756 ∧ reg t 0 = 0 ∧
      bytes t.mem = delivered a.b (bytes s.mem) r := by
  have h := c.active
  obtain ⟨first,second,third,addr,addr16⟩ := e.geometry.outputCells
  obtain ⟨view,spill⟩ := deliveredSaved e.geometry h.bank r (fun i hi => (save_cell e i hi).read)
  have p := h.atPC
  have rd := site185 e p (Framed.write e p.frame _ _ (.inl (by rw [h.out];exact first)))
    (Framed.write e p.frame _ _ (.inl (by rw [h.out];exact second)))
  let mid := {s with mem := s.mem.write64 a.b.output (flag r)}
  let u := opa90012e3 s
  obtain ⟨f1,m1⟩ := store_at e p.frame (t := mid) (w := flag r) (.inl first) rfl
  obtain ⟨f2,m2⟩ := store_at e f1 (t := u) (w := lo r) (.inl second) (by
    unfold u opa90012e3 mid
    rw [c.flagWord,c.loWord,h.out])
  have q : At a u 744 := by
    refine ⟨?_,p.live,f2⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc];rfl
  have ptr : reg u 23 = a.b.output := h.out
  have last := site186 e q (Framed.write e q.frame _ _ (.inl (by rw [ptr];exact third)))
  let v := opf9000ae5 u
  obtain ⟨f3,m3⟩ := store_at e f2 (t := v) (w := hi r) (.inl third) (by
    change u.mem.write64 (reg u 23+16) (reg s 5) = _
    rw [ptr,c.hiWord])
  have m : At a v 748 := by
    refine ⟨?_,q.live,f3⟩
    change u.pc + 4 = _
    rw [q.pc,BitVec.add_assoc];rfl
  let w := opd2800000 v
  have n : At a w 752 := by
    refine ⟨?_,m.live,f3⟩
    change v.pc + 4 = _
    rw [m.pc,BitVec.add_assoc];rfl
  let t := op9113c3ff w
  have run := rd.append (last.append ((site187 e m).append (site188 e n)))
  simp only [observe,h.out,ptr,List.cons_append,List.nil_append] at run
  have mem : bytes t.mem = delivered a.b (bytes s.mem) r := by
    change bytes v.mem = _
    rw [m3,m2,m1];rfl
  rw [←mem] at view spill
  refine ⟨t,run,⟨f3,view,spill,p.live,h.vector,h.thread,h.fpsr,⟨h.reserved,h.zero⟩,?_⟩,?_,rfl,mem⟩
  · exact congrArg (fun z => z + 1264) h.stack
  · change w.pc + 4 = _
    rw [n.pc,BitVec.add_assoc];rfl

end Quic.CertExts.ARM64
