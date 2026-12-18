import Proofs.QuicOnStreamWriteARM64Enqueue
import Proofs.QuicOnStreamWriteQueueFields

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

def inspectLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 192, 4, [(.read,streamPtr p x + 80,8)]⟩,
   ⟨p.entry + 196, 4, []⟩]

theorem inspect_scope (e : Loaded load a) (q : QueueFields a.b a.x) :
    Scoped os.profile a.b (inspectLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 288 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 192) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl q.tail.hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 196) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem inspect_tail {tail : Address} (v : BitVec.ofNat 64 a.x.tail = tail) (e : Loaded load a) (q : QueueFields a.b a.x)
    (c : Control a (copyArena a) s) (live : Active a s) (off : reg s 21 = BitVec.ofNat 64 a.x.chunk)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 192) :
    ∃ t, Runs a (inspectLog a.b a.x) s t ∧ Control a (copyArena a) t ∧ t.mem = s.mem ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if tail = 0 then 212 else 200) ∧
      reg t 9 = tail ∧ reg t 21 = BitVec.ofNat 64 a.x.chunk ∧
      reg t 20 = streamPtr a.b a.x ∧ reg t 24 = BitVec.ofNat 64 a.x.count := by
  have read := q.tail.read e.geometry (orig := original a) (r := a.x.copied) c.view
  rw [q.readTail,v] at read
  have fit := q.tail.fit e.geometry
  have p48 := c.atPC (off := 192) pc
  let u49 := opf9402a89 s
  have r48 := site48 e p48 (by rw [live.ptr];exact c.frame.read e _ _ (.inr (.inl q.tail.hit)))
  have p49 : At a u49 196 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  have r49 := site49 e p49
  have value : reg u49 9 = tail := by
    change s.mem.read64 (reg s 20+80) = _
    rw [live.ptr,read_word _ _ fit]; exact read
  have bit : (reg u49 9 == 0#64) = decide (tail = 0) := by
    rw [value]; apply Bool.eq_iff_iff.mpr; simp
  have path := (r48.append r49)
  let dest := if tail = 0 then 212 else 200
  let t := {u49 with pc := a.b.entry + BitVec.ofNat 64 dest}
  refine ⟨t,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,rfl,rfl,value,off,live.ptr,live.count⟩
  have eq : opb4000089 u49 = t := by
    unfold opb4000089 t dest
    rw [bit,p49.pc]
    simp only [decide_eq_true_eq,BitVec.add_assoc]
    split <;> rfl
  rw [eq] at path
  simp only [observe,List.cons_append,List.nil_append,live.ptr] at path
  exact path

end Quic.OnStreamWrite.ARM64
