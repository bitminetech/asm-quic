import Proofs.QuicStreamNewARM64Prior

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

variable {i n off : Nat}
open Quic.HeapAlloc (noBlock)

def relativeLog (p : Buffers) : List Event :=
  [⟨p.entry + 196, 4, []⟩]

theorem relative_index (e : Loaded load a) (k : Building a i 9 s 196) :
    ∃ t, Runs a (relativeLog (buffers a) ++ indexEvents (buffers a)) s t ∧
      Control a (staged false a.input.layout (original a) (request a) i) t ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 220 ∧
      t.mem.read64 (outputCell (buffers a)) = BitVec.ofNat 64 i ∧
      reg t 19 = ptr (buffers a) a.input.layout.base.conn := by
  let c := k.control
  have p49 := c.atPC (off := 196) k.pc
  let u50 := opcb1b02c9 s
  have r49 := site49 e p49
  have p50 : At a u50 200 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  have val : reg u50 9 = BitVec.ofNat 64 (a.input.layout.base.slot i) := by
    change reg s 22 - reg s 27 = _
    rw [k.slot,c.state,ptr]
    bv_omega
  have ctl : Control a (staged false a.input.layout (original a) (request a) i) u50 :=
    ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩
  have path : Runs a (relativeLog (buffers a)) s u50 := by
    have h := r49
    simp only [observe,List.cons_append,List.nil_append] at h
    exact h
  obtain ⟨t,r,rest⟩ := lookup_index e ctl p50.pc val
    k.conn (ready_index false (p := buffers a) a.input i) k.ok
  exact ⟨t,path.append r,rest⟩

def publishLog (p : Buffers) (l : Layout) : List Event :=
  [⟨p.entry + 220, 4, [(.read, outputCell p, 8)]⟩,
   ⟨p.entry + 224, 4, [(.write, ptr p l.base.conn + 2184, 8)]⟩]

theorem publish (e : Loaded load a) (c : Control a (staged false a.input.layout (original a) (request a) i) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 220)
    (got : s.mem.read64 (outputCell (buffers a)) = BitVec.ofNat 64 i)
    (conn : reg s 19 = ptr (buffers a) a.input.layout.base.conn) (ok : i < a.input.layout.count) :
    ∃ t, Runs a (publishLog (buffers a) a.input.layout) s t ∧
      Control a (install a.input.layout (original a) (request a) i) t ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 228 := by
  have p55 := c.atPC (off := 220) pc
  have fit := (Resources.room (p := buffers a) a.input).connection
  have fitW : a.input.layout.base.conn + 2184 + 8 ≤ (buffers a).extent := by omega
  have bound : i < 2^64 := by
    have : a.input.layout.count ≤ 1048576 := a.input.input.bounds.streamBound
    omega
  have loc : s.sp + 104 = outputCell (buffers a) := congrArg (· + 104) c.sp
  let u56 := opf94037e0 s
  have r55 := site55 e p55 (aligned_sp e c.sp) (by rw [loc]; exact c.frame.read e _ _ (.inr (.inr (outputCell_fit e).read)))
  have p56 : At a u56 224 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  have dst : reg u56 19 + 2184 = ptr (buffers a) (a.input.layout.base.conn + 2184) := by
    have eq : reg u56 19 = ptr (buffers a) a.input.layout.base.conn := conn
    rw [eq]
    exact ptr_add _ _ 2184
  have grant : inside (buffers a).stateRegion (reg u56 19 + 2184) 8 :=
    dst.symm ▸ e.geometry.state fitW (by decide)
  have val : reg u56 0 = BitVec.ofNat 64 (i) := by
    change s.mem.read64 (s.sp + 104) = _
    rw [loc,got]
  let u57 := opf9044660 u56
  have r56 := site56 e p56 (c.frame.write e _ _ (.inl grant))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u57) (w := reg u56 0) (.inl grant) rfl
  rw [dst,val] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u57) fitW bound mem
  have p57 : At a u57 228 := by
    refine ⟨?_,c.live,f⟩
    change u56.pc + 4 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  have path := (r55.append r56)
  have storeAddr : reg u56 19 = ptr (buffers a) a.input.layout.base.conn := conn
  simp only [observe,storeAddr,List.cons_append,List.nil_append,loc] at path
  rw [← published false (p := buffers a) a.input.input.bounds]
  exact ⟨u57,path,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state⟩,p57.pc⟩

end Quic.StreamNew.ARM64
