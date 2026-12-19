import Proofs.QuicVgetX86_64
import Proofs.QuicFrameNewCidX86Begin

namespace Quic.FrameNewCid.X86_64

open X86
open Quic.Baseline Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.Vget.X86_64 (carry)

theorem canonicalAt (e : Loaded load a) {i : Nat} (hi : i < 701) :
    canonical (a.b.entry + BitVec.ofNat 64 i) = true :=
  (e.executable _ (e.geometry.site (d := i) (by rw [size]; exact hi))).2

theorem Loaded.cap (e : Loaded load a) : a.input.q.stop < 2^64 := by
  have h := e.geometry.packetCap
  change 48 + a.input.q.stop < 2^64 at h
  omega

def nonemptyLog (p : Buffers) : List Event :=
  [⟨p.entry + 49, 3, []⟩,
   ⟨p.entry + 52, 6, []⟩]

theorem nonempty (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (hi : i < 2^64)
    (q : Reading a xs k i s) (p19 : At a s 49) :
    ∃ t, Runs a (nonemptyLog (buffers a)) s t ∧ Reading a xs k i t ∧
      At a t (if a.input.q.stop ≤ i then 683 else 58) := by
  have z := q
  have h := z.fixed
  have c := h.base
  have left : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
  have right : (BitVec.ofNat 64 a.input.q.stop).toNat = a.input.q.stop := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt e.cap]
  let u20 := op4939f2 s
  have r19 := site15 e p19
  have p20 : At a u20 52 := by
    refine ⟨?_,p19.live,p19.frame⟩
    change s.rip + 3 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  have run := r19.append (site16 e p20)
  have bit : Cc.ae.eval u20.flags = decide (a.input.q.stop ≤ i) := by
    change Cc.ae.eval (Flags.sub .q s.regs.r10 s.regs.rsi s.flags) = _
    by_cases ok : i < a.input.q.stop
    · simp [Cc.eval,carry,z.cursor,h.stop,left,right,ok,Nat.not_le.mpr ok]
    · simp [Cc.eval,carry,z.cursor,h.stop,left,right,ok,Nat.le_of_not_lt ok]
  rw [show op4939f2 s = u20 from rfl] at run
  let t := {u20 with rip := (buffers a).entry + BitVec.ofNat 64 (if a.input.q.stop ≤ i then 683 else 58)}
  have eq : op0f8371020000 u20 = t := by
    unfold op0f8371020000 t
    rw [bit,p20.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 52 + 6+625 =
        a.b.entry + BitVec.ofNat 64 683 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 683) (by decide),if_true]
    by_cases b : a.input.q.stop ≤ i <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,h.words,h.state,h.packet,h.output,h.stop,h.src,h.ptr,h.mask⟩,z.cursor⟩,rfl,c.live,c.frame⟩
  simpa only [observe,nonemptyLog,List.cons_append,List.nil_append,p19.pc,p20.pc] using run

def moreTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 103, 3, []⟩,
   ⟨p.entry + 106, 2, []⟩]

theorem moreTest (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    {v : Address} {endAt : Nat} (cap : endAt < 2^64) (hi : i < 2^64)
    (q : Accumulating a xs k i endAt v s) (p33 : At a s 103) :
    ∃ t, Runs a (moreTestLog (buffers a)) s t ∧ Accumulating a xs k i endAt v t ∧
      At a t (if endAt ≤ i then 125 else 108) := by
  have z := q.partialValue.reading
  have h := z.fixed
  have c := h.base
  have left : (BitVec.ofNat 64 i).toNat = i := by rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
  have right : (BitVec.ofNat 64 endAt).toNat = endAt := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt cap]
  let u34 := op4d39c2 s
  have r33 := site29 e p33
  have p34 : At a u34 106 := by
    refine ⟨?_,p33.live,p33.frame⟩
    change s.rip + 3 = _
    rw [p33.pc,BitVec.add_assoc]
    rfl
  have run := r33.append (site30 e p34)
  have bit : Cc.ae.eval u34.flags = decide (endAt ≤ i) := by
    change Cc.ae.eval (Flags.sub .q s.regs.r10 s.regs.r8 s.flags) = _
    by_cases ok : i < endAt
    · simp [Cc.eval,carry,z.cursor,q.bound,left,right,ok,Nat.not_le.mpr ok]
    · simp [Cc.eval,carry,z.cursor,q.bound,left,right,ok,Nat.le_of_not_lt ok]
  rw [show op4d39c2 s = u34 from rfl] at run
  let t := {u34 with rip := (buffers a).entry + BitVec.ofNat 64 (if endAt ≤ i then 125 else 108)}
  have eq : op7311 u34 = t := by
    unfold op7311 t
    rw [bit,p34.pc]
    have dst : (buffers a).entry + BitVec.ofNat 64 106 + 2+17 =
        a.b.entry + BitVec.ofNat 64 125 := by rw [BitVec.add_assoc,BitVec.add_assoc]; rfl
    simp only [dst,Cpu.setRipChecked,canonicalAt e (i := 125) (by decide),if_true]
    by_cases b : endAt ≤ i <;> simp [b,BitVec.add_assoc]
  rw [eq] at run
  refine ⟨t,?_,⟨⟨⟨⟨⟨c.frame,c.view,c.spill,c.live,c.ambient,c.r14,c.r15,c.sp⟩,h.words,h.state,h.packet,h.output,h.stop,h.src,h.ptr,h.mask⟩,z.cursor⟩,q.partialValue.result⟩,q.bound⟩,rfl,c.live,c.frame⟩
  simpa only [observe,moreTestLog,List.cons_append,List.nil_append,p33.pc,p34.pc] using run


end Quic.FrameNewCid.X86_64
