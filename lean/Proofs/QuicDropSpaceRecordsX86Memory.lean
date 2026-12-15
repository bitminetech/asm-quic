import Proofs.QuicRingTidyX86Bytes
import Proofs.QuicTPIntX86_64Width
import Proofs.QuicDropSpaceRecordsX86Geometry
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 6500000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}


open Quic.TPInt.X86_64 (read_write_word)

def savedValue (s : Cpu) : Nat → Val
  | 0 => s.regs.rbx
  | 1 => s.regs.rbp
  | 2 => s.regs.r12
  | 3 => s.regs.r13
  | 4 => s.regs.r14
  | _ => s.regs.r15

def slot (k : Public) (i : Nat) := addr (fp k) (104-8*i)

structure Context (c : Call os) (d : Bytes) (n : Nat) (m : Mem) : Prop where
  frame : Unchanged c.a.b c.s.mem m
  state : Mirrors m.read c.a.b.ram d
  input : Mirrors m.read c.a.b.input c.a.raw
  saved : ∀ j < n, m.readSize .q (slot c.key j) = savedValue c.s j

variable {n : Nat}

theorem Context.init (c : Call os) : Context c c.a.data 0 c.s.mem :=
  ⟨fun _ _ _ => rfl,c.data,c.request,fun j h => by omega⟩

theorem Context.code (h : Context c d n m) : Code c.a.b m := h.frame.code c

theorem Context.link (h : Context c d n m) : m.readSize .q c.a.b.sp = c.a.b.ret := by
  refine Eq.trans ?_ c.link
  apply Mem.readN_congr
  intro j hj
  change j < 8 at hj
  have fit := c.slot (i := 112) (by decide)
  have top : addr (fp c.key) 112 = c.a.b.sp := by simp [addr,fp,Call.key,Registered.Input.key];bv_omega
  rw [top] at fit
  have inside := fit.atByte c.fs j hj
  refine h.frame _ (fun bad => c.noAlias _ bad inside) ?_
  have upper := c.fs
  change (fp c.key).toNat+120 ≤ 2^64 at upper
  have low := c.low
  rw [c.fpNat] at upper
  change ¬ (scratch c.a.b).Contains (addr c.a.b.sp j)
  have endFrame : (scratch c.a.b).base.toNat + (scratch c.a.b).size = c.a.b.sp.toNat := by
    change (fp c.key).toNat+112 = _
    rw [c.fpNat];omega
  intro bad
  have last := Nat.lt_of_lt_of_eq bad.2 endFrame
  simp only [addr,BitVec.toNat_add,BitVec.toNat_ofNat] at last
  omega

theorem Context.push (h : Context c d n m) (hn : n ≤ 6) (j : Nat) (hj : j+8*n+8 ≤ 112)
    (v : Val) : Context c d n (m.writeSize .q (addr (fp c.key) j) v) := by
  have fit := c.slot (i := j) (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · intro p ram frame
    refine (writeOther _ _ _ _ 8 ?_).trans (h.frame p ram frame)
    intro i hi eq
    subst p
    have short : (scratch c.a.b).Valid := by
      have fs := c.fs
      simp only [Region.Valid,scratch,stack] at *
      omega
    exact frame ((fits short (i := j) (n := 8) (by change j+8 ≤ 112;omega) (by decide)).atByte short i hi)
  · rw [RingTidy.X86_64.writeWord]
    exact h.state.other c.valid.ext v (fun i hi hi' => c.noAlias _ hi' (fit.atByte c.fs i hi))
  · rw [RingTidy.X86_64.writeWord]
    exact h.input.other c.fi v (fun i hi hi' => c.reqSeparate _ hi' (fit.atByte c.fs i hi))
  · intro i hi
    rw [slot,readOther _ _ _ _ _ (by omega) (by omega)]
    exact h.saved i hi

theorem Context.save (h : Context c d n m) (hn : n < 6) :
    Context c d (n+1) (m.writeSize .q (slot c.key n) (savedValue c.s n)) := by
  have prior := h.push (by omega) (104-8*n) (by omega) (savedValue c.s n)
  refine ⟨prior.frame,prior.state,prior.input,?_⟩
  intro j hj
  by_cases same : j = n
  · subst j;exact read_write_word _ _ _
  · exact prior.saved j (by omega)

theorem Context.load (h : Context c d n m) {i : Nat} (hi : i+8 ≤ c.a.b.extent) :
    m.readSize .q (offset c.a.b.state i) = w (readWord d i) := by
  rw [RingTidy.X86_64.readWord]
  exact h.state.read c.valid.ext hi

theorem Context.store (h : Context c d 6 m) {i : Nat} (hi : i+8 ≤ c.a.b.extent)
    {x : Nat} (hx : x < 2^64) :
    Context c (writeWord d i x) 6 (m.writeSize .q (offset c.a.b.state i) (w x)) := by
  have fit := c.fitsRAM hi
  refine ⟨?_,?_,?_,?_⟩
  · intro p ram frame
    refine (writeOther _ _ _ _ 8 ?_).trans (h.frame p ram frame)
    intro j hj eq
    subst p;exact ram (fit.atByte c.valid.ext j hj)
  · rw [RingTidy.X86_64.writeWord]
    exact h.state.store c.valid.ext hi x hx
  · rw [RingTidy.X86_64.writeWord]
    have dis := c.valid.layout.requestSeparate
    rw [c.valid.state,c.valid.input] at dis
    exact h.input.other c.fi _ (fun j hj hj' => dis _ (fit.atByte c.valid.ext j hj) hj')
  · intro j hj
    have dis := separate c.valid.ext c.fs c.noAlias fit (c.slot (i := 104-8*j) (by omega))
    refine Eq.trans ?_ (h.saved j hj)
    apply Mem.readN_congr
    intro a ha
    exact writeOther _ _ _ _ 8 (fun k hk => Ne.symm (dis k hk a ha))

theorem Context.header (h : Context c d n m) {i : Nat} (hi : i+8 ≤ 2520) :
    m.readSize .q (connection c.key + w i) = w (readWord d (c.a.q.connection+i)) := by
  change m.readSize .q (conn c.a.b c.a.q + w i) = _
  rw [conn,Registered.add]
  exact h.load (by have := c.valid.room;omega)

end Quic.DropSpaceRecords.X86_64
