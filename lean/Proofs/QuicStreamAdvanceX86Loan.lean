import Proofs.QuicStreamAdvanceWindow
import Proofs.QuicStreamAdvanceX86Unlink
import Expected.QuicStreamAdvanceX86Services
import Proofs.QuicStreamAdvanceDeletion
import Proofs.QuicRangesRemoveX86Baseline


namespace Quic.StreamAdvance.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAdvance.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
set_option maxRecDepth 32000
set_option maxHeartbeats 4400000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l d : Load os.profile} {s : Cpu}

open Quic.HeapAlloc (Heap Write readLE)
open Quic.RangesAdd (Interval readWord)
open Quic.HeapFree.Registered (Access)
open Quic.HeapFree.X86_64 (ambient preserved)
variable {p : Buffers} {t : Cpu} {m : Bytes} {i : Nat}

structure CallReady {os : OS} (a : Invocation os) (ready : Cpu) (off : Nat) : Prop where
  pc : ready.rip = a.callee.actualEntry
  sp : ready.regs.rsp = frame (buffers a)
  live : ready.ms = none
  regs : ∀ r, preserved r → ready.regs.get r = a.initial.regs.get r
  env : ambient ready = ambient a.initial
  memory : MemoryFrame (allowed os (buffers a)) a.initial.mem ready.mem
  saved : Saved (buffers a) (offsetWord (bytes a.initial.mem) (buffers a)) ready.mem
  arg0 : ready.regs.rdi = (buffers a).state
  arg1 : ready.regs.rsi = nestedOffset (buffers a)
  ret : ready.mem.readSize .q ready.regs.rsp = (buffers a).entry + 168
  word : (ready.mem.readSize .q ready.regs.rsi).toNat = off

def loanTrace (p : Buffers) (k : Nat) : List Event :=
  [⟨addr p.entry 153,5,[(.write,frame p + 24,8)]⟩,
   ⟨addr p.entry 158,5,[]⟩,
   ⟨addr p.entry 163,5,[(.write,frame p + 0,8)]⟩]

theorem loanTraceSafe (g : Geometry os.profile p) {k : Nat} (fit : k + streamBytes ≤ p.extent) :
    ∀ ev ∈ loanTrace p k, localEvent os.profile p ev := by
  intro ev mem
  simp only [loanTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · apply siteBound g 153 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (stackRoom g 24 8 (by decide) (by decide))
  · apply siteBound g 158 5 (by decide) (by decide)
    simp
  · apply siteBound g 163 5 (by decide) (by decide)
    simp only [List.forall_mem_singleton]
    exact Or.inr (stackRoom g 0 8 (by decide) (by decide))

theorem heapLoan (e : Loaded l a) (ctl : Control a s) (pc : Located a s 153)
    (view : View (buffers a) (arena a s) m) {off : Nat} (held : Held a s off)
    (small : off < 2^64) :
    ∃ t, Segment a d (loanTrace (buffers a) (streamKey a)) s t ∧
      CallReady a t off ∧ View (buffers a) (arena a t) m := by
  let p := buffers a
  have safe := loanTraceSafe e.geometry (tableFit a)
  have g := e.geometry
  let u := scalar p.entry s 153
  let w := scalar p.entry u 158
  let t := scalar p.entry w 163
  have ent : p.entry = l.actualEntry := by change a.caller.actualEntry = _;rw [e.caller]
  have sp : s.regs.rsp + 16 = frame p + 24 := by rw [ctl.sp,workingStack,BitVec.add_assoc];rfl
  have sp' : w.regs.rsp - 8 = frame p := by
    change s.regs.rsp - 8 = _
    rw [ctl.sp,workingStack,BitVec.add_sub_cancel]
  have zero : frame p + BitVec.ofNat 64 0 = frame p := BitVec.add_zero _
  have mu : u.mem = s.mem.writeSize .q (frame p + BitVec.ofNat 64 24) (BitVec.ofNat 64 off) := by
    change s.mem.writeSize .q (s.regs.rsp+16) s.regs.rdx = _
    rw [sp,held.offset];rfl
  have mt : t.mem = u.mem.writeSize .q (frame p + BitVec.ofNat 64 0) (addr p.entry 168) := by
    change u.mem.writeSize .q (w.regs.rsp-8) _ = _
    rw [sp',zero]
  have s1 : MemoryFrame (p.stackWrite os.profile).Contains s.mem u.mem := by
    rw [mu];exact stack_store g _ 24 (by decide) _
  have s2 : MemoryFrame (p.stackWrite os.profile).Contains u.mem t.mem := by
    rw [mt];exact stack_store g _ 0 (by decide) _
  have memory := ctl.memory.trans ((s1.trans s2).weaken fun _ h => Or.inr h)
  have mid := (s1.weaken (more := allowed os p) fun _ h => Or.inr h).image (ctl.image e)
    (wrapper_outside g)
  have path : Steps p.entry p.heapEntry (loanTrace p (streamKey a)) s t := by
    have code := canonical_code e
    have exec := simpleStep (t := t) e ctl pc (by decide) (by decide)
      (scalarStep (s := u) 158 (by decide) mid rfl ctl.live code (by intro h;contradiction) (by intro h;contradiction)
        (scalarStep (s := w) 163 (by decide) mid rfl ctl.live code (fun _ => canonical_release e)
          (by intro h;contradiction) (.stop t)))
    simpa only [observe,loanTrace,sp,sp',show frame p + 0 = frame p by bv_omega] using exec
  have req : t.regs.rsi = frame p + BitVec.ofNat 64 24 := sp
  refine ⟨t,Segment.straight path safe,
    ⟨?_,sp',ctl.live,?_,ctl.ambient,memory,?_,held.state,req,?_,?_⟩,?_⟩
  · change p.entry + 168 - 48680 = _
    rw [ent,(actual_release e).2.1]
  · intro r h
    refine Eq.trans ?_ (ctl.regs r h)
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [mt,mu];exact (ctl.saved.stackWrite g 24 (by decide) _).stackWrite g 0 (by decide) _
  · rw [mt,show t.regs.rsp = frame p from sp']
    have eq := stack_written g u.mem 0 (by decide) (addr p.entry 168)
    rw [zero] at eq ⊢
    exact eq
  · rw [mt,req,stack_keep g _ 24 0 (by decide) (by decide) (by decide),mu,
      stack_written g _ 24 (by decide),BitVec.toNat_ofNat,Nat.mod_eq_of_lt small]
  · exact View.trans ((s1.trans s2).state g.stateValid (fun q hit bad =>
      g.stateApart _ List.mem_cons_self q hit (write_is_readable_stack os _ _ bad))) view

end Quic.StreamAdvance.X86_64
