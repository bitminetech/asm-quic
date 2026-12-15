import Proofs.QuicHistoryReserveTraces
import Expected.QuicHistoryReserveX86_64
import Proofs.QuicHistoryReserveX86Load
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveX86First

namespace Quic.HistoryReserve.X86_64
open X86 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : Cpu}

theorem profileStack (os : OS) : os.profile.stack = 8 := by cases os <;> rfl
theorem stackFrame (os : OS) (b : Buffers) : b.stack os.profile = stack b := by cases os <;> rfl

theorem ramRead (c : Call os) {v} (h : c.d.b.ram.Contains v) :
    c.d.loan.readable v ∧ canonical v = true :=
  ⟨(c.d.valid.reads _ (by simp) _ h).1,c.canonicalAddress _ (by simp) _ h⟩

theorem stackRead (c : Call os) {v} (h : (c.d.b.stack os.profile).Contains v) :
    c.d.loan.readable v ∧ canonical v = true :=
  ⟨(c.d.valid.reads _ (by simp) _ h).1,c.canonicalAddress (stack c.d.b) (by simp) _
    (by rwa [← stackFrame os])⟩

theorem codeCanonical (c : Call os) {r : Region} (mem : r ∈ c.d.b.images os.profile)
    {v} (h : r.Contains v) : canonical v = true :=
  c.canonicalAddress _ (List.mem_append_right _ mem) _ h

def allocInvocation (c : Call os) (s : Cpu) : HeapAlloc.X86_64.Invocation :=
  ⟨s,c.d.b.extent,c.d.loan.readable,c.d.loan.exclusive⟩

theorem allocEntry (pc : s.rip = c.d.b.allocator) (live : s.ms = none)
    (code : Code c.d.b s.mem)
    (image : Holds s.mem.read (c.d.b.code os.profile) (text os.profile))
    (args : HeapAlloc.X86_64.buffers c.d.allocLoad.actualEntry (allocInvocation c s) = c.d.allocBuffers)
    (heap : Nonempty (HeapAlloc.Heap (HeapAlloc.Registered.stateBytes (bytes s.mem) c.d.allocBuffers)
      c.d.allocBuffers.extent)) :
    HeapAlloc.X86_64.LoadedEntry c.d.allocLoad (allocInvocation c s) := by
  have link := c.data.loaded
  have both := allocLink (d := c.d) link image
  have ab := argBounds os.profile
  have rq := slotWithin c.d (i := argumentOffset os.profile) (by omega)
  have pl := slotWithin c.d (i := argumentOffset os.profile+8) (by omega)
  have child := childWithin c.d
  have al := stackAlign c.d
  rw [profileStack] at al child
  have st := congrArg HeapAlloc.Registered.Buffers.stack args
  change s.regs.rsp = (c.d.b.stack os.profile).base at st
  refine ⟨pc.trans link.allocatorPC.symm,live,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [link.allocatorPC];exact code.allocator
  · rw [args];exact both.2
  · rw [args,show HeapAlloc.X86_64.image.length = Registered.allocSize os.profile by cases os <;> rfl,
      ← profileStack os]
    exact both.1
  · rw [args];exact heap
  · rw [args]
    rintro v (h | h | h)
    · exact ramRead c h
    · exact stackRead c (rq.contains h)
    · exact stackRead c (child.contains h)
  · rw [args]
    rintro v (h | h)
    · exact ⟨c.d.valid.writes c.d.b.ram (by simp) _ h,(ramRead c h).2⟩
    · have vf : Within c.d.allocBuffers.payloadRegion (c.d.b.frame os.profile) := by
        refine ⟨pl.1,?_⟩
        have atSlot := slotNat c.d (i := argumentOffset os.profile+8) (by omega)
        have room : argumentOffset os.profile + 8 + 8 ≤ frameSize os.profile := by cases os <;> decide
        change (slot c.d.b os.profile (argumentOffset os.profile+8)).toNat + 8 ≤
          (c.d.b.stack os.profile).base.toNat + frameSize os.profile
        omega
      exact ⟨c.d.valid.writes _ (by simp) _ (vf.contains h),(stackRead c (pl.contains h)).2⟩
  · exact (congrArg (fun x : Address => x.toNat % 16) st).trans al
  · intro off site
    have mem : c.d.b.allocText os.profile ∈ c.d.b.images os.profile :=
      List.mem_cons_of_mem _ List.mem_cons_self
    rw [link.allocatorPC]
    apply codeCanonical c mem
    exact contains (c.d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1
      (by rw [allocSize];exact of_decide_eq_true (List.all_eq_true.mp allocSite _ site))
  · exact codeCanonical c List.mem_cons_self
      (extractFragment (d := c.d) link link.allocation image).resume

theorem freeEntry {a : HeapFree.X86_64.Invocation} (init : a.initial = s)
    (reads : a.readable = c.d.loan.readable) (writes : a.writable = c.d.loan.exclusive)
    (exec : a.executable = c.d.loan.executable) (direction : s.flags.df = false)
    (pc : s.rip = c.d.b.release) (live : s.ms = none)
    (code : Code c.d.b s.mem)
    (image : Holds s.mem.read (c.d.b.code os.profile) (text os.profile))
    (args : HeapFree.X86_64.buffers c.d.freeLoad.actualEntry a = c.d.freeBuffers)
    (valid : HeapFree.Registered.validOffset (bytes a.initial.mem)
      (HeapFree.X86_64.buffers c.d.freeLoad.actualEntry a) a.heap) :
    HeapFree.X86_64.LoadedEntry c.d.freeLoad a := by
  subst s
  have link := c.data.loaded
  have both := freeLink (d := c.d) link image
  have ab := argBounds os.profile
  have rq := slotWithin c.d (i := argumentOffset os.profile+16) (by omega)
  have child := childWithin c.d
  have al := stackAlign c.d
  rw [profileStack] at al child
  have st := congrArg HeapFree.Registered.Buffers.stack args
  change a.initial.regs.rsp = (c.d.b.stack os.profile).base at st
  refine ⟨pc.trans link.releasePC.symm,live,?_,?_,?_,?_,?_,?_,direction,?_,?_,?_,?_⟩
  · rw [link.releasePC];exact code.release
  · rw [args];exact both.2
  · rw [args,show HeapFree.X86_64.image.length = Registered.freeSize os.profile by cases os <;> rfl,
      ← profileStack os]
    exact both.1
  · exact valid
  · rw [args,reads]
    rintro v (h | h | h)
    · exact ramRead c h
    · exact stackRead c (rq.contains h)
    · exact stackRead c (child.contains h)
  · rw [args,writes]
    exact fun v h => ⟨c.d.valid.writes c.d.b.ram (by simp) _ h,(ramRead c h).2⟩
  · exact (congrArg (fun x : Address => x.toNat % 16) st).trans al
  · intro off site
    have mem : c.d.b.freeText os.profile ∈ c.d.b.images os.profile :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    have loaded := c.d.valid.loaded _ (List.mem_cons_of_mem _ mem)
    rw [exec,link.releasePC]
    exact loaded.2.2.2.2 _ (contains loaded.1
      (by rw [freeSize];exact site))
  · intro off site
    have mem : c.d.b.freeText os.profile ∈ c.d.b.images os.profile :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
    rw [link.releasePC]
    apply codeCanonical c mem
    exact contains (c.d.valid.loaded _ (List.mem_cons_of_mem _ mem)).1
      (by rw [freeSize];exact of_decide_eq_true (List.all_eq_true.mp freeSite _ site))
  · exact codeCanonical c List.mem_cons_self
      (extractFragment (d := c.d) link link.release image).resume

end Quic.HistoryReserve.X86_64
