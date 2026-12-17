import Proofs.QuicOnOpenStreamX86Scope

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.Slot.Registered (Obs)

theorem LookupExit.control (e : Loaded load a) (k : LookupReady a s) (h : LookupExit a s t) :
    Control a (original a) t := by
  have view := h.unchanged.view e.geometry k.held.view
  have spill := spill_after e k h.unchanged
  exact ⟨h.frame,view,spill,h.live,h.ambient.trans k.held.ambient,
    ⟨(h.regs .r12 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.1,
      (h.regs .r13 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.2.1,
      (h.regs .r14 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.2.2.1,
      (h.regs .r15 (by simp [HeapAlloc.X86_64.preserved])).trans k.held.reserved.2.2.2⟩,
    h.sp.trans (lookup_stack k),(h.regs .rbx (by simp [HeapAlloc.X86_64.preserved])).trans k.held.state,
    (h.regs .rbp (by simp [HeapAlloc.X86_64.preserved])).trans k.held.actions,
    event_after e k h.unchanged⟩

def LookupLog (a : Invocation os) (es : List Obs) := ∃ s t, lookupWitness a s t es

theorem lookup_length {es} (h : LookupLog a es) : es.length ≤ 36 := by
  obtain ⟨s,t,d,_,_,_,_,_,w⟩ := h
  refine Nat.le_trans w.bound ?_
  change Lookup.limit (lookupOS os).profile .connection ≤ 36
  cases os <;> decide +kernel

theorem lookup_trace {a' : Invocation os} {es fs} (l : LookupLog a es) (r : LookupLog a' fs)
    (eq : a.b = a'.b) (pub : Public a.x a'.x) : es = fs := by
  obtain ⟨_,_,d,_,db,_,_,da,w⟩ := l
  obtain ⟨_,_,f,_,fb,_,_,fa,z⟩ := r
  obtain ⟨xs,one,t1⟩ := w.trace
  obtain ⟨ys,two,t2⟩ := z.trace
  have same : d.d.b = f.d.b := by rw [db,fb,eq]
  have agree := lookup_public same da fa pub
  have e := Lookup.nestedTrace (Quic.Lookup.X86_64.model (lookupOS os) .connection).child (Slot.X86_64.equal (lookupOS os)) agree one two
  rw [t1,t2,e]
  exact congrArg (fun b => (Quic.Lookup.X86_64.model (lookupOS os) .connection).trace b ys) same

def lookupLog (b : Buffers) (es : List Obs) :=
  (entryLog b).map Observation.step ++ [.conn es]

theorem execute_lookup (e : Loaded load a) :
    ∃ t es, Route engine os.profile a.b (children a) (lookupLog a.b es) a.initial t ∧
      LookupLog a es ∧ Control a (original a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 33 ∧
      wordAt (bytes t.mem) (a.b.request os.profile) = a.x.offset := by
  obtain ⟨s,path,k⟩ := to_lookup e
  obtain ⟨d,ds,db,dl,dc,dv⟩ := lookup_call e k
  obtain ⟨t,es,w⟩ := Quic.Lookup.X86_64.total (lookupOS os) .connection d
  have witness : lookupWitness a s t es := ⟨d,ds,db,dl,dc,dv,w⟩
  have h := lookup_exit e k d ds db dv w
  have ran := lookup_route (congrArg some k.pc) witness
  exact ⟨t,es,.append (.block path (entry_scope e)) ran,⟨s,t,witness⟩,
    h.control e k,h.pc,h.offset⟩

end Quic.OnOpenStream.X86_64
