import Proofs.QuicOnOpenStreamX86Ready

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

open Quic.StreamFree.Registered (subinside)
open Quic.Lookup.X86_64 (Call)

theorem stack_entry (k : LookupReady a s) :
    s.regs.rsp = (a.b.connBuffers os.profile).low + 16 := by
  rw [k.sp]
  cases os <;> change frameBase a.b - 8 = frameBase a.b - 8 - 16 + 16 <;> bv_omega


theorem lookup_canon (e : Loaded load a) :
    let b := a.b.connBuffers os.profile
    ∀ r ∈ [b.ram,b.input,b.result,b.stack os.profile,
      b.incoming os.profile (connSite os.profile),b.code os.profile .connection,b.callee os.profile],
      ∀ v, r.Contains v → canonical v = true := by
  intro b r h v hit
  simp only [List.mem_cons] at h
  rcases h with rfl|rfl|rfl|rfl|text
  · exact (e.readable v (.inr (.inl hit))).2
  · exact (e.readable v (.inl (submem e.geometry.handle hit))).2
  · exact (e.writable v (.inr (.inr (submem e.geometry.outputFit hit)))).2
  · exact (e.readable v (.inr (.inr (.inr
      (submem (Geometry.inStack e.geometry.lookupStack.1) hit))))).2
  · obtain ⟨image,mem,fit⟩ := e.geometry.textRange (r := r) (by
      simp only [List.mem_cons]; exact text)
    exact (e.executable v ⟨image,mem,submem fit hit⟩).2

theorem lookup_ret (e : Loaded load a) :
    canonical (a.b.connBuffers os.profile).ret = true :=
  (e.executable _ ⟨_,by simp [Buffers.images],e.geometry.connReturn⟩).2

def dataAt (e : Loaded load a) (k : LookupReady a s) :
    Lookup.Data os.profile .connection :=
  lookupData e.link e.located e.incoming.1 e.geometry (k.held.view.transfer e.geometry e.input)
    (Quic.Lookup.X86_64.header s.mem a.b.state)

theorem lookup_call (e : Loaded load a) (k : LookupReady a s) :
    ∃ d : Call (lookupOS os) .connection, d.s = s ∧ d.d.b = a.b.connBuffers os.profile ∧
      d.d.l = lookupLoad os a.calls.conn ∧ d.d.ch = lookupLoad os a.calls.slot ∧
      Slot.Registered.Agrees (lookupValues a.x) d.d.v := by
  have f := k.held.frame
  have code := Framed.text e f
  have words := lookup_words e k.held.view
  have headers := lookup_header e k.held.view
  have base := stack_entry k
  have loaded : Lookup.Loaded (dataAt e k) s.mem.read :=
    ⟨code.lookup.1,code.lookup.2.1,code.lookup.2.2⟩
  have link : s.mem.readSize .q ((a.b.connBuffers os.profile).low + 16) =
      (a.b.connBuffers os.profile).ret := by
    rw [← base,k.sp,k.link]
    cases os <;> rfl
  have df : s.flags.df = false := (congrArg Prod.fst k.held.ambient).trans e.direction
  have canon := lookup_canon e
  cases os <;>
    exact ⟨⟨dataAt e k,s,loaded,k.pc,k.held.live,base,k.state,k.handle,k.output,
      link,words.1,words.2.1,words.2.2,rfl,df,canon,lookup_ret e⟩,rfl,rfl,rfl,rfl,headers⟩

end Quic.OnOpenStream.X86_64
