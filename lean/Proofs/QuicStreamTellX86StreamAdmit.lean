import Proofs.QuicStreamTellX86StreamReady

namespace Quic.StreamTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Cpu}


variable {a : Invocation os} {out : Address}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.X86_64 (bytes_address)
open Quic.TPWrite.X86_64 (read_word)
open Quic.HeapFree.Registered (inside)

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

variable {i : Fin 5} {inner : Load os.profile}

theorem AtStream.establishEntry (k : AtStream a i s out) (e : Loaded l a) (z : StreamImage a inner)
    {q : Request} (data : HandleData a.b (bytes s.mem) q) :
    Nonempty (StreamHandle.X86_64.Entry (handleOS os) (handleLoad (a.calls (streamSite os.profile i))) (handleLoad inner) s) := by
  obtain ⟨h⟩ := e.fields
  have g := e.geometry
  have table : inside a.b.state (a.b.arena+928) 8 := g.metadata (d := 928) (by decide)
  have gen := g.generationInside.2
  have initial := k.input g data
  have apart := g.handleSeparate k.dst
  have pc := (handleLoadEntry (a.calls (streamSite os.profile i))).trans (streamEntry e i)
  have frame : StreamHandle.X86_64.protectedStack s = handleFrame os.profile a.b := by
    rw [StreamHandle.X86_64.protectedStack,k.sp];rfl
  have sz : os.profile.stack = 8 := by cases os <;> rfl
  have stack := g.handleScratch
  have record := g.handleRecord k.dst
  have output := g.recordStack k.dst
  rw [sz] at stack record output
  have shell := g.apartHandle z.valid (fun v hit => (z.fixed _ (.inl hit)).2.2.2)
  have nested := g.apartHandle z.nested (fun v hit => (z.fixed _ (.inr hit)).2.2.2)
  have target := g.apartRecord z.valid (fun v hit => (z.fixed _ (.inl hit)).2.1) k.dst
  have core := g.apartRecord z.nested (fun v hit => (z.fixed _ (.inr hit)).2.1) k.dst
  obtain ⟨slide,entry,site⟩ := z.link.relocate e.located e.link i
  obtain ⟨wrapper,callee⟩ := k.image z
  have resume := e.located.resume e.link e.incoming.1 g (streamSite os.profile i)
  have canon : canonical (continuation (a.calls (streamSite os.profile i))) = true := by
    apply (e.executable _ _).2
    unfold Executable Region.Contains
    unfold inside at resume
    omega
  have wrapExec := fun j (hj : j < 48) => z.exec _ (.inl (offset_in z.valid
    (a := a.b.child .streamHandle) (w := 48) (by simp [HeapAlloc.Registered.inside,streamCode]) hj))
  have innerExec := fun j (hj : j < 57) => z.exec _ (.inr (offset_in z.nested
    (a := inner.actualEntry) (w := 57) (by simp [HeapAlloc.Registered.inside,innerCode]) hj))
  have gap : inner.actualEntry = a.b.child .streamHandle - 240 := by cases os <;> exact entry
  have start : canonical inner.actualEntry = true := by simpa using (innerExec 0 (by decide)).2
  refine ⟨{
    readable := a.readable
    writable := a.writable
    executable := a.executable
    toSetupEntry := ⟨k.pc.trans pc.symm,k.live,by rw [pc];exact wrapper,
      by rw [pc,k.sp];exact shell,by rw [pc,← gap];exact start⟩
    returnCanonical := by rw [← handleTarget];exact canon
    innerReturnCanonical := by rw [pc];exact (wrapExec 43 (by decide)).2
    directionClear := k.df
    stackAligned := by rw [k.sp];exact g.nested_aligned.trans sz
    nestedCanonical := by rw [handleLoadEntry];exact fun j hj => (innerExec j hj).2
    tableReadable := by rw [k.base];exact fun _ hj => (e.readable _ (.inl (offset_in g.state table hj))).1
    streamReadable := by rw [k.slot];exact fun _ hj => (e.readable _ (.inl (offset_in g.state gen hj))).1
    outputWritable := by rw [k.output];exact fun _ hj => (e.writable _ (.inr (.inl (offset_in g.list k.dst hj)))).1
    stackReadable := by
      rw [frame]
      exact fun _ hj => (e.readable _ (.inr (.inr (.inr (submem (Geometry.scratchStack _ _)
        (offset_in g.scratch stack hj)))))).1
    stackWritable := by
      rw [frame]
      exact fun j hj => (e.writable _ (.inr (.inr (.inr
        (offset_in g.scratch stack (show j < 32+8 by omega)))))).1
    wrapperExecutable := by rw [pc];exact fun j hj => (wrapExec j hj).1
    nestedExecutable := by rw [handleLoadEntry];exact fun j hj => (innerExec j hj).1
    outputStack := by rw [frame,k.output];exact record
    caller := k.linked e
    nestedEntry := by cases os <;> exact z.link.entry
    nestedCall := by cases os <;> exact z.link.site
    nestedSlide := by cases os <;> exact slide
    nestedActualEntry := by rw [handleLoadEntry,pc];cases os <;> exact entry
    nestedActualCall := by rw [pc];cases os <;> exact site
    nestedCode := by cases os <;> exact callee
    layout := by rw [initial,k.base,k.output];exact h.streamLayout g k.dst _
    returnAddress := k.link.trans (handleTarget _)
    stackLimit := by rw [k.sp];exact g.childLower
    stackExtent := by rw [frame];exact subvalid g.scratch stack
    tableAligned := by rw [k.base];exact g.tableAlignment (d := 928) (by decide) (by decide)
    streamAligned := by rw [k.slot];exact g.streamBaseAligned
    outputAligned := by rw [k.output];exact k.aligned
    tableExtent := by rw [k.base];exact subvalid g.state table
    streamExtent := by rw [k.slot];exact subvalid g.state gen
    outputExtent := by rw [k.output];exact subvalid g.list k.dst
    codeExtent := by rw [pc];exact z.valid
    nestedExtent := by rw [handleLoadEntry];exact z.nested
    stackTable := by rw [k.base,frame];exact g.stateHandle table
    stackStream := by rw [k.slot,frame];exact g.stateHandle gen
    stackCallee := by rw [handleLoadEntry,frame];exact nested
    outputTable := by rw [k.output,k.base];exact fun v hit v' => apart v hit (submem table v')
    outputWrapper := by rw [pc,k.output];exact target
    outputCallee := by rw [handleLoadEntry,k.output];exact core
  }⟩

theorem AtStream.run (k : AtStream a i s out) (e : Loaded l a) (z : StreamImage a inner)
    {q : Request} (data : HandleData a.b (bytes s.mem) q) :
    ∃ es t, StreamRun a inner i out s t es := by
  obtain ⟨entry⟩ := k.establishEntry e z data
  exact streamTotal entry ⟨k.base,k.slot,k.output,k.sp⟩

end Quic.StreamTell.X86_64
