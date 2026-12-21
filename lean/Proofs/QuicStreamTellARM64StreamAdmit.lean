import Proofs.QuicStreamTellARM64StreamReady

namespace Quic.StreamTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Arm64.State}


variable {a : Invocation os} {out : Address}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.ARM64 (bytes_address MemoryFrame)
open Quic.TPWrite.ARM64 (read_word)
open Quic.HeapFree.Registered (inside)

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

variable {i : Fin 5} {inner : Load os.profile}

theorem AtStream.establishEntry (k : AtStream a i s out) (e : Loaded l a) (z : StreamImage a inner)
    {q : Request} (data : HandleData a.b (bytes s.mem) q) :
    Nonempty (StreamHandle.ARM64.Entry (handleOS os) (handleLoad (a.calls (streamSite os.profile i))) (handleLoad inner) s) := by
  obtain ⟨h⟩ := e.fields
  have g := e.geometry
  have table : inside a.b.state (a.b.arena+928) 8 := g.metadata (d := 928) (by decide)
  have gen := g.generationInside.2
  have initial := k.input g data
  have apart := g.handleSeparate k.dst
  have pc := (handleLoadEntry (a.calls (streamSite os.profile i))).trans (streamEntry e i)
  have frame : StreamHandle.ARM64.frame s = handleFrame os.profile a.b := by
    rw [StreamHandle.ARM64.frame,k.sp];rfl
  have sz : os.profile.stack = 0 := by cases os <;> rfl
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
  have word (j : Fin 4) := (g.handleWord (d := 8*j.val) (by omega)).1
  refine ⟨{
    toSetupEntry := ⟨k.pc.trans pc.symm,k.live,by rw [pc];exact wrapper,
      by rw [k.sp];exact g.nested_aligned.trans sz,
      by rw [frame];exact fun j => k.frame.write e _ _ (.inr (.inr (.inr (word j)))),
      by rw [frame,pc];exact shell⟩
    tableReadable := by rw [k.base];exact k.frame.read e _ _ (.inl table)
    streamReadable := by rw [k.slot];exact k.frame.read e _ _ (.inl gen)
    outputWritable := by rw [k.output];exact k.frame.write e _ _ (.inr (.inl k.dst))
    stackReadable := by
      rw [frame]
      exact fun j => k.frame.read e _ _ (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (word j)))))
    outputStack := by rw [frame,k.output];exact output
    outputStackBytes := by rw [frame,k.output];exact record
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

end Quic.StreamTell.ARM64
