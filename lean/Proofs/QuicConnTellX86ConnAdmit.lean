import Proofs.QuicConnTellX86ConnReady

namespace Quic.ConnTell.X86_64
variable {closing : Bool}
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.ConnHandle.Registered (TraceEvent)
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

theorem AtConn.establishEntry (k : AtConn closing a s out) (e : Loaded l a) (z : ConnImage a)
    {q : Request} (data : HandleData a.b (bytes s.mem) q) :
    (ConnHandle.X86_64.registered (connOS os)).admitted (connLoad (a.calls (connSite os.profile closing))) s := by
  have g := e.geometry
  have table : inside a.b.state (a.b.arena+912) 8 := g.metadata (d := 912) (by decide)
  have initial := k.input g data
  have apart := g.handleSeparate k.dst
  have pos := k.slot
  have base : ConnHandle.X86_64.tablePtr s = a.b.arena+912 := by rw [ConnHandle.X86_64.tablePtr,k.base]
  have entry := (connLoadEntry (a.calls (connSite os.profile closing))).trans (connEntry (closing := closing) e)
  have slot := subinside (Geometry.scratchStack _ _) (nestedSlot g)
  have resume := e.located.resume e.link e.incoming.1 g (connSite os.profile closing)
  have canon : canonical (continuation (a.calls (connSite os.profile closing))) = true := by
    apply (e.executable _ _).2
    unfold Executable Region.Contains
    unfold inside at resume
    omega
  have executable := fun i (hi : i < 40) => z.executable _ (offset_in z.valid
    (a := a.b.child .connHandle) (w := 40) (by simp [HeapAlloc.Registered.inside,connCode]) hi)
  refine ⟨{
    readable := a.readable
    writable := a.writable
    executable := a.executable
    canonicalReturn := by rw [k.link];exact canon
    directionClear := k.df
    stackExtent := by rw [k.sp];exact subvalid g.stack slot
    codeCanonical := by rw [entry];exact fun i hi => (executable i hi).2
    tableReadable := by rw [base];exact fun i hi => (e.readable _ (.inl (offset_in g.state table hi))).1
    generationReadable := by rw [pos];exact fun i hi => (e.readable _ (.inl (offset_in g.state g.generationInside hi))).1
    outputWritable := by rw [k.output];exact fun i hi => (e.writable _ (.inr (.inl (offset_in g.list k.dst hi)))).1
    stackReadable := by rw [k.sp];exact fun i hi => (e.readable _ (.inr (.inr (.inr (.inr (offset_in g.stack slot hi)))))).1
    codeExecutable := by rw [entry];exact fun i hi => (executable i hi).1
    outputStack := by
      rw [k.sp,k.output]
      intro i j hi hj eq
      have hit := offset_in g.stack slot hi
      rw [eq] at hit
      exact (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp) _
        (offset_in g.list k.dst hj) hit
    running := k.live
    code := by rw [entry];exact k.image z
    pc := k.pc.trans entry.symm
    layout := by rw [initial,k.base,k.output];exact data.layout k.dst _
    link := k.link.trans (connTarget _)
    tableAligned := by rw [base];exact g.tableAlignment (d := 912) (by decide) (by decide)
    generationAligned := by rw [pos];exact g.connectionAligned
    outputAligned := by rw [k.output];exact k.aligned
    stackAligned := by rw [k.sp];exact g.nested_aligned.trans (by cases os <;> rfl)
    tableExtent := by rw [base];exact subvalid g.state table
    generationExtent := by rw [pos];exact subvalid g.state g.generationInside
    outputExtent := by rw [k.output];exact subvalid g.list k.dst
    codeExtent := by rw [entry];exact z.valid
    outputTable := by rw [k.output,base];exact fun v hit v' => apart v hit (submem table v')
    outputCode := k.apart e z
    linked := by rw [k.output];exact k.linked e
  }⟩

end Quic.ConnTell.X86_64
