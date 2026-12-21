import Expected.QuicStreamTellARM64StreamCall
import Proofs.QuicStreamHandleARM64Call
import Proofs.QuicStreamTellHandleWindow

namespace Quic.StreamTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {a : Invocation os} {l inner : Load os.profile} {s t u : Arm64.State}
  {i : Fin 5} {out : Quic.Baseline.Address} {es : StreamLog}

theorem streamEntry (e : Loaded l a) (j : Fin 5) :
    (a.calls (streamSite os.profile j)).actualEntry = a.b.child .streamHandle := by
  have h := e.located.child (streamSite os.profile j)
  rw [(streamWindow _ _).1] at h
  exact h.symm

private theorem wrapperUnique {base : Address} {left right : StreamLog}
    (one : StreamHandle.ARM64.Fetched (StreamHandle.ARM64.program base) s left t) (two : StreamHandle.ARM64.Fetched (StreamHandle.ARM64.program base) s right u)
    (len : left.length = right.length) : t = u := by
  induction one generalizing right u with
  | done => cases two <;> simp_all
  | next _ inst _ ih =>
    cases two with
    | done => simp at len
    | next _ other rest =>
      cases Option.some.inj (inst.symm.trans other)
      exact ih rest (Nat.succ.inj len)

private theorem innerUnique {base : Address} {left right : StreamLog}
    (one : Handle.ARM64.Fetched (Handle.ARM64.program base) s left t) (two : Handle.ARM64.Fetched (Handle.ARM64.program base) s right u)
    (len : left.length = right.length) : t = u := by
  induction one generalizing right u with
  | done => cases two <;> simp_all
  | next _ inst _ ih =>
    cases two with
    | done => simp at len
    | next _ other rest =>
      cases Option.some.inj (inst.symm.trans other)
      exact ih rest (Nat.succ.inj len)

theorem streamUnique {base : Address}
    (one : streamRaw base inner s t) (two : streamRaw base inner s u) : t = u := by
  obtain ⟨_,_,_,_,_,h1,h2,head,body,tail⟩ := one
  obtain ⟨_,_,_,_,_,h1',h2',head',body',tail'⟩ := two
  obtain rfl := wrapperUnique head head' (h1.trans h1'.symm)
  obtain rfl := innerUnique body.2 body'.2 (body.1.trans body'.1.symm)
  exact wrapperUnique tail tail' (h2.trans h2'.symm)

theorem handleLoadEntry (l : Load os.profile) : (handleLoad l).actualEntry = l.actualEntry :=
  by cases os <;> rfl

theorem StreamRun.raw (h : StreamRun a inner i out s t es) (e : Loaded l a) :
    streamRaw (a.b.child .streamHandle) inner s t := by
  obtain ⟨_,_,_,_,_,h1,h2,head,body,tail,_⟩ := h.ran
  rw [← streamEntry e i,← handleLoadEntry]
  exact ⟨_,_,_,_,_,h1,h2,head,body,tail⟩

theorem StreamRun.finish (h : StreamRun a inner i out s t es) :
    StreamHandle.ARM64.Correct (handleOS os) (handleLoad (a.calls (streamSite os.profile i))) (handleLoad inner) s es t ∧
    es.length = 30 := by
  obtain ⟨entry⟩ := h.entry
  exact ⟨(StreamHandle.ARM64.complete _ _ _ _ entry).2 _ _ h.ran,
    (StreamHandle.ARM64.equal _).terminationAndBounds.2 _ _ _ _ _ entry h.ran⟩

theorem StreamRun.nested (h : StreamRun a inner i out s t es) (e : Loaded l a)
    (rest : Children Arm64.State) (pc : engine.pc s = some (a.b.child .streamHandle)) :
    Route engine os.profile a.b (streamChildren a inner rest) [.nested .streamHandle (.inl es)] s t := by
  have present : used os.profile .streamHandle := List.mem_map.mpr
    ⟨callSite (streamSite os.profile i),List.get_mem _ _,(streamWindow _ _).1⟩
  exact .call .streamHandle present pc (h.raw e) ⟨i,out,h⟩ (fun _ other => streamUnique (h.raw e) other)

end Quic.StreamTell.ARM64
