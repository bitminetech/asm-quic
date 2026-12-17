import Proofs.QuicShellBindDraft

namespace Quic.ShellUDP.Bind
open Quic.ShellBind (Report)
open Quic.Baseline

variable {p : Key} {s t u : Reader} {r : Report} {v : Word}

structure FieldWrite (p : Key) (t u : Reader) (n : Nat) (v : Word) : Prop where
  context : ContextSame p t u
  hit : u.word (plus p.list (8*n)) = some v
  keep : ∀ i < 5, i ≠ n → u.word (plus p.list (8*i)) = t.word (plus p.list (8*i))

theorem FieldWrite.head {n : Nat} (f : FieldWrite p t u n v) (hn : 0 ≠ n) :
    u.word p.list = t.word p.list := by
  simpa [plus] using f.keep 0 (by decide) hn

theorem Draft.handleWrite (h : Draft p s t r) (f : FieldWrite p t u 1 v) :
    Draft p s u {r with handle := v} :=
  ⟨fun x hx => (f.context x hx).trans (h.context x hx),
    (f.head (by decide)).trans h.pending,
    f.hit,
    (f.keep 2 (by decide) (by decide)).trans h.close,
    (f.keep 3 (by decide) (by decide)).trans h.cleanup,
    (f.keep 4 (by decide) (by decide)).trans h.acquired⟩

theorem Draft.closeWrite (h : Draft p s t r) (f : FieldWrite p t u 2 v) :
    Draft p s u {r with close := v} :=
  ⟨fun x hx => (f.context x hx).trans (h.context x hx),
    (f.head (by decide)).trans h.pending,
    (f.keep 1 (by decide) (by decide)).trans h.handle,
    f.hit,
    (f.keep 3 (by decide) (by decide)).trans h.cleanup,
    (f.keep 4 (by decide) (by decide)).trans h.acquired⟩

theorem Draft.cleanupWrite (h : Draft p s t r) (f : FieldWrite p t u 3 v) :
    Draft p s u {r with cleanup := v} :=
  ⟨fun x hx => (f.context x hx).trans (h.context x hx),
    (f.head (by decide)).trans h.pending,
    (f.keep 1 (by decide) (by decide)).trans h.handle,
    (f.keep 2 (by decide) (by decide)).trans h.close,
    f.hit,
    (f.keep 4 (by decide) (by decide)).trans h.acquired⟩

theorem Draft.startedWrite (h : Draft p s t r) (f : FieldWrite p t u 4 v) :
    Draft p s u {r with started := v} :=
  ⟨fun x hx => (f.context x hx).trans (h.context x hx),
    (f.head (by decide)).trans h.pending,
    (f.keep 1 (by decide) (by decide)).trans h.handle,
    (f.keep 2 (by decide) (by decide)).trans h.close,
    (f.keep 3 (by decide) (by decide)).trans h.cleanup,
    f.hit⟩

end Quic.ShellUDP.Bind
