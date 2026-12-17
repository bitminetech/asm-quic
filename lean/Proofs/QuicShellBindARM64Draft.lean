import Proofs.QuicShellBindDraft
import Proofs.QuicShellBindARM64Plain

namespace Quic.ShellUDP.Bind.ARM64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}


open Quic.ShellBind (Report)
variable {r : Report} {d : Option Word} {loc : Nat} {q : Query}

theorem Draft.stack (g : Geometry .bind (profile os) p)
    (h : Draft p ((model os).reader s) ((model os).reader t) r)
    (fr : Before os p t.mem u.mem) : Draft p ((model os).reader s) ((model os).reader u) r := by
  have keep (n : Nat) (hn : n < 5) :
      ((model os).reader u).word (plus p.list (8*n)) =
      ((model os).reader t).word (plus p.list (8*n)) :=
    congrArg some (MemoryFrame.read64 fr _ (fun _ hi =>
      outsideFrame g _ (.inr (offset_in g.part (reportRoom g hn) hi))))
  have zero := keep 0 (by decide)
  rw [show plus p.list (8 * 0) = p.list by simp [plus]] at zero
  refine ⟨?_,zero.trans h.pending,(keep 1 (by decide)).trans h.handle,
    (keep 2 (by decide)).trans h.close,(keep 3 (by decide)).trans h.cleanup,
    (keep 4 (by decide)).trans h.acquired⟩
  intro v hv
  exact (fr.outside v (g.apart v hv)).trans (h.context v hv)

theorem Filling.draft (g : Geometry .bind (profile os) p) (h : Filling os p s t.mem 5) :
    Draft p ((model os).reader s) ((model os).reader t) emptyReport := by
  have zero := h.slots 0 (by decide)
  rw [show plus p.list (8 * 0) = p.list by simp [plus]] at zero
  refine ⟨?_,congrArg some zero,congrArg some (h.slots 1 (by decide)),
    congrArg some (h.slots 2 (by decide)),congrArg some (h.slots 3 (by decide)),
    congrArg some (h.slots 4 (by decide))⟩
  intro v hv
  exact h.frame.outside v (fun bad => bad.elim (g.apart v hv)
    (fun hit => (g.listApart v hit).2.2.2 hv))

structure Kept (os : OS) (p : Key) (s t : State) (r : Report) (d : Option Word) : Prop where
  ctx : reg t 19 = p.arg
  input : reg t 20 = p.input
  output : reg t 21 = p.list
  handle : ∀ fd, d = some fd → reg t 22 = fd
  draft : Draft p ((model os).reader s) ((model os).reader t) r

structure Positioned (os : OS) (p : Key) (s t : State) (loc : Nat) (r : Report) (d : Option Word) : Prop
    extends Stable os p s t, Kept os p s t r d where
  here : t.pc = plus p.entry loc

theorem Cleared.positioned (e : Loaded .bind os l p s) (h : Cleared os p s t loc) :
    Positioned os p s t loc emptyReport none :=
  ⟨h.toStable,⟨h.ctx,h.input,h.output,(fun _ he => by cases he),
    Filling.draft e.geometry h.filled⟩,h.here⟩

theorem room_linux {l : Load .linuxArm} (e : Loaded .bind .linux l p s)
    (input : Inputs (platform .linuxArm) ((model .linux).reader s) p w)
    (room : w.sockets.length < 4) :
    ∃ t, Segment (engine .linux p env) p.ret s
        (beginPlan p .linuxArm ++ initializePlan p .linuxArm) t ∧
      Positioned .linux p s t 80 emptyReport none := by
  obtain ⟨u,start,h⟩ := begin_linux (env := env) e input false (decide_eq_false (Nat.not_le.mpr room))
  obtain ⟨t,init,ready⟩ := clear_linux (env := env) e h
  exact ⟨t,start.append init,ready.positioned e⟩


theorem room_macos {l : Load .macosArm} (e : Loaded .bind .macos l p s)
    (input : Inputs (platform .macosArm) ((model .macos).reader s) p w)
    (room : w.sockets.length < 4) :
    ∃ t, Segment (engine .macos p env) p.ret s
        (beginPlan p .macosArm ++ initializePlan p .macosArm) t ∧
      Positioned .macos p s t 80 emptyReport none := by
  obtain ⟨u,start,h⟩ := begin_macos (env := env) e input false (decide_eq_false (Nat.not_le.mpr room))
  obtain ⟨t,init,ready⟩ := clear_macos (env := env) e h
  exact ⟨t,start.append init,ready.positioned e⟩


theorem room_windows {l : Load .windowsArm} (e : Loaded .bind .windows l p s)
    (input : Inputs (platform .windowsArm) ((model .windows).reader s) p w)
    (room : w.sockets.length < 4) :
    ∃ t, Segment (engine .windows p env) p.ret s
        (beginPlan p .windowsArm ++ initializePlan p .windowsArm) t ∧
      Positioned .windows p s t 80 emptyReport none := by
  obtain ⟨u,start,h⟩ := begin_windows (env := env) e input false (decide_eq_false (Nat.not_le.mpr room))
  obtain ⟨t,init,ready⟩ := clear_windows (env := env) e h
  exact ⟨t,start.append init,ready.positioned e⟩

end Quic.ShellUDP.Bind.ARM64.BindProof
