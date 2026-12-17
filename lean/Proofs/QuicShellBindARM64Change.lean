import Proofs.QuicShellBindTable
import Proofs.QuicShellBindARM64DecodeEntry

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

open Quic.ShellSockaddr (Within)

theorem tableChange {a n : Nat} {allowed : Word → Prop} (fr : MemoryFrame allowed m z)
    (safe : ∀ j, j < 176 → j < a ∨ a+n ≤ j → ¬ allowed (plus p.arg j)) :
    Change p (readView m) (readView z) a n := by
  constructor
  · exact fun i hi sep => fr.outside _ (safe i hi sep)
  · intro j hj sep
    refine congrArg some (MemoryFrame.read64 fr _ ?_)
    intro i hi
    rw [Bind.plus_add]
    exact safe _ (by omega) (by omega)

theorem tableCount (g : Geometry .bind (profile os) p) (wide : Frame os p s.mem t.mem)
    (input : Inputs (platform (profile os)) ((model os).reader s) p w)
    (same : ContextSame p ((model os).reader s) ((model os).reader t)) :
    ((model os).reader t).word (p.arg+8) = some (BitVec.ofNat 64 w.sockets.length) := by
  have fr : MemoryFrame (fun x => ¬ (p.buffer .bind).Contains x) s.mem t.mem := by
    refine ⟨?_,wide.perm,wide.readable⟩
    exact fun x hx => same x (Classical.byContradiction hx)
  refine Eq.trans (congrArg some (MemoryFrame.read64 fr _ ?_)) input.count
  exact fun _ hj bad => bad (offset_in g.buffer (inside_offset g.buffer (d := 8)
    (w := 8) (show 8+8 ≤ 176 by decide) (by decide)) hj)

theorem namedFrame {allowed : Word → Prop} (fr : MemoryFrame allowed m z)
    (h : Named os p w env m)
    (safe : ∀ j, j < 36 → ¬ allowed (plus (addr (profile os) p) j)) :
    Named os p w env z := by
  refine ⟨Eq.trans ?_ h.length,Eq.trans ?_ h.header,?_⟩
  · apply intOutside fr
    intro j hj
    have ptr : lenPtr (profile os) p + BitVec.ofNat 64 j = plus (addr (profile os) p) (32+j) := by
      simp only [lenPtr,lenOffset,addr,plus,BitVec.ofNat_add,BitVec.add_assoc]
    rw [ptr];exact safe _ (by omega)
  · have h0 : z.read8 (addr (profile os) p) = m.read8 (addr (profile os) p) := by
      simpa [plus] using (fr.outside _ (safe 0 (by decide)))
    have h1 : z.read8 (addr (profile os) p+1#64) = m.read8 (addr (profile os) p+1#64) :=
      fr.outside _ (safe 1 (by decide))
    cases os <;> simp [familyWord,ShellAddress.familyOffset,Memory.readSized,Memory.read16,h0,h1]
  · intro i lo hi
    have := shortSource w.address.family
    exact (fr.outside _ (safe i (by omega))).trans (h.source i lo hi)

theorem addrRoom (g : Geometry .bind (profile os) p) :
    inside (p.stack .bind (profile os)) (addr (profile os) p) 36 :=
  g.room (addrOffset (profile os)) 36 (by cases os <;> decide) (by decide)

theorem dataFrame (g : Geometry .bind (profile os) p) (broad : Frame os p s.mem m)
    (stored : Stored os p s m) {allowed : Word → Prop} (fr : MemoryFrame allowed m z)
    (safe : ∀ x, allowed x → p.part.Contains x ∨ (p.buffer .bind).Contains x) :
    Frame os p s.mem z ∧ Stored os p s z ∧
      ∀ j, j < 36 → ¬ allowed (plus (addr (profile os) p) j) := by
  have apart (x : Word) (hit : allowed x) : ¬ (p.stack .bind (profile os)).Contains x :=
    (safe x hit).elim (fun hx bad => (g.listApart _ hx).1 (.inl bad)) (g.apart x)
  refine ⟨MemoryFrame.trans broad (MemoryFrame.weaken fr (fun x hx => .inr (safe x hx))),?_,?_⟩
  · intro j hj
    refine (MemoryFrame.read64 fr _ ?_).trans (stored j hj)
    exact fun _ hi hit => apart _ hit (offset_in g.stackValid (cellRoom g hj) hi)
  · exact fun _ hj hit => apart _ hit (offset_in g.stackValid (addrRoom g) hj)

end Quic.ShellUDP.Bind.ARM64.BindProof
