import Proofs.QuicShellBindX86Decoded

namespace Quic.ShellUDP.Bind.X86_64.BindProof
open Quic.ShellSockaddr (OS)
open Quic.Baseline
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open X86


variable {env : ShellBind.Replies}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : Cpu} {es : List Action}
  {m z : Mem} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false

open Quic.ShellBind (Input Replies)
variable {w : Input} {off : Nat} {fd : Word}

open Quic.ShellSockaddr (Within)
variable {v : Word}

theorem indexAddr (arg id : Word) (small : id.toNat < 4) :
    arg + (Value.imulPair .q id 40).1 + 16 = plus arg (16+40*id.toNat) := by
  have values : id = 0 ∨ id = 1 ∨ id = 2 ∨ id = 3 := by
    simp only [← BitVec.toNat_inj]
    simp
    omega
  rcases values with rfl|rfl|rfl|rfl <;> rw [BitVec.add_assoc] <;> rfl

theorem tableEffect (g : Geometry .bind (profile os) p)
    (broad : Frame os p s.mem m) (saved : Stored os p s m) (data : Named os p w env m)
    (fit : n+8 ≤ 176) {ptr x : Word} (eq : ptr = plus p.arg n) (put : x = v) :
    let z := m.writeSize .q ptr x
    Frame os p s.mem z ∧ Stored os p s z ∧ Named os p w env z ∧ Change p (readView m) (readView z) n 8 ∧
    (readView z).word p.list = (readView m).word p.list ∧
    (readView z).word (plus p.arg n) = some v := by
  subst ptr x
  intro z
  have frame : MemoryFrame (Within (plus p.arg n) 8) m z :=
    MemoryFrame.word _ _ _ (fun i hi => ⟨i,hi,rfl⟩)
  have safe (y : Word) (hit : Within (plus p.arg n) 8 y) : (p.buffer .bind).Contains y :=
    withinRegion g.buffer (inside_offset g.buffer fit (by decide)) hit
  obtain ⟨wide,stored,away⟩ := dataFrame g broad saved frame (fun y h => .inr (safe y h))
  refine ⟨wide,stored,namedFrame frame data away,tableChange frame ?_,
    congrArg some (MemoryFrame.read64 frame _ ?_),congrArg some (Quic.DerIntGet.X86_64.readWordWrite _ _ _)⟩
  · rintro j hj sep ⟨i,hi,same⟩
    rw [Bind.plus_add] at same
    have := plusInj _ (by omega) (by omega) same
    omega
  · intro i hi hit
    have part := offset_in g.part (show inside p.part p.list 40 from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) (show i < 40 by omega)
    exact (g.listApart _ part).2.2.2 (safe _ hit)

theorem indexEffect (g : Geometry .bind (profile os) p)
    (broad : Frame os p s.mem m) (saved : Stored os p s m) (data : Named os p w env m)
    {ptr x : Word} (eq : ptr = p.list) (put : x = v) :
    let z := m.writeSize .q ptr x
    Frame os p s.mem z ∧ Stored os p s z ∧ Named os p w env z ∧ Change p (readView m) (readView z) 0 0 ∧
    (readView z).word p.list = some v := by
  subst ptr x
  intro z
  have frame : MemoryFrame p.part.Contains m z :=
    MemoryFrame.word _ _ _ (fun _ hi => offset_in g.part (show inside p.part p.list 40 from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) (Nat.lt_trans hi (show 8 < 40 by decide)))
  obtain ⟨wide,stored,away⟩ := dataFrame g broad saved frame (fun _ h => .inl h)
  refine ⟨wide,stored,namedFrame frame data away,tableChange frame ?_,congrArg some (Quic.DerIntGet.X86_64.readWordWrite _ _ _)⟩
  intro j hj _ hit
  exact (g.listApart _ hit).2.2.2 (offset_in g.buffer
    (show inside (p.buffer .bind) p.arg 176 from ⟨Nat.le_refl _,Nat.le_refl _⟩) hj)

end Quic.ShellUDP.Bind.X86_64.BindProof
