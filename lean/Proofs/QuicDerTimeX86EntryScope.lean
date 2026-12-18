import Proofs.QuicDerTimeX86Begin

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem frameStore (e : Loaded load a) (d w : Nat)
    (fit : d+w ≤ 120) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq _ os]
  exact e.geometry.frameWord (by rw [show Registered.frame os.profile = 120 by cases os <;> rfl];exact fit) pos

theorem pushedWord (e : Loaded load a) (d : Nat) (pos : 8 ≤ d) (hi : d ≤ 48) :
    inside (a.b.scratch os.profile) (a.b.sp - BitVec.ofNat 64 d) 8 := by
  have eq : a.b.sp - BitVec.ofNat 64 d = frameBase a.b + BitVec.ofNat 64 (120-d) := by
    have z : 120-d+d = 120 := by omega
    have w := congrArg (BitVec.ofNat 64) z
    rw [BitVec.ofNat_add] at w
    unfold frameBase
    bv_omega
  rw [eq]
  exact frameStore e _ _ (by omega) (by decide)

theorem pushScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 0) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp - 8,8) from .inr (pushedWord e 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp - 16,8) from .inr (pushedWord e 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp - 24,8) from .inr (pushedWord e 24 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp - 32,8) from .inr (pushedWord e 32 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp - 40,8) from .inr (pushedWord e 40 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp - 48,8) from .inr (pushedWord e 48 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem prepareScope (e : Loaded load a) :
    Scoped os.profile a.b (prepareLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 10) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 14) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,frameBase a.b + 64,8) from .inr (frameStore e 64 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem headerScope (e : Loaded load a) :
    Scoped os.profile a.b (headerLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  obtain ⟨h0,h1,h2⟩ := tlvCells e
  refine Scoped.cons (g.observed (d := 19) (w := 3) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.tlv,8) from .inl h0))) ?_
  refine Scoped.cons (g.observed (d := 22) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.tlv+8,8) from .inl h1))) ?_
  refine Scoped.cons (g.observed (d := 26) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.tlv+16,8) from .inl h2))) ?_
  refine Scoped.cons (g.observed (d := 30) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 34) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem test23Scope (e : Loaded load a) :
    Scoped os.profile a.b (test23Log a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 37) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 41) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem test24Scope (e : Loaded load a) :
    Scoped os.profile a.b (test24Log a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 43) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 47) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem test15Scope (e : Loaded load a) :
    Scoped os.profile a.b (test15Log a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 53) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 57) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem test13Scope (e : Loaded load a) :
    Scoped os.profile a.b (test13Log a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 70) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 74) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem set2Scope (e : Loaded load a) :
    Scoped os.profile a.b (set2Log a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 80) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem set4Scope (e : Loaded load a) :
    Scoped os.profile a.b (set4Log a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 63) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 68) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem zoneScope (e : Loaded load a) (pos : 0 < a.input.content.length) :
    Scoped os.profile a.b (zoneLog a.b a.input) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 85) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,zoneAddr a.b a.input,1) from .inr (.inl (e.source.lastInside g pos))))) ?_
  refine Scoped.cons (g.observed (d := 90) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem initializeScope (e : Loaded load a) :
    Scoped os.profile a.b (initializeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 96) (w := 5) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem formatScope (e : Loaded load a) :
    Scoped os.profile a.b (formatLog a.b a.input) := by
  unfold formatLog
  refine (test23Scope e).append ?_
  split
  · refine (test13Scope e).append ?_
    split
    · exact set2Scope e
    · exact Scoped.empty
  · refine (test24Scope e).append ?_
    split
    · refine (test15Scope e).append ?_
      split
      · exact set4Scope e
      · exact Scoped.empty
    · exact Scoped.empty

end Quic.DerTime.X86_64
