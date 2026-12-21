import Proofs.QuicConnTellSelection
import Proofs.QuicConnTellARM64ShouldConnect
import Proofs.QuicConnTellARM64ShouldWalk
import Proofs.QuicConnTellARM64ShouldClose

namespace Quic.ConnTell.ARM64
open Quic.Baseline Quic.ConnTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}

variable {q : Request} {c : Cursor}

def connectingLog (b : Buffers) (_q : Request) (c : Cursor) :=
  wantLog b ++
  (if c.flags &&& 2 = 0 then [] else knownLog b ++
    (if c.flags &&& 1 ≠ 0 then [] else phaseLog b))

def connectingPC (q : Request) (c : Cursor) :=
  if connecting q c then 80 else 268

theorem connectingScope (e : Loaded l a) (q : Request) (c : Cursor) :
    Scoped os.profile a.b (connectingLog a.b q c) := by
  unfold connectingLog
  refine Scoped.append (wantScope e) ?_
  split
  · exact Scoped.empty
  refine Scoped.append (knownScope e) ?_
  split
  · exact Scoped.empty
  exact phaseScope e

theorem connectingPath (e : Loaded l a) (act : Active a s 48)
    (data : GateData a.b (bytes s.mem) q c) :
    ∃ t, Path engine os.profile a.b (connectingLog a.b q c) s t ∧
      Active a t (connectingPC q c) ∧ bytes t.mem = bytes s.mem := by
  unfold connectingLog connectingPC connecting
  obtain ⟨u1,r0,a1,m1,f1⟩ := wantStep e act data.flags
  have mem1 := m1
  by_cases h0 : c.flags &&& 2 = 0
  · simp only [if_pos h0,List.append_nil] at a1 ⊢
    exact ⟨u1,r0,a1,mem1⟩
  simp only [if_neg h0] at a1 ⊢
  obtain ⟨u2,r1,a2,m2⟩ := knownStep e a1 f1
  have mem2 := m2.trans mem1
  by_cases h1 : c.flags &&& 1 ≠ 0
  · simp only [if_pos h1,List.append_nil] at a2 ⊢
    exact ⟨u2,r0.append (r1),a2,mem2⟩
  simp only [if_neg h1] at a2 ⊢
  obtain ⟨u3,r2,a3,m3⟩ := phaseStep e a2 (v := q.phase) (by rw [mem2];exact data.phase)
  have mem3 := m3.trans mem2
  by_cases h2 : q.phase ≠ 2
  · simp only [if_pos h2,↓reduceIte] at a3 ⊢
    exact ⟨u3,r0.append (r1.append (r2)),a3,mem3⟩
  simp only [if_neg h2,↓reduceIte] at a3 ⊢
  exact ⟨u3,r0.append (r1.append (r2)),a3,mem3⟩

def walkingLog (b : Buffers) (_q : Request) (c : Cursor) :=
  eligibleLog b ++
  (if c.flags &&& 1 = 0 then [] else activeLog b)

def walkingPC (q : Request) (c : Cursor) :=
  if walking q c then 292 else 380

theorem walkingScope (e : Loaded l a) (q : Request) (c : Cursor) :
    Scoped os.profile a.b (walkingLog a.b q c) := by
  unfold walkingLog
  refine Scoped.append (eligibleScope e) ?_
  split
  · exact Scoped.empty
  exact activeScope e

theorem walkingPath (e : Loaded l a) (act : Active a s 268)
    (data : GateData a.b (bytes s.mem) q c) :
    ∃ t, Path engine os.profile a.b (walkingLog a.b q c) s t ∧
      Active a t (walkingPC q c) ∧ bytes t.mem = bytes s.mem := by
  unfold walkingLog walkingPC walking
  obtain ⟨u1,r0,a1,m1⟩ := eligibleStep e act data.flags
  have mem1 := m1
  by_cases h0 : c.flags &&& 1 = 0
  · simp only [if_pos h0,List.append_nil] at a1 ⊢
    exact ⟨u1,r0,a1,mem1⟩
  simp only [if_neg h0] at a1 ⊢
  obtain ⟨u2,r1,a2,m2⟩ := activeStep e a1 (v := q.phase) (by rw [mem1];exact data.phase)
  have mem2 := m2.trans mem1
  by_cases h1 : q.phase ≠ 2
  · simp only [if_pos h1,↓reduceIte] at a2 ⊢
    exact ⟨u2,r0.append (r1),a2,mem2⟩
  simp only [if_neg h1,↓reduceIte] at a2 ⊢
  exact ⟨u2,r0.append (r1),a2,mem2⟩

def endingLog (b : Buffers) (q : Request) (c : Cursor) :=
  pendingGoneLog b ++
  (if c.flags &&& 4 = 0 then [] else earlyLog b ++
    (if q.phase.toNat < 3 then [] else visibleLog b ++
      (if c.flags &&& 1 ≠ 0 then [] else inboundLog b)))

def endingPC (q : Request) (c : Cursor) :=
  match ending q c with
  | .skip => 636
  | .clear => 624
  | .emit true => 508
  | .emit false => 420

theorem endingScope (e : Loaded l a) (q : Request) (c : Cursor) :
    Scoped os.profile a.b (endingLog a.b q c) := by
  unfold endingLog
  refine Scoped.append (pendingGoneScope e) ?_
  split
  · exact Scoped.empty
  refine Scoped.append (earlyScope e) ?_
  split
  · exact Scoped.empty
  refine Scoped.append (visibleScope e) ?_
  split
  · exact Scoped.empty
  exact inboundScope e

theorem endingPath (e : Loaded l a) (act : Active a s 380)
    (data : GateData a.b (bytes s.mem) q c) :
    ∃ t, Path engine os.profile a.b (endingLog a.b q c) s t ∧
      Active a t (endingPC q c) ∧ bytes t.mem = bytes s.mem := by
  unfold endingLog endingPC ending
  obtain ⟨u1,r0,a1,m1,f1⟩ := pendingGoneStep e act data.flags
  have mem1 := m1
  by_cases h0 : c.flags &&& 4 = 0
  · simp only [if_pos h0,List.append_nil] at a1 ⊢
    exact ⟨u1,r0,a1,mem1⟩
  simp only [if_neg h0] at a1 ⊢
  obtain ⟨u2,r1,a2,m2,f2⟩ := earlyStep e a1 (v := q.phase) (by rw [mem1];exact data.phase) f1
  have mem2 := m2.trans mem1
  by_cases h1 : q.phase.toNat < 3
  · simp only [if_pos h1,List.append_nil] at a2 ⊢
    exact ⟨u2,r0.append (r1),a2,mem2⟩
  simp only [if_neg h1] at a2 ⊢
  obtain ⟨u3,r2,a3,m3⟩ := visibleStep e a2 f2
  have mem3 := m3.trans mem2
  by_cases h2 : c.flags &&& 1 ≠ 0
  · simp only [if_pos h2,List.append_nil] at a3 ⊢
    exact ⟨u3,r0.append (r1.append (r2)),a3,mem3⟩
  simp only [if_neg h2] at a3 ⊢
  obtain ⟨u4,r3,a4,m4⟩ := inboundStep e a3 (v := q.role) (by rw [mem3];exact data.role)
  have mem4 := m4.trans mem3
  by_cases h3 : q.role ≠ 0
  · simp only [if_pos h3] at a4 ⊢
    exact ⟨u4,r0.append (r1.append (r2.append (r3))),a4,mem4⟩
  simp only [if_neg h3] at a4 ⊢
  exact ⟨u4,r0.append (r1.append (r2.append (r3))),a4,mem4⟩

end Quic.ConnTell.ARM64
