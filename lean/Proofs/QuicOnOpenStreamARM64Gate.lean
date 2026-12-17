import Proofs.QuicOnOpenStreamARM64Branch

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem offset_scope (e : Loaded load a) : Scoped os.profile a.b (offsetLog a.b) := by
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 48) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inr (request_cell e).read)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 52) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem flag_scope (e : Loaded load a) (nz : a.x.offset ≠ 0) :
    Scoped os.profile a.b (flagLog a.b a.x) := by
  have hit := (e.input.flag e.geometry nz).1
  have size : (a.b.code os.profile).size = 196 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 56) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 60) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 64) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 68) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def gateLog (b : Buffers) (x : Input) : List Event :=
  if x.offset = 0 then offsetLog b else offsetLog b ++ flagLog b x

theorem gate_public {b : Buffers} {x y : Input} (h : Public x y) :
    gateLog b x = gateLog b y := by
  simp only [gateLog,flagLog,flagAt,h.offset]

def gatePC (x : Input) := if x.Active then 72 else 120

theorem gate (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 48)
    (w : wordAt (bytes s.mem) (a.b.request os.profile) = a.x.offset) :
    ∃ t, Runs a (gateLog a.b a.x) s t ∧ Scoped os.profile a.b (gateLog a.b a.x) ∧
      Control a (original a) t ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 (gatePC a.x) ∧
      wordAt (bytes t.mem) (a.b.request os.profile) = a.x.offset := by
  obtain ⟨u,r,f,same,next,value⟩ := offset_test e c pc w
  have word : wordAt (bytes u.mem) (a.b.request os.profile) = a.x.offset := by
    rw [same]; exact w
  unfold gateLog gatePC
  by_cases zero : a.x.offset = 0
  · have no : ¬ a.x.Active := fun h => h.1 zero
    rw [if_pos zero,if_neg no]
    rw [if_pos zero] at next
    exact ⟨u,r,offset_scope e,f,next,word⟩
  rw [if_neg zero]
  rw [if_neg zero] at next
  obtain ⟨t,more,ctl,ok,final⟩ := flag_test e f next zero rfl value
  refine ⟨t,r.append more,(offset_scope e).append (flag_scope e zero),ctl,?_,?_⟩
  · by_cases active : a.x.Active
    · rw [if_pos active]
      rw [if_neg (show ¬ stateFlag a.x ≠ 2 from fun ne => ne ((flag_ok zero).mpr active))] at final
      exact final
    · rw [if_neg active]
      rw [if_pos (mt (flag_ok zero).mp active)] at final
      exact final
  · rw [ok]; exact word

end Quic.OnOpenStream.ARM64
