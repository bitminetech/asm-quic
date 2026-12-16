import Proofs.QuicRefLostARM64Dispatch
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



def cryptoExit (p : Buffers) : List Event :=
  ⟨p.entry + 116,4,[]⟩ :: returnTrace p

theorem exit_crypto (e : Loaded l a) (h : Control a s)
    (here : s.pc = (buffers a).entry + 116) :
    ∃ t, Steps (buffers a).entry (cryptoExit (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let u := scalar s 29
  have keep : Control a u := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  have pc : u.pc = p.entry + 308 := by
    change s.pc + 192 = _
    rw [here,BitVec.add_assoc]; rfl
  obtain ⟨t,tail,ret,mem⟩ := return_run e keep pc
  exact ⟨t,scalarStep (s := s) ⟨29,by decide⟩ (h.image e) h.running here trivial tail,ret,mem⟩

def retireExit (p : Buffers) : List Event :=
  ⟨p.entry + 172,4,[]⟩ :: returnTrace p

theorem exit_retire (e : Loaded l a) (h : Control a s)
    (here : s.pc = (buffers a).entry + 172) :
    ∃ t, Steps (buffers a).entry (retireExit (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let u := scalar s 43
  have keep : Control a u := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  have pc : u.pc = p.entry + 308 := by
    change s.pc + 136 = _
    rw [here,BitVec.add_assoc]; rfl
  obtain ⟨t,tail,ret,mem⟩ := return_run e keep pc
  exact ⟨t,scalarStep (s := s) ⟨43,by decide⟩ (h.image e) h.running here trivial tail,ret,mem⟩

def streamExit (p : Buffers) : List Event :=
  ⟨p.entry + 276,4,[]⟩ :: returnTrace p

theorem exit_stream (e : Loaded l a) (h : Control a s)
    (here : s.pc = (buffers a).entry + 276) :
    ∃ t, Steps (buffers a).entry (streamExit (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let u := scalar s 69
  have keep : Control a u := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  have pc : u.pc = p.entry + 308 := by
    change s.pc + 32 = _
    rw [here,BitVec.add_assoc]; rfl
  obtain ⟨t,tail,ret,mem⟩ := return_run e keep pc
  exact ⟨t,scalarStep (s := s) ⟨69,by decide⟩ (h.image e) h.running here trivial tail,ret,mem⟩

def flagExit (p : Buffers) : List Event :=
  ⟨p.entry + 292,4,[]⟩ :: returnTrace p

theorem exit_flag (e : Loaded l a) (h : Control a s)
    (here : s.pc = (buffers a).entry + 292) :
    ∃ t, Steps (buffers a).entry (flagExit (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let u := scalar s 73
  have keep : Control a u := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  have pc : u.pc = p.entry + 308 := by
    change s.pc + 16 = _
    rw [here,BitVec.add_assoc]; rfl
  obtain ⟨t,tail,ret,mem⟩ := return_run e keep pc
  exact ⟨t,scalarStep (s := s) ⟨73,by decide⟩ (h.image e) h.running here trivial tail,ret,mem⟩

end Quic.RefLost.ARM64
