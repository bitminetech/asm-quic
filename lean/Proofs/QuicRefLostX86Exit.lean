import Proofs.QuicRefLostX86Dispatch
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

def cryptoExit (p : Buffers) : List Event :=
  ⟨addr p.entry 111,5,[]⟩ :: returnTrace p

theorem exit_crypto (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (here : s.rip = addr (buffers a).entry 111) :
    ∃ t, Steps (buffers a).entry (cryptoExit (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let u := scalar p.entry s 111
  have keep : Control a u := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨t,tail,ret,mem⟩ := return_run e targets keep rfl
  exact ⟨t,scalarStep (s := s) 111 (by decide) (h.image e) here h.running
    (canonical_code e) targets.space targets.lookup targets.stream (by intro h; contradiction) tail,ret,mem⟩

def retireExit (p : Buffers) : List Event :=
  ⟨addr p.entry 166,2,[]⟩ :: returnTrace p

theorem exit_retire (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (here : s.rip = addr (buffers a).entry 166) :
    ∃ t, Steps (buffers a).entry (retireExit (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let u := scalar p.entry s 166
  have keep : Control a u := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨t,tail,ret,mem⟩ := return_run e targets keep rfl
  exact ⟨t,scalarStep (s := s) 166 (by decide) (h.image e) here h.running
    (canonical_code e) targets.space targets.lookup targets.stream (by intro h; contradiction) tail,ret,mem⟩

def streamExit (p : Buffers) : List Event :=
  ⟨addr p.entry 269,2,[]⟩ :: returnTrace p

theorem exit_stream (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (here : s.rip = addr (buffers a).entry 269) :
    ∃ t, Steps (buffers a).entry (streamExit (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let u := scalar p.entry s 269
  have keep : Control a u := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨t,tail,ret,mem⟩ := return_run e targets keep rfl
  exact ⟨t,scalarStep (s := s) 269 (by decide) (h.image e) here h.running
    (canonical_code e) targets.space targets.lookup targets.stream (by intro h; contradiction) tail,ret,mem⟩

def flagExit (p : Buffers) : List Event :=
  ⟨addr p.entry 275,2,[]⟩ :: returnTrace p

theorem exit_flag (e : Loaded l a) (targets : Targets (buffers a)) (h : Control a s)
    (here : s.rip = addr (buffers a).entry 275) :
    ∃ t, Steps (buffers a).entry (flagExit (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let u := scalar p.entry s 275
  have keep : Control a u := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨t,tail,ret,mem⟩ := return_run e targets keep rfl
  exact ⟨t,scalarStep (s := s) 275 (by decide) (h.image e) here h.running
    (canonical_code e) targets.space targets.lookup targets.stream (by intro h; contradiction) tail,ret,mem⟩

end Quic.RefLost.X86_64
