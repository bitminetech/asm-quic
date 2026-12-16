import Proofs.QuicHandshakeCompleteX86ExitFrame

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

def finishTrace (p : Buffers) := ⟨addr p.entry 79,2,[]⟩ :: returnTrace p

theorem finish_run (e : Loaded l a) (h : Control a s) (pc : AtSite a s 79) :
    ∃ t, Steps (buffers a).entry (finishTrace (buffers a)) s t ∧
      Returned a t ∧ t.mem = s.mem := by
  let p := buffers a
  let u := scalar p.entry s 79
  have c : Control a u := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  obtain ⟨t,path,done,same⟩ := return_run e c rfl rfl
  exact ⟨t,scalarStep (s := s) 79 (by decide) (h.image e) pc h.running (canonical_code e)
    (fun bad => False.elim ((by decide : 79 ≠ 87) bad)) path,done,same⟩

end Quic.HandshakeComplete.Machine.X86_64
