import Proofs.QuicDiscardSpaceX86Clear
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



structure TimerStart (a : Invocation os) (s : Cpu) : Prop extends Launched a .timer s where
  conn : s.regs.rdi = connection a
  now : s.regs.rsi = (buffers a).state + 208

def timerSetup (p : Buffers) : List Event := [⟨addr p.entry 228,3,[]⟩, ⟨addr p.entry 231,7,[]⟩, callEvent p .timer]

theorem start_timer (e : Loaded l a) (targets : ∀ k, canonical (childEntry (buffers a) k) = true)
    {m : Bytes} (h : ResetAt a s 228 m) :
    ∃ t, Steps (buffers a).entry (timerSetup (buffers a)) s t ∧
      TimerStart a t ∧ View (buffers a) (arena a t) m := by
  let p := buffers a
  let u := scalar p.entry s 228
  let t := scalar p.entry u 231
  have ctl : Control a t := ⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩
  have image := h.image e
  have code := canonical_code e
  have path := scalarStep (s := s) 228 (by decide) image h.pc h.running code
      (fun bad => False.elim ((by decide : 228 ≠ 257) bad)) (scalarStep (s := u) 231 (by decide) image rfl h.running code
      (fun bad => False.elim ((by decide : 231 ≠ 257) bad)) (.stop t))
  obtain ⟨call,entered,stack⟩ := launch_site e targets ctl .timer rfl
  exact ⟨_,path.append call,⟨entered,h.connPtr,congrArg (· + 208) h.base⟩,stack.trans h.view⟩

end Quic.DiscardSpace.Machine.X86_64
