import Proofs.QuicRefLostARM64Miss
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



def livePtr (a : Invocation os) := (buffers a).state + answer a

structure Live (a : Invocation os) (s : State) : Prop extends Control a s where
  refPtr : reg s 20 = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem
  ptr : reg s 0 = livePtr a

theorem Live.view (h : Live a s) (e : Loaded l a) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  keep_state h.stack e.geometry.stateValid fun v st wr => e.geometry.stateApart v st (stack_in wr)

def liveTrace (p : Buffers) : List Event :=
  [⟨p.entry+228,4,[]⟩,⟨p.entry+232,4,[]⟩]

private theorem cbnz_pc (u : State) (w : Address) (value : u.readReg64 (.gpr 22#5) = w) :
    scalar u 58 = if w = 0 then u.advancePC else u.setPC (u.pc+48) := by
  change (program 0).evalInst (.cbz .W64 true (.gpr 22) 48) u = _
  by_cases eq : w = 0 <;> simp [Program.evalInst,execInstWithSvc,State.readReg,value,eq]

theorem live_run (e : Loaded l a) (h : Selected a s)
    {mask : Address} (held : reg s 22 = mask) (pc : AtSite a s 228) :
    ∃ t, Steps (buffers a).entry (liveTrace (buffers a)) s t ∧ Live a t ∧
      reg t 22 = mask ∧ AtSite a t (if mask = 0 then 236 else 280) := by
  let p := buffers a
  let u := scalar s 57
  have upc : u.pc = p.entry + 232 := by
    change s.pc + 4 = _
    change s.pc = p.entry + 228 at pc
    rw [pc,BitVec.add_assoc];rfl
  have run := scalarStep (s := s) ⟨57,by decide⟩ (h.image e) h.running pc trivial
    (scalarStep (s := u) ⟨58,by decide⟩ (h.image e) h.running upc trivial (.stop (scalar u 58)))
  have ptr : reg u 0 = livePtr a := by
    change reg s 19 + reg s 0 = _
    rw [h.base,h.result]; rfl
  have fixed : Fixed a u := by
    refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have ne : j ≠ 0#5 := by intro hj;subst j;contradiction
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change (s.regs.write 0 (reg s 19 + reg s 0)).read j = _
    simp [RegFile.read,RegFile.write,ne]
  rw [cbnz_pc u mask held] at run
  refine ⟨_,run,?_⟩
  split <;> rename_i eq
  all_goals
    refine ⟨⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,h.refPtr,h.stack,ptr⟩,held,?_⟩
    simp only [AtSite,State.advancePC,State.setPC,eq,if_true,if_false,upc,BitVec.add_assoc]
    rfl

end Quic.RefLost.ARM64
