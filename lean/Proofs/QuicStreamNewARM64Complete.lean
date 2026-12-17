import Proofs.QuicStreamNewARM64Path
import Proofs.QuicStreamNewARM64Engine

namespace Quic.StreamNew.ARM64

open Arm64
open Quic.Baseline Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

theorem run_complete (e : Loaded load a) :
    ∃ t, Completed (machine os).model load a (trace os (publicKey (p := buffers a) a.input)) t := by
  obtain ⟨u,start,call⟩ := enter e
  obtain ⟨v,allocation,post,inside,limit⟩ := execute_allocator e call
  obtain ⟨t,finish,done,ending⟩ := finish_path e post
  have room := Resources.room (p := buffers a) a.input
  have path := (start.append allocation).append finish
  have scopes := ((start_scope e.geometry (sizes os (buffers a)) room).append inside).append ending
  refine ⟨t,⟨path.forget,congrArg some done.pc⟩,done.status,⟨done.view,?_⟩,e.geometry,
    done.frame.outside,scopes,?_,path,?_⟩
  · intro enough
    rcases outcomes a.input.input with fail|success
    · exact (fail.1 enough).elim
    · exact success.2.2
  · rw [← e.caller]
    exact done.abi
  · change ((startLog (buffers a) ++ allocEvents a) ++
      (branchLog (buffers a) ++ afterBranch (buffers a) a.input.layout ((StreamNew.decode (request a)).pending)
        (selected a.input.layout (original a)))).length ≤ fuel a.input.layout
    have bound := wrapper_bound (buffers a) a.input.layout ((StreamNew.decode (request a)).pending) (selected a.input.layout (original a))
    simp only [fuel,List.length_append]
    omega

theorem first_return {es fs : List Event} (e : Loaded load a)
    (x : Completed (machine os).model load a es s)
    (y : (machine os).model.run load a fs t) : es = fs ∧ s = t := by
  have u : Registered.Runs engine os.profile (buffers a) a.initial es s := x.ran
  have v : Registered.Runs engine os.profile (buffers a) a.initial fs t := y
  exact Path.first_return e.geometry deterministic u.1 v.1 u.2 v.2

theorem public_path {es : List Event} (e : Loaded load a)
    (x : Completed (machine os).model load a es s) :
    es = trace os (publicKey (p := buffers a) a.input) := by
  obtain ⟨_,canonical⟩ := run_complete e
  exact (first_return e x canonical.ran).1

theorem verified (os : OS) : Equal (requirements (machine os).model) := by
  apply implements
  · intro load a e
    obtain ⟨t,cert⟩ := run_complete (load := load) (a := a) e
    exact ⟨_,t,cert⟩
  · intro load a es r es' r' e cert run
    exact first_return (load := load) (a := a) e cert run
  · intro load a es r load' a' es' r' e cert e' cert' same
    have p := public_path (load := load) (a := a) e cert
    have q := public_path (load := load') (a := a') e' cert'
    exact p.trans ((congrArg (trace os) same).trans q.symm)

theorem linux_equal : LinuxExpected := verified .linux
theorem windows_equal : WindowsExpected := verified .windows
theorem macos_equal : MacosExpected := verified .macos

end Quic.StreamNew.ARM64
