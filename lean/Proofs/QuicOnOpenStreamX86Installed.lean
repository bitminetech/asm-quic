import Proofs.QuicOnOpenStreamX86ChildControl
import Proofs.QuicOnOpenStreamInstalled

namespace Quic.OnOpenStream.X86_64

open X86
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem child_outcome {es : List Event} (e : Loaded load a) (k : CreationReady a s)
    (active : a.x.Active)
    (w : StreamNew.Registered.Completed (Quic.StreamNew.X86_64.machine os).model a.calls.create (child e k active) es t) :
    t.rip = a.b.entry + 89 ∧
    ((a.x.opened = none ∧ Control a (original a) t ∧ t.regs.rax = 1) ∨
     (t.regs.rax = 0 ∧ Control a (bytes t.mem) t ∧
       wordAt (bytes t.mem) (a.b.request os.profile) = a.x.offset ∧ ∃ i, Installed a.b a.x (bytes t.mem) i)) := by
  have h := child_frame e k active w
  have d := Quic.StreamNew.X86_64.precise_return (create_loaded e k active) w
  have pc := d.pc
  rw [child_buffers] at pc
  refine ⟨by cases os <;> exact pc,?_⟩
  have data := k.held.view.transfer e.geometry e.input
  have v := d.view
  have ret := d.status
  unfold Quic.StreamNew.X86_64.original Quic.StreamNew.X86_64.request at v
  unfold Quic.StreamNew.X86_64.original at ret
  rw [child_buffers,child_layout] at v ret
  have eq : Mirror a.b.extent (view (bytes t.mem) a.b.state)
      (StreamNew.result a.x.layout (view (bytes s.mem) a.b.state)
        (view (bytes s.mem) (a.b.request os.profile))) := v
  have code : t.regs.rax = (StreamNew.status a.x.layout (view (bytes s.mem) a.b.state)) := ret
  rcases h.outcome e.geometry data active k.staged eq with ⟨no,err,same⟩|⟨ok,found⟩
  · rw [err] at code
    exact .inl ⟨no,child_control e k active w (h.noSlot e.geometry k.held.view data same),code⟩
  · rw [ok] at code
    exact .inr ⟨code,child_control e k active w (fun _ _ => rfl),
      h.request e.geometry k.staged,found⟩

end Quic.OnOpenStream.X86_64
