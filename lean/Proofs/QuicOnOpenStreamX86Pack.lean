import Proofs.QuicOnOpenStreamX86Launch
import Proofs.QuicOnOpenStreamBorrow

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

open Quic.StreamFree.Registered (subinside)

def createBuffers (a : Invocation os) (s : Cpu) : StreamNew.Registered.Buffers :=
  ⟨a.calls.create.actualEntry,a.calls.nested.alloc.actualEntry,a.calls.nested.conn.actualEntry,
    a.calls.nested.index.actualEntry,s.regs.rdi,s.regs.rsi,s.regs.rsp,s.mem.readSize .q s.regs.rsp,a.b.extent⟩

theorem realize (e : Loaded load a) (c : CreationReady a s) :
    createBuffers a s = a.b.newBuffers os.profile := by
  unfold createBuffers
  rw [← e.located.create,← e.located.alloc,← e.located.connIndex,← e.located.streamIndex]
  rw [c.state,c.request,c.sp,c.link]
  have sp : frameBase a.b - 8 = a.b.childSP os.profile := by cases os <;> rfl
  rw [sp]
  cases os <;> rfl

def child (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    Quic.StreamNew.X86_64.Invocation os :=
  ⟨s,a.calls.create,a.calls.nested,a.b.extent,a.readable,a.writable,a.executable,
    adapt (realize e k) (resources (k.held.view.transfer e.geometry e.input) active k.staged)⟩

theorem child_buffers (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    Quic.StreamNew.X86_64.buffers (child e k active) = a.b.newBuffers os.profile := realize e k

theorem child_layout (e : Loaded load a) (k : CreationReady a s) (active : a.x.Active) :
    (child e k active).input.layout = a.x.layout :=
  adapt_layout (realize e k) (resources (k.held.view.transfer e.geometry e.input) active k.staged)

end Quic.OnOpenStream.X86_64
