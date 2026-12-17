import Proofs.QuicOnOpenStreamX86ActionCall
import Proofs.QuicOnOpenStreamActionData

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

theorem action_values (e : Loaded load a) (k : ActionReady a s) :
    ActionData os.profile a.b a.x (s.mem.readSize .q) :=
  actionData e.geometry (k.held.view.transfer e.geometry e.input) k.staged
    (fun v fit => read_word _ _ fit)

theorem actionPC (e : Loaded load a) :
    Action.Registered.continuation (actionLoad os a.calls.action) = a.b.entry + 146 := by
  have ret := resume e.link e.located e.incoming.1 .action
  cases os <;> exact ret

theorem action_base (e : Loaded load a) : (actionLoad os a.calls.action).actualEntry = a.b.action := by
  cases os <;> exact e.located.action.symm

theorem action_stack (k : ActionReady a s) : s.regs.rsp = a.b.childSP os.profile := by
  rw [k.sp]
  cases os <;> rfl

theorem action_key (e : Loaded load a) (k : ActionReady a s) :
    Quic.Action.X86_64.key (os := actionOS os) (actionLoad os a.calls.action) (actionInput a s) = actionKey os.profile a.b a.x := by
  have v := action_values e k
  change Action.Registered.Public.mk (actionLoad os a.calls.action).actualEntry (s.regs.rdi) a.b.capacity
    (s.regs.rsi) (s.regs.rdx) (s.regs.rsp) (Action.Registered.continuation (actionLoad os a.calls.action))
    ((s.mem.readSize .q) (Action.Registered.address (s.regs.rdi) 16)).toNat
    ((s.mem.readSize .q) (Action.Registered.address (s.regs.rsi) 8)).toNat = _
  rw [action_base e,actionPC e,action_stack k,k.actions,k.request,k.output,
    v.count,v.size]
  cases os <;> rfl

end Quic.OnOpenStream.X86_64
