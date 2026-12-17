import Proofs.QuicOnOpenStreamARM64EnterIDs
import Proofs.QuicOnOpenStreamIDMemory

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

variable {m : Bytes} {i : Nat}

def idsGuest (a : Invocation os) (s : State) (i : Nat) : Quic.AssignIDs.ARM64.Guest :=
  ⟨s,locator a.x a.b.state (a.b.locator os.profile),a.x.pending i,[]⟩

theorem ids_layout (e : Loaded load a) (k : AssignReady a m s) (h : Installed a.b a.x m i) :
    AssignIDs.LayoutAgreement (idsGuest a s i).layout (idsGuest a s i).input
      s.mem.read64 := by
  have data := h.actual e.geometry e.input.extent e.input.capacity k.held.view
  apply data.layout e.geometry e.input.extent k.staged
  exact fun v fit => read_word _ _ fit

theorem ids_key (e : Loaded load a) (k : AssignReady a m s) (i : Nat) :
    Quic.AssignIDs.ARM64.key (os := assignOS os) (assignLoad os a.calls.assign) (idsGuest a s i) = assignKey os.profile a.b a.x i := by
  have key := assign_key e.link e.located e.incoming.1 a.x i
  have stack : s.sp = a.b.childSP os.profile := by
    rw [k.held.sp]
    cases os <;> change frameBase a.b = frameBase a.b - 0 <;> bv_omega
  unfold Quic.AssignIDs.ARM64.key
  change AssignIDs.publicKey (assignLoad os a.calls.assign) s.sp _ _ = _
  rw [stack]
  cases os <;> exact key

end Quic.OnOpenStream.ARM64
