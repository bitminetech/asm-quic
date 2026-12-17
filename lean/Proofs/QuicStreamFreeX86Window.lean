import Proofs.QuicStreamFreeX86Exit
import Proofs.QuicStreamFreeWindow
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem lookup_code (e : Loaded load a) (f : Framed a s) :
    LookupCode os.profile (buffers a) load a.calls s.mem.read
      (fun v n => ∀ i, i < n → a.executable (v + BitVec.ofNat 64 i))
      (frameBase (buffers a)) (inputCell (buffers a)) (outputCell (buffers a)) := by
  refine ⟨e.geometry,e.link,e.incoming.1,congrArg (·.actualEntry) e.caller,
    wrapper_bytes e f,?_,by cases os <;> rfl,by cases os <;> rfl,(outputCell_fit e).read⟩
  intro v n ok i hi
  have image := Part.member .wrapper os.profile (buffers a)
  exact (e.codeExecutable _ image _
    (Quic.HeapAlloc.Registered.offset_in (e.geometry.codeValid _ image) ok hi)).1

theorem cells_apart (e : Loaded load a) :
    (Region.mk (outputCell (buffers a)) 8).Disjoint ⟨inputCell (buffers a),8⟩ := by
  have valid := (outputCell_fit e).fit
  have lo := e.geometry.stackNonWrapping
  rw [(sizes os (buffers a)).stack] at lo
  intro v x y
  unfold Region.Contains at x y
  dsimp only at x y
  have high : (inputCell (buffers a)).toNat + 8 = (outputCell (buffers a)).toNat := by
    unfold inputCell outputCell frameBase
    bv_omega
  omega

end Quic.StreamFree.X86_64
