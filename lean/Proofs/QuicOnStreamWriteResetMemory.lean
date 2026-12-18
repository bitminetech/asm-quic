import Proofs.QuicStreamResetLocalPreserve
import Proofs.QuicOnStreamWriteResetInput
namespace Quic.OnStreamWrite.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat offset_in outputBytes)

variable {p : Profile} {b : Buffers} {m n orig r : Bytes} {x : Input} {v : Address}


def ResetFrame (p : Profile) (b : Buffers) (m n : Bytes) :=
  ∀ v : Address, StreamResetLocal.Registered.untouched p (b.resetBuffers p) v →
    n v.toNat = m v.toNat

theorem reset_protected (g : Geometry p b) (h : untouched p b v) :
    StreamResetLocal.Registered.untouched p (b.resetBuffers p) v := by
  refine ⟨?_,h.1,?_,?_⟩
  · intro hit
    apply h.2
    apply g.resetFrames.reset.sub
    exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (Nat.le_add_right _ p.stack) _)⟩
  · exact fun hit => h.2 (g.resetFrames.drop.sub (StreamResetLocal.Registered.childStack hit))
  · exact fun hit => h.2 (g.resetFrames.receive.sub (StreamResetLocal.Registered.rxStack hit))

theorem ResetFrame.stack (h : ResetFrame p b m n) (g : Geometry p b)
    (cell : inside (b.stack p) v 8) (above : (b.fp p).toNat ≤ v.toNat) :
    wordAt n v = wordAt m v := by
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have fit := Quic.StreamFree.Registered.subvalid g.stack cell
  have pos : (v + BitVec.ofNat 64 i).toNat = v.toNat + i :=
    offset_nat (r := ⟨v,8⟩) fit (w := 1) hi (by decide)
  rw [← pos]
  apply h
  have away (r : Region) (mem : r ∈ [(b.resetBuffers p).stackRead p,
      ((b.resetBuffers p).drop p).stackRead p, ((b.resetBuffers p).receiver p).stackRead p]) :
      ¬ r.Contains (v + BitVec.ofNat 64 i) := by
    have := g.resetFrames.below r mem
    intro hit
    have := hit.2
    omega
  refine ⟨?_,fun bad => g.stateApart (by simp) _ bad (offset_in g.stack cell hi),?_,?_⟩
  · intro hit
    apply away _ List.mem_cons_self
    exact ⟨hit.1,Nat.lt_of_lt_of_le hit.2 (Nat.add_le_add_left (Nat.le_add_right _ p.stack) _)⟩
  · exact fun bad => away _ (List.mem_cons_of_mem _ List.mem_cons_self)
      (StreamResetLocal.Registered.childStack bad)
  · exact fun bad => away (((b.resetBuffers p).receiver p).stackRead p) (by simp) (StreamResetLocal.Registered.rxStack (p := b.resetBuffers p) (profile := p) bad)

end Quic.OnStreamWrite.Registered
