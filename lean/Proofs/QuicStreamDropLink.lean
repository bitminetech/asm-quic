import Expected.QuicStreamDropWindow
import Proofs.QuicStreamDropChild

namespace Quic.StreamDrop.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile Load)

variable {profile : Profile} {p : Buffers} {l : Load profile}

theorem Window.transport {before now : Address → BitVec 8} (w : Window p l before)
    (same : ∀ v, (p.code profile).Contains v → now v = before v) :
    RX.callerBinding l (receiveBuffers profile p) now := by
  obtain ⟨atEntry,edge,mem,site,valid,apart,stack,covered,image⟩ := w
  refine ⟨atEntry,edge,mem,site,valid,apart,stack,?_⟩
  intro i hi
  exact (same _ (covered i hi)).trans (image i hi)

theorem Room.codeSafe (room : Room profile p) (v : Address)
    (hit : ((receiveBuffers profile p).code profile).Contains v) :
    ¬ (p.stateRegion.Contains v ∨ (p.stackWrite profile).Contains v) := by
  intro h
  rcases h with state | stack
  · exact room.child.stateApart _ (List.mem_cons_of_mem _ List.mem_cons_self) v state hit
  · exact room.childCode v ⟨stack.1,Nat.lt_of_lt_of_le stack.2
      (by unfold Buffers.stackRead Buffers.stackWrite;dsimp;omega)⟩ hit

theorem Geometry.codeSafe (geo : Geometry profile p) (v : Address)
    (hit : (p.code profile).Contains v) :
    ¬ (p.stateRegion.Contains v ∨ (p.stackWrite profile).Contains v) := by
  intro h
  rcases h with state | stack
  · exact geo.stateApart _ (List.mem_cons_of_mem _ List.mem_cons_self) v state hit
  · exact geo.stackApart _ List.mem_cons_self v ⟨stack.1,Nat.lt_of_lt_of_le stack.2
      (by unfold Buffers.stackRead Buffers.stackWrite;dsimp;omega)⟩ hit

end Quic.StreamDrop.Registered
