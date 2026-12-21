import Proofs.QuicConnTellWitness
import Expected.QuicConnTellMachine

namespace Quic.ConnTell.Registered
open Quic.Put24.Contract (Profile)
open Example

set_option maxHeartbeats 26000000
set_option maxRecDepth 40000

theorem sampleAt (p : Profile) (v : Example.Case) (tag : Word) (j : Plan) (n : Nat)
    (h : (readRequest (layout .linuxRV) (memory v)).tag = tag ∧ (stream v).tag = tag ∧
      room (readRequest (layout .linuxRV) (memory v)) (readCursor (layout .linuxRV) (memory v)) = n ∧
      plan (readRequest (layout .linuxRV) (memory v)) (readCursor (layout .linuxRV) (memory v)) = j) :
    ExampleAt p tag j n := by
  obtain ⟨edge,resolved,placed,geo⟩ := Example.linked p
  exact ⟨_,_,_,_,_,_,edge,rfl,rfl,resolved,placed,geo,inputs p v,h⟩

theorem examples (p : Profile) : Examples p := by
  intro v
  cases v
  · refine ⟨sampleAt p .c1 _ _ _ ?_,
      sampleAt p .c3 _ _ _ ?_,
      sampleAt p .c5 _ _ _ ?_,
      sampleAt p .c7 _ _ _ ?_,
      sampleAt p .c9 _ _ _ ?_,
      sampleAt p .c11 _ _ _ ?_⟩
    all_goals decide +kernel
  · refine ⟨sampleAt p .c0 _ _ _ ?_,
      sampleAt p .c2 _ _ _ ?_,
      sampleAt p .c4 _ _ _ ?_,
      sampleAt p .c6 _ _ _ ?_,
      sampleAt p .c8 _ _ _ ?_,
      sampleAt p .c10 _ _ _ ?_⟩
    all_goals decide +kernel

end Quic.ConnTell.Registered
