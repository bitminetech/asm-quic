import Expected.QuicFramesOutMachine
import Proofs.QuicFramesOutWitness

namespace Quic.FramesOut.Registered
open Quic.Put24.Contract (Profile)

theorem exampleAt (p : Profile) (m : Example.Mode) (v : Bool) :
    ExampleAt p (Example.expected m (Example.fill v)) := by
  obtain ⟨edge,resolved,located,geometry,input,loans,same⟩ := Example.witness p m v
  exact ⟨Example.parent p,Example.calls p,Example.layout p m,Example.memory m (Example.fill v),
    Example.incoming p,Example.headerLoan,Example.dataLoan,edge,rfl,rfl,resolved,located,geometry,
    input,loans,same⟩

theorem examples (p : Profile) : Examples p := by
  refine ⟨?_,exampleAt p .blocked true,exampleAt p .blocked false⟩
  rintro v (rfl|rfl)
  · exact exampleAt p .sent true
  · exact exampleAt p .sent false

end Quic.FramesOut.Registered
