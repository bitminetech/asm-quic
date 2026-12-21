import Expected.QuicPacketBuildMachine
import Proofs.QuicPacketBuildWitness

namespace Quic.PacketBuild.Registered
open Quic.Put24.Contract (Profile)

theorem exampleAt (p : Profile) (m : Example.Mode) (v : Bool) :
    ExampleAt p (Example.expected m (Example.fill v)) := by
  obtain ⟨edge,resolved,located,geometry,input,loans,same⟩ := Example.witness p m v
  exact ⟨Example.parent p,Example.calls p,Example.layout p m,Example.memory m (Example.fill v),
    Example.incoming p,Example.headerLoan,Example.dataLoan,edge,rfl,rfl,resolved,located,geometry,
    input,loans,same⟩

theorem examples (p : Profile) : Examples p := by
  rintro v (rfl|rfl)
  · exact ⟨exampleAt p .sent true,exampleAt p .retry true,exampleAt p .blocked true,exampleAt p .empty true⟩
  · exact ⟨exampleAt p .sent false,exampleAt p .retry false,exampleAt p .blocked false,exampleAt p .empty false⟩

end Quic.PacketBuild.Registered
