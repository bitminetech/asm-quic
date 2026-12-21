import Expected.QuicV3RISCV64Targets
import Proofs.QuicV3RISCV64Store

namespace Quic.V3.RVBody

noncomputable section

open Quic.RISCV64.LinuxRAM

def simulationWithRegisters (c : Call) : Simulation withRegisters c (blocks c.g.d.a) where
  ready := Ready c
  copying := Copying c
  refl := Route.done
  append := Route.append
  progress := progress
  start := start c
  empty := empty
  short := shortRun
  lead := lead
  more := more
  store := store
  finish := finish

theorem returnedRegisters (c : Call) {t : RAMMachine} (h : Returned model c t) :
    RetainsRegs c.g.s t := by
  obtain ⟨u,w⟩ := realize withRegisters blocks simulationWithRegisters c
  have same : u = t := Quic.SetLossTimer.RFC9002.First.unique w.first h
  exact same ▸ w.abi.2

def simulation (c : Call) : Simulation model c (blocks c.g.d.a) := by
  let sim := simulationWithRegisters c
  refine ⟨sim.ready,sim.copying,sim.refl,sim.append,sim.progress,sim.start,?_,?_,
    sim.lead,sim.more,sim.store,?_⟩
  · intro s vs k i start last
    obtain ⟨t,path,abi,rest⟩ := sim.empty start last
    exact ⟨t,path,abi.1,rest⟩
  · intro s vs k i start lt short
    obtain ⟨t,path,abi,rest⟩ := sim.short start lt short
    exact ⟨t,path,abi.1,rest⟩
  · intro s vs i start
    obtain ⟨t,path,⟨abi,rest⟩,pub⟩ := sim.finish start
    exact ⟨t,path,⟨abi.1,rest⟩,pub⟩

theorem equal : Quic.Baseline.Equal (requirements model) :=
  certify model blocks simulation

end

theorem linux_equal : LinuxExpected := equal

end Quic.V3.RVBody
