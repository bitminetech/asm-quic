import Proofs.QuicOnClientHelloCursor
import Proofs.QuicOnClientHelloRISCV64Engine
import Proofs.QuicOnClientHelloRISCV64Enter

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def shortLog (b : Buffers) :=
  enterLog b ++ decodeErrorLog b ++ restoreLog b

theorem shortRun (e : Loaded l a) (c : Children RAMMachine) (h : a.b.input.size < 2) :
    ∃ t, Route engine .linuxRV a.b c ((shortLog a.b).map Observation.step) a.initial t ∧
      First engine .linuxRV a.b c a.initial t ∧
      (∀ u, First engine .linuxRV a.b c a.initial u → t = u) ∧
      restores a t ∧ HasWord t 10 306 ∧
      (∀ ctx retry prior, reference ctx retry prior (incomingWire a.b (bytes a a.initial)) = (306,prior)) ∧
      ∀ v : Address, ¬ (a.b.scratch .linuxRV).Contains v →
        bytes a t v.toNat = bytes a a.initial v.toNat := by
  obtain ⟨s,init,head⟩ := enter e c
  rw [if_pos h] at head
  obtain ⟨u,err,ready,status,mem⟩ := decodeError e c head.exit
  obtain ⟨t,finish,abi,result,same⟩ := epilogue e ready c status
  have run := (init.append err).append finish
  have first := run.complete e.geometry.separate deterministic abi.1
  refine ⟨t,?_,first.1,first.2,abi,result,short_reference h _,?_⟩
  · rw [shortLog,List.map_append,List.map_append]
    exact run
  · rw [same,mem]
    exact head.slots.outside

end Quic.OnClientHello.RISCV64
